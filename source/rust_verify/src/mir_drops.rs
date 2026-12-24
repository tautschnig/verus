//! Check the implicit `drop` calls of verified exec functions against what Verus assumes about
//! them, on the monomorphized instances of the functions that the crate runs.
//!
//! Verus's encoding does not see implicit drops: a value that goes out of scope runs its `Drop`
//! impl (and the impls in its drop glue) at a point rustc decides. Verus assumes about each such
//! drop what it knows about the `Drop` impls that Verus checks: they are `no_unwind` and
//! `opens_invariants none`. Unchecked code can break those assumptions in three ways:
//!
//! - (a) a drop that unwinds, where Verus relies on no unwinding;
//! - (b) a drop that unwinds, in an invariant block (atomic or local), which then exits early
//!   with the invariant not restored;
//! - (c) any drop that is not one atomic step, in an atomic function or an atomic invariant
//!   block.
//!
//! For (a) and (b), we require drops of unverified types to not unwind:
//! [https://verus-lang.github.io/verus/guide/call-from-unverified-code.html#requirements-on-the-drop-trait]
//!
//! # Where Verus relies on no unwinding (the reliance points)
//!
//! Verus relies on a call not unwinding, or on a step being atomic, at these places. The check
//! looks at exactly these, in the MIR that rustc builds for the verified function (the MIR that
//! Verus builds for lifetime checking, before drop elaboration's results are optimized away):
//!
//! 1. The body of a `no_unwind` function, also `no_unwind when e` (conservatively as if the
//!    condition held), and of a function that implements a trait method that is `no_unwind`
//!    (the impl's spec is the trait method's, `unwind_spec_or_default`). VIR: the function's
//!    `unwind_spec` (SST `UnwindSst::NoUnwind`, assertion at each call in `sst_to_air.rs`).
//!    MIR: every block of the function's own body (not the bodies of its closures: Verus
//!    assumes that closures unwind, `StmX::Closure`).
//! 2. The body of an atomic function (`#[verifier::atomic]`), also through a trait method. Here
//!    every `Drop` impl that runs is a step of its own, not only one that may unwind (c).
//! 3. An invariant block, `open_atomic_invariant!` or `open_local_invariant!` (SST
//!    `StmX::OpenInvariant`, `ReasonForNoUnwind::OpenInvariant`). MIR: the blocks between the
//!    calls to `open_*_invariant_begin` and `open_invariant_end`, which this pass finds in the
//!    pre-optimization MIR of the function, and of its closures (an atomic block counts for (c)).
//! 4. A call that takes a mutable reference to a field of a datatype with a user-defined type
//!    invariant (`TypInv::Call` and `TypInv::UnwindError` in `ast_to_sst.rs`): Verus checks the
//!    invariant after the call and relies on the call not unwinding, in any function, not only
//!    in `no_unwind` ones. MIR: a call terminator with an argument that comes from a `&mut` or
//!    `&raw mut` of a place that projects a field out of such a datatype (followed through
//!    assignments and calls, without regard to the order of the statements).
//!
//! Where a reliance point calls a function that Verus verifies, that function's own reliance is
//! checked in its own instance: Verus requires the callee to be `no_unwind` (or atomic), and
//! the instance of such a function is one of the instances checked here. Where it calls a
//! function that Verus does not verify (std's, `external_body`, `assume_specification`, any
//! other crate's), the check follows the code of the callee instance, with its concrete type
//! arguments, through its MIR (and that of its callees) for drops of types whose `Drop` impl may
//! unwind. A closure is followed too: Verus does not check its body against the reliance of
//! the place that calls it.
//!
//! The body of an `atomically` block is erased, but the closure that holds it is made in the
//! lifetime MIR and moves the exec variables that the body names by value. The compiled program
//! never moves them: it drops them where their scope ends. The check therefore treats the
//! by-move captures of that closure as dropped where the closure is made.
//!
//! A callee that Verus does not verify keeps what its specification says about unwinding (it is
//! trusted, as before the check followed callees) if it cannot be given a value of a type with a
//! distrusted `Drop` impl, nor code to run: its type arguments and the types in its signature are
//! all inert (`Cx::inert`). It can then drop only values that its own code made, of types that the
//! author of its specification knew. This does not apply in an atomic context. A callee that is
//! generic over a type that the caller chooses, or is given a `dyn` value, a function or a closure,
//! or a type with an unverified `Drop`, is followed as before.
//!
//! # Instances
//!
//! The types in the MIR of a generic function are not known, so each function is checked as the
//! instances that rustc's mono item collector lists (a function with its type arguments, and the
//! instances that MIR inlining removed from the list, `mono_items.rs`). In an instance the
//! drops have concrete types, and `Instance::try_resolve` finds the function that a trait method
//! call runs. Every function of this crate that is not generic is a root too, with the
//! instances that it uses (as `-C link-dead-code` would list them): a verified function is
//! checked also where nothing in the crate reaches it.
//!
//! # What fails closed
//!
//! An instance or a followed callee whose MIR is not available (`mono_items::instance_mir`
//! answers `None`) counts as may-unwind where it is relied on, except a non-generic function of
//! `core`, `alloc` or `std` whose signature cannot carry a value of the user (see
//! `std_signature_is_closed`). So does a call that cannot be resolved to a function, a call
//! through a function pointer or a `dyn Fn*` object, an intrinsic that is given a function, an
//! inlined callee that cannot be resolved (a verified one), and a chain of calls that is too
//! long to follow.
//!
//! # Drop glue
//!
//! For each dropped value, the pass walks its drop glue for the `Drop` impls it can run:
//!
//! - in an atomic context (c), running any `Drop` impl is a step of its own, so every impl in
//!   the drop glue is reported, whoever wrote it (`Drop` impls cannot be marked
//!   `#[verifier::atomic]`, as no trait method can);
//! - otherwise (a, b), an impl of this crate that Verus knows (verified, or `external_body`) is
//!   fine: Verus requires `Drop` impls to be `no_unwind`. An impl of this crate that Verus
//!   doesn't know (an unverified impl, or the impl of a type given an
//!   `external_type_specification`) may unwind. Impls of other crates (std's, a dependency's)
//!   are trusted not to unwind, as before; they are listed with `VERUS_CHECK_DROPS_VERBOSE=1`;
//! - drop glue the pass cannot see is reported (that of a `dyn` type, an unnormalized
//!   projection, or a coroutine: it may run any `Drop` impl).
//!
//! The MIR this pass reads is the one Verus builds for lifetime checking. It has no drops of
//! tracked or ghost variables, of ghost temporaries, or of the shadow copies time-travel
//! prevention makes of exec variables, none of which the compiled program has. Its drops are the
//! compiled program's.
//!
//! `--no-check-drops` turns the check off.

use crate::fun_facts::{FunFacts, FunFactsTable, NoUnwindFact};
use crate::mono_items::MonoItems;
use crate::verus_items::{OpenInvariantBlockItem, VerusItem, VerusItems};
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{
    BasicBlock, Body, BorrowKind, Local, Operand, Rvalue, START_BLOCK, StatementKind,
    TerminatorKind,
};
use rustc_middle::ty::{
    ClauseKind, EarlyBinder, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind, TypingEnv,
    Unnormalized,
};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{HashMap, HashSet};
use vir::ast::{Krate, Path};

/// What dropping a value can run, as far as this pass can tell
enum DropGlue<'tcx> {
    /// the `Drop` impl of `ty` (its `drop` method)
    Impl(Ty<'tcx>, DefId),
    /// drop glue of `ty` that this pass cannot see
    Unknown(Ty<'tcx>),
}

/// The drop glue of `ty`
fn drop_glue_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    seen: &mut HashSet<Ty<'tcx>>,
    out: &mut Vec<DropGlue<'tcx>>,
) {
    if !seen.insert(ty) || !ty.needs_drop(tcx, typing_env) {
        return;
    }
    let mut walk =
        |t: Ty<'tcx>, out: &mut Vec<DropGlue<'tcx>>| drop_glue_of(tcx, typing_env, t, seen, out);
    match ty.kind() {
        // no drop glue (`needs_drop` is false for these; listed for exhaustiveness)
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never
        | TyKind::Foreign(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::RawPtr(..)
        | TyKind::Ref(..) => {}
        TyKind::Adt(adt, args) => {
            if let Some(d) = tcx.adt_destructor(adt.did()) {
                out.push(DropGlue::Impl(ty, d.did));
            }
            for v in adt.variants() {
                for f in v.fields.iter() {
                    match tcx.try_normalize_erasing_regions(typing_env, f.ty(tcx, args)) {
                        Ok(t) => walk(t, out),
                        Err(_) => out.push(DropGlue::Unknown(f.ty(tcx, args).skip_normalization())),
                    }
                }
            }
            // container types (`Vec<T>`, `Box<T>`, ...) drop their elements through raw
            // pointers, which the field walk does not see: walk the type arguments too
            for a in args.types() {
                walk(a, out);
            }
        }
        TyKind::Tuple(ts) => {
            for t in ts.iter() {
                walk(t, out);
            }
        }
        TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => walk(*t, out),
        TyKind::Closure(_, args) => {
            for t in args.as_closure().upvar_tys() {
                walk(t, out);
            }
        }
        TyKind::CoroutineClosure(_, args) => {
            for t in args.as_coroutine_closure().upvar_tys() {
                walk(t, out);
            }
        }
        TyKind::Alias(..) => {
            match tcx.try_normalize_erasing_regions(typing_env, Unnormalized::new_wip(ty)) {
                Ok(t) if t != ty && !matches!(t.kind(), TyKind::Alias(..)) => walk(t, out),
                _ => out.push(DropGlue::Unknown(ty)),
            }
        }
        // the drop glue depends on a type this pass does not know (a type parameter, the type
        // behind a `dyn`), or on state it does not model (a coroutine's saved locals)
        TyKind::Param(_)
        | TyKind::Dynamic(..)
        | TyKind::Coroutine(..)
        | TyKind::CoroutineWitness(..)
        | TyKind::UnsafeBinder(_)
        | TyKind::Bound(..)
        | TyKind::Placeholder(_)
        | TyKind::Infer(_)
        | TyKind::Error(_) => out.push(DropGlue::Unknown(ty)),
    }
}

/// The finding of a check: the error, and notes (the place that used the instance)
pub(crate) struct DropFinding {
    pub span: Span,
    pub msg: String,
    pub notes: Vec<(Span, String)>,
}

/// For each basic block that is not on a cleanup path, the invariant blocks open when it runs
/// (innermost last; `true` for an atomic invariant). `None` for blocks not reached, and for
/// every block if the begin and end calls do not nest properly, in which case the caller
/// must assume the worst.
fn open_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    verus_items: &VerusItems,
) -> Option<HashMap<BasicBlock, Vec<bool>>> {
    let item = |func: &Operand<'tcx>| match func.ty(body, tcx).kind() {
        TyKind::FnDef(d, _) => match verus_items.id_to_name.get(d) {
            Some(VerusItem::OpenInvariantBlock(i)) => Some(*i),
            _ => None,
        },
        _ => None,
    };
    let mut state: HashMap<BasicBlock, Vec<bool>> = HashMap::new();
    let mut work = vec![(START_BLOCK, vec![])];
    while let Some((bb, open)) = work.pop() {
        if body.basic_blocks[bb].is_cleanup {
            continue; // already unwinding
        }
        match state.get(&bb) {
            Some(prev) if *prev == open => continue,
            Some(_) => return None, // reached with different invariants open
            None => {}
        }
        state.insert(bb, open.clone());
        let term = body.basic_blocks[bb].terminator();
        let mut after = open;
        if let TerminatorKind::Call { func, .. } = &term.kind {
            match item(func) {
                Some(OpenInvariantBlockItem::OpenAtomicInvariantBegin) => after.push(true),
                Some(OpenInvariantBlockItem::OpenLocalInvariantBegin) => after.push(false),
                Some(OpenInvariantBlockItem::OpenInvariantEnd) => {
                    after.pop()?;
                }
                None => {}
            }
        }
        for s in term.successors() {
            work.push((s, after.clone()));
        }
    }
    Some(state)
}

/// The MIR of a verified function of this crate as it is before optimization (it has the markers
/// of the invariant blocks, and the calls that optimization would inline), kept before the
/// collector takes it, and what is known about its reliance points.
pub(crate) struct BodyCopy<'tcx> {
    body: Body<'tcx>,
    /// the call terminators that take a mutable reference to a field of a datatype with a
    /// type invariant (reliance point 4)
    invariant_calls: HashSet<BasicBlock>,
}

pub(crate) struct BodyCopies<'tcx> {
    copies: HashMap<LocalDefId, BodyCopy<'tcx>>,
    /// functions whose MIR had been taken already
    missing: HashSet<LocalDefId>,
}

fn path_of<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems, def: DefId) -> Option<Path> {
    crate::rust_to_vir_path::def_id_to_vir_path_option(tcx, verus_items, def)
}

/// The facts of a function (of its enclosing function if it is a closure)
fn facts_of<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &'a FunFactsTable,
    def: DefId,
) -> Option<&'a FunFacts> {
    let root = tcx.typeck_root_def_id(def);
    table.get(&path_of(tcx, verus_items, root)?)
}

fn is_fn_like(tcx: TyCtxt<'_>, def: DefId) -> bool {
    matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
}

/// What a verified function relies on (see the reliance points in the module documentation)
#[derive(Clone, Copy, Default, Debug)]
struct Reliance {
    /// reliance point 1: the whole body
    no_unwind: bool,
    /// reliance point 2: the whole body
    atomic: bool,
    /// reliance point 3: the function (or one of its closures) has an invariant block
    block: bool,
}

impl Reliance {
    fn any(&self) -> bool {
        self.no_unwind || self.atomic || self.block
    }
}

/// The reliance of a verified exec function; `None` for a function that Verus does not verify
fn reliance_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
    def: DefId,
) -> Option<Reliance> {
    let f = facts_of(tcx, verus_items, table, def)?;
    if !f.verified_exec() {
        return None;
    }
    // (Verus assumes that closures unwind: only their invariant blocks count)
    if tcx.is_closure_like(def) {
        return Some(Reliance { block: f.has_invariant_block, ..Default::default() });
    }
    let r = Reliance {
        no_unwind: f.no_unwind != NoUnwindFact::MayUnwind,
        atomic: f.atomic,
        block: f.has_invariant_block,
    };
    // (a method of a trait impl has the `no_unwind` of the trait method in its facts: callers
    // through a type parameter or a `dyn` assume it)
    Some(r)
}

/// The locals of `body` that may hold, or hold something made from, a mutable reference to a
/// field of a datatype with a type invariant
fn invariant_borrow_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    inv_types: &HashSet<Path>,
    body: &Body<'tcx>,
) -> HashSet<Local> {
    struct Locals(Vec<Local>);
    impl<'tcx> Visitor<'tcx> for Locals {
        fn visit_local(
            &mut self,
            local: Local,
            _: rustc_middle::mir::visit::PlaceContext,
            _: rustc_middle::mir::Location,
        ) {
            self.0.push(local);
        }
    }
    let field_of_invariant_type = |place: &rustc_middle::mir::Place<'tcx>| {
        place.iter_projections().any(|(base, elem)| {
            if !matches!(elem, rustc_middle::mir::ProjectionElem::Field(..)) {
                return false;
            }
            match base.ty(body, tcx).ty.kind() {
                TyKind::Adt(adt, _) => {
                    path_of(tcx, verus_items, adt.did()).is_some_and(|p| inv_types.contains(&p))
                }
                _ => false,
            }
        })
    };
    let mut tainted: HashSet<Local> = HashSet::new();
    loop {
        let before = tainted.len();
        for data in body.basic_blocks.iter() {
            for stmt in data.statements.iter() {
                let StatementKind::Assign(assign) = &stmt.kind else { continue };
                let (dest, rvalue) = &**assign;
                let mut ls = Locals(vec![]);
                ls.visit_rvalue(rvalue, rustc_middle::mir::Location::START);
                let borrows_field = match rvalue {
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p) | Rvalue::RawPtr(_, p) => {
                        field_of_invariant_type(p)
                    }
                    _ => false,
                };
                if borrows_field || ls.0.iter().any(|l| tainted.contains(l)) {
                    tainted.insert(dest.local);
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &data.terminator().kind {
                let uses = args.iter().any(|a| {
                    matches!(&a.node, Operand::Move(p) | Operand::Copy(p) if tainted.contains(&p.local))
                });
                if uses {
                    tainted.insert(destination.local);
                }
            }
        }
        if tainted.len() == before {
            return tainted;
        }
    }
}

fn invariant_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    inv_types: &HashSet<Path>,
    body: &Body<'tcx>,
) -> HashSet<BasicBlock> {
    if inv_types.is_empty() {
        return HashSet::new();
    }
    let tainted = invariant_borrow_locals(tcx, verus_items, inv_types, body);
    let mut out = HashSet::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Call { args, .. } = &data.terminator().kind {
            if args.iter().any(|a| {
                matches!(&a.node, Operand::Move(p) | Operand::Copy(p) if tainted.contains(&p.local))
            }) {
                out.insert(bb);
            }
        }
    }
    out
}

/// The datatypes of this crate and of the crates it imports that have a user-defined type
/// invariant
pub(crate) fn datatypes_with_invariant(krate: &Krate, others: &[Krate]) -> HashSet<Path> {
    let mut out = HashSet::new();
    for k in others.iter().chain(std::iter::once(krate)) {
        for d in k.datatypes.iter() {
            if d.x.user_defined_invariant_fn.is_some() {
                if let vir::ast::Dt::Path(p) = &d.x.name {
                    out.insert(p.clone());
                }
            }
        }
    }
    out
}

/// Takes copies of the pre-optimization MIR of the verified functions of this crate that have
/// reliance points. This has to come before the mono item collector runs, which takes the MIR.
pub(crate) fn copy_bodies<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
    inv_types: &HashSet<Path>,
) -> BodyCopies<'tcx> {
    let mut copies = HashMap::new();
    let mut missing = HashSet::new();
    for local in tcx.hir_body_owners() {
        let def = local.to_def_id();
        if !is_fn_like(tcx, def) {
            continue;
        }
        let Some(rel) = reliance_of(tcx, verus_items, table, def) else { continue };
        let steal = tcx.mir_drops_elaborated_and_const_checked(local);
        if steal.is_stolen() {
            missing.insert(local);
            continue;
        }
        let body = steal.borrow().clone();
        let invariant_calls = invariant_calls(tcx, verus_items, inv_types, &body);
        if rel.any() || !invariant_calls.is_empty() {
            copies.insert(local, BodyCopy { body, invariant_calls });
        }
    }
    BodyCopies { copies, missing }
}

/// Whether `def` is the closure that holds the body of an `atomically` block
/// (`f(..) atomically |update| { .. }`). Its body is a proof block, and the compiled program has
/// no such closure (the macro passes `Tracked::assume_new_fallback(..)` instead), so its code
/// never runs.
fn is_atomically_body<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems, def: DefId) -> bool {
    let Some(local) = def.as_local() else { return false };
    if !tcx.is_closure_like(def) {
        return false;
    }
    let hir_id = tcx.local_def_id_to_hir_id(local);
    let rustc_hir::Node::Expr(call) = tcx.parent_hir_node(hir_id) else { return false };
    let rustc_hir::ExprKind::Call(fun, _) = call.kind else { return false };
    let rustc_hir::ExprKind::Path(qpath) = &fun.kind else { return false };
    let typeck = tcx.typeck(tcx.typeck_root_def_id(def).expect_local());
    let rustc_hir::def::Res::Def(_, fdef) = typeck.qpath_res(qpath, fun.hir_id) else {
        return false;
    };
    matches!(
        verus_items.id_to_name.get(&fdef),
        Some(VerusItem::Spec(crate::verus_items::SpecItem::Atomically))
    )
}

/// A function of `core`, `alloc` or `std`
fn in_std(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local() && matches!(tcx.crate_name(def.krate).as_str(), "core" | "alloc" | "std")
}

/// Whether no value of a user's type can be passed to, or returned from, a function with these
/// types, through them: scalars, references, pointers, slices, arrays and tuples of such types,
/// and the datatypes of `core`, `alloc` and `std` whose fields (to any depth) are such types and
/// that have no type argument. A type parameter, a `dyn` type, a function or closure type, an
/// opaque type and the datatype of another crate are not.
fn closed_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
    if !seen.insert(ty) {
        return true;
    }
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never => true,
        TyKind::Ref(_, t, _)
        | TyKind::RawPtr(t, _)
        | TyKind::Slice(t)
        | TyKind::Array(t, _)
        | TyKind::Pat(t, _) => closed_type(tcx, *t, seen),
        TyKind::Tuple(ts) => ts.iter().all(|t| closed_type(tcx, t, seen)),
        TyKind::Adt(adt, args) => {
            in_std(tcx, adt.did())
                && args.types().all(|t| closed_type(tcx, t, seen))
                && adt.all_fields().all(|f| {
                    match tcx.try_normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        f.ty(tcx, args),
                    ) {
                        Ok(t) => closed_type(tcx, t, seen),
                        Err(_) => false,
                    }
                })
        }
        _ => false,
    }
}

/// The signature of a function of `core`, `alloc` or `std` that has no type parameter
fn std_signature_is_closed<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> bool {
    if !in_std(tcx, def)
        || !is_fn_like(tcx, def)
        || tcx.generics_of(def).requires_monomorphization(tcx)
    {
        return false;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    let mut seen = HashSet::new();
    sig.inputs_and_output.iter().all(|t| closed_type(tcx, t, &mut seen))
}

/// Why an intrinsic may run code of the user: its signature has a function or `dyn` type, or a
/// type parameter that is one
fn intrinsic_problem<'tcx>(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> Option<String> {
    let def = inst.def_id();
    let sig = tcx.fn_sig(def).instantiate(tcx, inst.args).skip_binder();
    let runs_code = |t: Ty<'tcx>| {
        t.walk().filter_map(|a| a.as_type()).any(|t| {
            matches!(
                t.kind(),
                TyKind::FnDef(..)
                    | TyKind::FnPtr(..)
                    | TyKind::Closure(..)
                    | TyKind::CoroutineClosure(..)
                    | TyKind::Dynamic(..)
                    | TyKind::Alias(..)
                    | TyKind::Param(_)
            )
        })
    };
    if sig.inputs_and_output.iter().any(runs_code) || inst.args.types().any(runs_code) {
        Some(format!("the intrinsic `{}` may run a function", tcx.item_name(def)))
    } else {
        None
    }
}

const MAX_FOLLOWED: usize = 4000;

/// ` (`a` calls `b`)`, or nothing for a chain of one
fn via(chain: &[String]) -> String {
    if chain.len() > 1 { format!(" (`{}`)", chain.join("` calls `")) } else { String::new() }
}

/// Whether a type holds a type that the user wrote, or that can run code of the user: a datatype
/// that is not std's, a closure, a function, a type parameter, an opaque type. (A `dyn` type is not
/// listed: the walk of the drop glue reports it already.)
fn holds_user_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.walk().filter_map(|a| a.as_type()).any(|t| match t.kind() {
        TyKind::Adt(adt, _) => !in_std(tcx, adt.did()),
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never
        | TyKind::Ref(..)
        | TyKind::RawPtr(..)
        | TyKind::Slice(_)
        | TyKind::Array(..)
        | TyKind::Pat(..)
        | TyKind::Tuple(_)
        | TyKind::Dynamic(..) => false,
        _ => true,
    })
}

/// Whether a bound `T: tr` lets a function call code of `T`: the trait has an associated item
/// (a method, a constant or a type, which may carry bounds of its own), or a supertrait that
/// has one (`Copy` gives `Clone`). A trait with no associated item and no such supertrait
/// (`Sized`, `Send`, `Sync`, `Unpin`, `UnwindSafe` and the user's own marker traits) gives
/// nothing to call.
fn trait_gives_code(tcx: TyCtxt<'_>, tr: DefId, seen: &mut HashSet<DefId>) -> bool {
    if !seen.insert(tr) {
        return false;
    }
    if !tcx.associated_item_def_ids(tr).is_empty() {
        return true;
    }
    tcx.explicit_super_clauses_of(tr).iter_identity_copied().any(|u| {
        let (c, _) = u.skip_norm_wip();
        match c.kind().skip_binder() {
            ClauseKind::Trait(p) => trait_gives_code(tcx, p.def_id(), seen),
            ClauseKind::RegionOutlives(_)
            | ClauseKind::TypeOutlives(_)
            | ClauseKind::ConstArgHasType(..)
            | ClauseKind::WellFormed(_) => false,
            // (a projection bound, or a kind that this pass does not know: it counts)
            _ => true,
        }
    })
}

/// The indices of the type parameters of the function `def` (and of the impl or trait around
/// it) that its bounds let it call code of: a parameter that occurs in a bound whose trait
/// `trait_gives_code`, or in a projection bound, or in a bound of a kind that is not known
fn params_with_code<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> HashSet<u32> {
    let mut out = HashSet::new();
    let mut add = |args: &mut dyn Iterator<Item = rustc_middle::ty::GenericArg<'tcx>>| {
        for a in args {
            for w in a.walk() {
                if let Some(t) = w.as_type() {
                    if let TyKind::Param(p) = t.kind() {
                        out.insert(p.index);
                    }
                }
            }
        }
    };
    let mut cur = Some(def);
    while let Some(d) = cur {
        let preds = tcx.clauses_of(d);
        for (c, _) in preds.clauses {
            match c.kind().skip_binder() {
                ClauseKind::Trait(p) => {
                    if trait_gives_code(tcx, p.def_id(), &mut HashSet::new()) {
                        add(&mut p.trait_ref.args.iter());
                    }
                }
                ClauseKind::RegionOutlives(_)
                | ClauseKind::TypeOutlives(_)
                | ClauseKind::ConstArgHasType(..)
                | ClauseKind::WellFormed(_) => {}
                other => {
                    // (a projection bound or a kind that this pass does not know: it counts,
                    // with every parameter that the bound mentions)
                    let mut v: Vec<rustc_middle::ty::GenericArg<'tcx>> = vec![];
                    if let ClauseKind::Projection(p) = other {
                        v.extend(p.projection_term.args.iter());
                        v.push(p.term.into_arg());
                    }
                    add(&mut v.into_iter());
                }
            }
        }
        cur = preds.parent;
    }
    out
}

/// `holds_user_type`, or a `dyn` type somewhere in it (which can hide a user's type)
fn may_run_user_code<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    holds_user_type(tcx, ty)
        || ty.walk().filter_map(|a| a.as_type()).any(|t| matches!(t.kind(), TyKind::Dynamic(..)))
}

/// What is wrong with a drop where Verus relies on no unwinding or on one atomic step
enum GlueProblem<'tcx> {
    /// a `Drop` impl runs in an atomic context
    Atomic(Ty<'tcx>),
    /// the `Drop` impl of this crate is not known to Verus
    Unverified(Ty<'tcx>),
    /// drop glue that this pass cannot see (in an atomic context, if the flag is set)
    Unknown(Ty<'tcx>, bool),
    /// the code of a `Drop` impl of the standard library, which runs methods of the user's types
    /// (what is wrong with it, and the chain of calls to it)
    Std(Ty<'tcx>, String, Vec<String>),
}

impl<'tcx> GlueProblem<'tcx> {
    /// The problem of a drop in the body that relies on it
    fn direct(&self, context: &str) -> String {
        match self {
            GlueProblem::Atomic(t) => format!(
                "this may drop a `{t}` in {context}, but running its `Drop` impl is not one \
                 atomic step (move the value out)"
            ),
            GlueProblem::Unverified(t) => format!(
                "this may drop a `{t}`, whose `Drop` impl is not verified, in {context}; the \
                 impl may unwind or open invariants (verify the `Drop` impl, or move the value \
                 out)"
            ),
            GlueProblem::Unknown(t, atomic) => format!(
                "this may drop a `{t}` in {context}, whose drop glue is not known here: it may \
                 run a `Drop` impl that unwinds{} (move the value out, or drop it outside)",
                if *atomic { " or is not one atomic step" } else { "" }
            ),
            GlueProblem::Std(t, what, chain) => format!(
                "this may drop a `{t}`, whose `Drop` impl runs code of the user's types that {what}{}, in {context} (move the value out, or drop it outside)",
                via(chain)
            ),
        }
    }

    /// The problem of a drop in a callee
    fn in_callee(&self) -> String {
        match self {
            GlueProblem::Atomic(t) => {
                format!("may drop a `{t}`, but running its `Drop` impl is not one atomic step")
            }
            GlueProblem::Unverified(t) => {
                format!(
                    "may drop a `{t}`, whose `Drop` impl is not verified (it may unwind or open invariants)"
                )
            }
            GlueProblem::Unknown(t, _) => {
                format!(
                    "may drop a `{t}`, whose drop glue is not known here (it may run a `Drop` impl that unwinds)"
                )
            }
            GlueProblem::Std(t, what, chain) => {
                format!(
                    "may drop a `{t}`, whose `Drop` impl runs code of the user's types that {what}{}",
                    via(chain)
                )
            }
        }
    }
}

struct Cx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    verus_items: &'a VerusItems,
    table: &'a FunFactsTable,
    mono: &'a MonoItems<'tcx>,
    /// the method implementations among the mono items, by the trait method they implement
    impls_of: HashMap<DefId, Vec<Instance<'tcx>>>,
    /// instances whose code, followed from a reliance point, has no problem
    clean: HashMap<(Instance<'tcx>, bool), Vec<Instance<'tcx>>>,
    /// instances whose code has a problem: what it is, and the chain of calls to it
    bad: HashMap<(Instance<'tcx>, bool), (String, Vec<String>)>,
    trusted: HashSet<String>,
    /// the instances of verified `Drop` impls that the drop glue walked since the last look
    glue_reached: Vec<Instance<'tcx>>,
    /// the instances of `Drop` impls of the standard library whose type arguments hold a type of
    /// the user, which the drop glue walked since the last look: their code runs the user's
    /// methods, so it is followed like a callee
    glue_followed: Vec<Instance<'tcx>>,
    /// following the code of a std `Drop` impl (see `glue_problems_deep`): a function that is not
    /// std's and that Verus does not verify may unwind. The caches below are for this mode.
    in_drop: bool,
    /// `inert` asks for types that have no `Drop` impl at all (for an atomic context)
    inert_atomic: bool,
    clean_drop: HashMap<(Instance<'tcx>, bool), Vec<Instance<'tcx>>>,
    bad_drop: HashMap<(Instance<'tcx>, bool), (String, Vec<String>)>,
    followed: usize,
    /// the callee of a call in verified code that `follow` is asked about: Verus checks the
    /// condition of a `no_unwind when` claim of this one at the call, so the claim counts as
    /// unconditional for it (and only for it; its verdict is not kept for other uses)
    when_checked: Option<Instance<'tcx>>,
}

/// What a followed function does: the problem in its own code, and the instances it calls
#[derive(Default)]
struct Scan<'tcx> {
    problem: Option<String>,
    calls: Vec<Instance<'tcx>>,
    /// the function is one that Verus verifies (its code is checked as an instance of its own)
    verified: bool,
    /// the code that was read is covered by a `no_unwind` claim (see `covered` in `scan`)
    covered: bool,
    /// the callees in `calls` that the code names itself (every call of them, not through a
    /// `dyn` value or a trait method that the caller's type decides)
    direct: HashSet<Instance<'tcx>>,
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Problems with running the drop glue of `ty` where no unwinding (and, if `atomic`, one atomic
    /// step) is needed
    fn glue_problems(&mut self, ty: Ty<'tcx>, atomic: bool) -> Vec<GlueProblem<'tcx>> {
        let tcx = self.tcx;
        let mut glue = vec![];
        drop_glue_of(tcx, TypingEnv::fully_monomorphized(), ty, &mut HashSet::new(), &mut glue);
        let mut out = vec![];
        for g in glue {
            match g {
                DropGlue::Impl(dty, drop_fn) => {
                    if atomic {
                        // whatever the impl does, running it is a step of its own
                        out.push(GlueProblem::Atomic(dty));
                    } else if !drop_fn.is_local() {
                        // (impls of other crates, std's and a dependency's, are trusted, except
                        // that the code of a std impl is followed where its type arguments hold
                        // a type of the user: it may call the user's methods, as `BufWriter`
                        // calls `write`)
                        if in_std(tcx, drop_fn)
                            && matches!(dty.kind(), TyKind::Adt(_, args)
                                if args.types().any(|t| holds_user_type(tcx, t)))
                        {
                            let TyKind::Adt(_, args) = dty.kind() else { unreachable!() };
                            match Instance::try_resolve(
                                tcx,
                                TypingEnv::fully_monomorphized(),
                                drop_fn,
                                args,
                            ) {
                                Ok(Some(i)) => self.glue_followed.push(i),
                                _ => out.push(GlueProblem::Unknown(dty, atomic)),
                            }
                        } else {
                            self.trusted.insert(format!("{dty}"));
                        }
                    } else if facts_of(tcx, self.verus_items, self.table, drop_fn).is_none() {
                        out.push(GlueProblem::Unverified(dty));
                    } else if let TyKind::Adt(_, args) = dty.kind() {
                        // a verified `Drop` impl: its code is checked in its instance, which
                        // this drop relies on
                        match Instance::try_resolve(
                            tcx,
                            TypingEnv::fully_monomorphized(),
                            drop_fn,
                            args,
                        ) {
                            Ok(Some(i)) => self.glue_reached.push(i),
                            _ => out.push(GlueProblem::Unknown(dty, atomic)),
                        }
                    }
                }
                DropGlue::Unknown(uty) => out.push(GlueProblem::Unknown(uty, atomic)),
            }
        }
        out
    }

    /// `glue_problems`, and the code of the std `Drop` impls that run the user's methods, followed
    /// (for a drop in code that relies on no unwinding). The verified instances that it reaches
    /// are added to `glue_reached`.
    fn glue_problems_deep(&mut self, ty: Ty<'tcx>, atomic: bool) -> Vec<GlueProblem<'tcx>> {
        let mut out = self.glue_problems(ty, atomic);
        for i in std::mem::take(&mut self.glue_followed) {
            self.in_drop = true;
            std::mem::swap(&mut self.clean, &mut self.clean_drop);
            std::mem::swap(&mut self.bad, &mut self.bad_drop);
            let r = self.follow(i, atomic);
            std::mem::swap(&mut self.clean, &mut self.clean_drop);
            std::mem::swap(&mut self.bad, &mut self.bad_drop);
            self.in_drop = false;
            match r {
                Ok(reached) => self.glue_reached.extend(reached),
                Err((what, chain)) => out.push(GlueProblem::Std(ty, what, chain)),
            }
        }
        out
    }

    /// Whether a value of `ty` cannot be, or hold, a value that has a `Drop` impl that this pass
    /// distrusts (see `GlueProblem`), and cannot run code that its holder did not write: scalars,
    /// `str`, references, pointers, slices, arrays, tuples and datatypes of such types, whose own
    /// drop glue has no problem. A type parameter, a `dyn` type, a function or closure type, an
    /// opaque type, a foreign type or a type that cannot be normalized is not inert.
    fn inert(&mut self, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if !seen.insert(ty) {
            return true;
        }
        let tcx = self.tcx;
        match ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never => true,
            TyKind::Ref(_, t, _)
            | TyKind::RawPtr(t, _)
            | TyKind::Slice(t)
            | TyKind::Array(t, _)
            | TyKind::Pat(t, _) => self.inert(*t, seen),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.inert(t, seen)),
            TyKind::Adt(adt, args) => {
                let mark = (self.glue_reached.len(), self.glue_followed.len());
                let clean = self.glue_problems(ty, self.inert_atomic).is_empty()
                    && mark.1 == self.glue_followed.len();
                self.glue_reached.truncate(mark.0);
                self.glue_followed.truncate(mark.1);
                clean
                    && args.types().all(|t| self.inert(t, seen))
                    && adt.all_fields().all(|f| {
                        match tcx.try_normalize_erasing_regions(
                            TypingEnv::fully_monomorphized(),
                            f.ty(tcx, args),
                        ) {
                            Ok(t) => self.inert(t, seen),
                            Err(_) => false,
                        }
                    })
            }
            _ => false,
        }
    }

    /// Whether the function instance `inst` cannot be given a value that has a distrusted `Drop`
    /// impl, nor code to run: its type arguments and the types of its parameters and result are
    /// all inert. Such a function that Verus does not verify keeps what its specification says
    /// about unwinding (it is trusted, as on main): the only values that it can drop are ones
    /// that its own code made, from types that the author of the specification knew, and
    /// following its body would check the author's code, not what the caller gave it.
    fn gets_nothing_from_caller(&mut self, inst: Instance<'tcx>, atomic: bool) -> bool {
        self.inert_atomic = atomic;
        let r = self.gets_nothing_inner(inst);
        self.inert_atomic = false;
        r
    }

    /// Whether a type argument or a type in the signature of `inst` is, or holds, a type that is
    /// not std's (`holds_user_type`)
    fn holds_user_type_in(&self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        if inst.args.types().any(|t| holds_user_type(tcx, t)) {
            return true;
        }
        let sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(inst.def_id()).instantiate(tcx, inst.args).skip_norm_wip(),
        );
        match tcx.try_normalize_erasing_regions(
            TypingEnv::fully_monomorphized(),
            Unnormalized::new_wip(sig),
        ) {
            Ok(sig) => sig.inputs_and_output.iter().any(|t| holds_user_type(tcx, t)),
            Err(_) => true,
        }
    }

    /// Whether `inst`, a function of `core`, `alloc` or `std`, is given a type that can run code
    /// of the user (`may_run_user_code`) for a type parameter that it can call code of through
    /// its bounds (`params_with_code`, which counts the parameters of the trait of a trait
    /// method, `Self` and the trait's own arguments, as `<u8 as Into<W>>::into` has `W`): code
    /// that the caller's types decide, which std's signature does not cover. A parameter that
    /// has only bounds without methods (`Sized`, `Send`, a user's marker trait) is not such a
    /// parameter.
    ///
    /// Complete for the code of the user that std can select: std code cannot name a trait of
    /// the user's, so an impl that it selects and that the user wrote is an impl of a trait of
    /// std (or of another library) for a type, and by the orphan rules its trait reference
    /// names a type of the user's, a closure, or a fundamental wrapper of one (`&W`, `&mut W`,
    /// `Box<W>`, `Pin<W>`), or has a user's `dyn` trait. The instance gets every type of that
    /// trait reference, `Self` and the trait's arguments, as generic arguments of the callee
    /// or as arguments of the caller's bound on it (the whole trait reference is in the
    /// predicates of `params_with_code`), and an associated type that a user impl sets is
    /// normalized to its value, a type that is again in the arguments. A `dyn` of std's trait
    /// can hide a type of the user's (the unsizing coercion happens in the user's code), so
    /// every `dyn` type counts.
    fn user_type_gets_code(&self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        let with_code = params_with_code(tcx, inst.def_id());
        inst.args.iter().enumerate().any(|(i, a)| {
            a.as_type().is_some_and(|t| may_run_user_code(tcx, t))
                && with_code.contains(&(i as u32))
        })
    }

    fn gets_nothing_inner(&mut self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        let def = inst.def_id();
        let mut seen = HashSet::new();
        if !inst.args.types().all(|t| self.inert(t, &mut seen)) {
            return false;
        }
        let sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(def).instantiate(tcx, inst.args).skip_norm_wip(),
        );
        match tcx.try_normalize_erasing_regions(
            TypingEnv::fully_monomorphized(),
            Unnormalized::new_wip(sig),
        ) {
            Ok(sig) => sig.inputs_and_output.iter().all(|t| self.inert(t, &mut seen)),
            Err(_) => false,
        }
    }

    /// The instance that the call terminator's function operand runs
    fn resolve(&self, body: &Body<'tcx>, func: &Operand<'tcx>) -> Result<Instance<'tcx>, String> {
        let tcx = self.tcx;
        match func.ty(body, tcx).kind() {
            TyKind::FnDef(d, args) => {
                if !matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn) {
                    // (a constructor: no code)
                    return Ok(Instance::new_raw(*d, tcx.mk_args(&[])));
                }
                let args = tcx.erase_and_anonymize_regions(args.skip_binder());
                match Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), *d, args) {
                    Ok(Some(i)) => Ok(i),
                    _ => {
                        Err(format!("`{}` cannot be resolved to a function", tcx.def_path_str(*d)))
                    }
                }
            }
            TyKind::FnPtr(..) => Err("a call through a function pointer".to_string()),
            _ => Err("a call that is not of a function".to_string()),
        }
    }

    /// The code of `inst`, a function that Verus does not verify
    ///
    /// `covered_by_parent`: the body that names `inst` is covered by a `no_unwind` claim (the claim
    /// of the trusted function whose code it is, or of the function that names that one, and so
    /// on), and names `inst` itself. A trusted function's claim says that what its own code does
    /// does not unwind, so a plain callee that this code names is covered by it. A callee that the
    /// code reaches through a value of its caller (a `dyn` vtable entry, a trait method resolved
    /// with the caller's type) is not the author's code and is covered only by its own claim.
    /// Not used in an atomic walk, where only the callee's own claim counts.
    /// `when_checked`: Verus checks the condition of a `no_unwind when` claim of `inst` (it is
    /// the callee of a call in verified code).
    fn scan(
        &mut self,
        inst: Instance<'tcx>,
        atomic: bool,
        covered_by_parent: bool,
        when_checked: bool,
    ) -> Scan<'tcx> {
        let tcx = self.tcx;
        let none = Scan::default();
        let mir_of = |inst: Instance<'tcx>| crate::mono_items::instance_mir(tcx, inst);
        let problem = |p: String| Scan { problem: Some(p), ..Scan::default() };
        match inst.def {
            InstanceKind::Item(def) => {
                if matches!(tcx.def_kind(def), DefKind::Ctor(..)) {
                    return none;
                }
                if tcx.intrinsic(def).is_some() {
                    return match intrinsic_problem(tcx, inst) {
                        Some(p) => problem(p),
                        None => none,
                    };
                }
                if !is_fn_like(tcx, def) {
                    return none;
                }
                // a closure is followed also if the function around it is verified: Verus does
                // not check its body against the place that calls it
                if !tcx.is_closure_like(def) {
                    if let Some(f) = facts_of(tcx, self.verus_items, self.table, def) {
                        if !f.exec {
                            // ghost code does not run
                            return none;
                        }
                        if f.verified_exec() {
                            // a verified function is an instance of its own
                            return Scan { verified: true, ..Scan::default() };
                        }
                    }
                }
                // the code of a std `Drop` impl runs the user's methods, which nothing checks
                // against what the drop needs, unless a specification says that they do not
                // unwind (a verified function was returned above)
                if self.in_drop
                    && !in_std(tcx, def)
                    && !facts_of(tcx, self.verus_items, self.table, def)
                        .is_some_and(|f| f.no_unwind == NoUnwindFact::NoUnwind)
                {
                    return problem(format!(
                        "runs `{}`, which Verus does not verify and which may unwind",
                        tcx.def_path_str(def)
                    ));
                }
                // (in an atomic context, running any `Drop` impl is a step of its own: such a callee
                // is trusted only if its specification says that it is atomic, which is the
                // author's claim about the drops of the values that its own code makes)
                let facts = facts_of(tcx, self.verus_items, self.table, def);
                let spec_atomic = facts.is_some_and(|f| f.atomic);
                // (the same for unwinding, outside an atomic context: the trust is in the claim
                // `no_unwind` of the specification. A function of `core`, `alloc` or `std` is
                // trusted by the argument of its signature alone, as before: nothing in it can
                // carry a value of a user's type that has an unverified `Drop` impl, and what
                // std's own code does is not checked here)
                // (`no_unwind when e` is a claim only where the condition is checked: at the
                // call in verified code. Elsewhere nothing checks it, and the claim of the
                // enclosing body covers the callee or the callee is read)
                let own_claim = facts.is_some_and(|f| match f.no_unwind {
                    NoUnwindFact::MayUnwind => false,
                    NoUnwindFact::NoUnwind => true,
                    NoUnwindFact::NoUnwindWhen => when_checked,
                });
                let trusted_claim = if atomic {
                    spec_atomic
                } else {
                    own_claim || in_std(tcx, def) || covered_by_parent
                };
                let covered = !atomic && (own_claim || covered_by_parent);
                // (in the code of a std `Drop` impl a user's type is not inert even if it has no
                // `Drop` impl: std's code may call its trait impls, as `PeekMut`'s does `Ord::cmp`,
                // and no specification author made a claim about those calls: such a callee is
                // followed)
                if trusted_claim
                    && !tcx.is_closure_like(def)
                    && !(self.in_drop && self.holds_user_type_in(inst))
                    // (a function that is not from std and has a type argument is read: the
                    // code that its bounds select is decided by the arguments, so the claim,
                    // which is about the author's code, cannot stand for it. A function of
                    // std is read if it is given a type of the user's, or a `dyn`, for a
                    // parameter that its bounds let it call code of)
                    && if in_std(tcx, def) {
                        !self.user_type_gets_code(inst)
                    } else {
                        inst.args.types().next().is_none()
                    }
                    && self.gets_nothing_from_caller(inst, atomic)
                {
                    return none;
                }
                match mir_of(inst) {
                    Ok(generic) => {
                        let body = inst.instantiate_mir_and_normalize_erasing_regions(
                            tcx,
                            TypingEnv::fully_monomorphized(),
                            EarlyBinder::bind(tcx, generic.clone()),
                        );
                        let mut sc = self.scan_body(&body, Some(generic), atomic);
                        sc.covered = covered;
                        sc
                    }
                    Err(crate::mono_items::NoMir::MissingMir)
                        if std_signature_is_closed(tcx, def) =>
                    {
                        none
                    }
                    Err(r) => problem(format!(
                        "the code of `{}` is not available (its MIR is {})",
                        tcx.def_path_str(def),
                        r.describe()
                    )),
                }
            }
            InstanceKind::Intrinsic(_) => match intrinsic_problem(tcx, inst) {
                Some(p) => problem(p),
                None => none,
            },
            // (an LLVM intrinsic is a machine operation: it cannot run code of the user)
            InstanceKind::LlvmIntrinsic(_) => none,
            InstanceKind::Shim(ShimKind::DropGlue(_, Some(ty))) => {
                match self.glue_problems(ty, atomic).into_iter().next() {
                    Some(p) => problem(p.in_callee()),
                    None => none,
                }
            }
            InstanceKind::Shim(ShimKind::DropGlue(_, None)) => none,
            InstanceKind::Virtual(m, _) => {
                let tr = tcx.trait_of_assoc(m);
                if tr.is_some_and(|t| tcx.fn_trait_kind_from_def_id(t).is_some()) {
                    return problem("a call of a closure through a `dyn Fn*` object".to_string());
                }
                Scan {
                    calls: self.impls_of.get(&m).cloned().unwrap_or_default(),
                    ..Scan::default()
                }
            }
            InstanceKind::Shim(_) => match mir_of(inst) {
                Ok(body) => {
                    let body = inst.instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        TypingEnv::fully_monomorphized(),
                        EarlyBinder::bind(tcx, body.clone()),
                    );
                    self.scan_body(&body, None, atomic)
                }
                Err(r) => problem(format!(
                    "the code of the shim `{inst}` is not available (its MIR is {})",
                    r.describe()
                )),
            },
        }
    }

    /// `generic` is the body before instantiation: a call of a trait method whose arguments
    /// mention a type parameter of the function is resolved with the caller's types, so it is not
    /// named by the code (without `generic`, no call is)
    fn scan_body(
        &mut self,
        body: &Body<'tcx>,
        generic: Option<&Body<'tcx>>,
        atomic: bool,
    ) -> Scan<'tcx> {
        let tcx = self.tcx;
        let mut calls = vec![];
        let mut direct = HashSet::new();
        let mut indirect = HashSet::new();
        let named = |bb: rustc_middle::mir::BasicBlock, func: &Operand<'tcx>| -> bool {
            let Some(g) = generic else { return false };
            let _ = func;
            match g.basic_blocks[bb].terminator().kind {
                TerminatorKind::Call { ref func, .. }
                | TerminatorKind::TailCall { ref func, .. } => match func.ty(g, tcx).kind() {
                    TyKind::FnDef(d, args) => {
                        tcx.trait_of_assoc(*d).is_none()
                            || !args
                                .skip_binder()
                                .iter()
                                .any(|a| rustc_middle::ty::TypeVisitableExt::has_param(&a))
                    }
                    _ => false,
                },
                _ => false,
            }
        };
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            match &data.terminator().kind {
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(body, tcx).ty;
                    if let Some(p) = self.glue_problems(ty, atomic).into_iter().next() {
                        return Scan { problem: Some(p.in_callee()), calls, ..Scan::default() };
                    }
                }
                TerminatorKind::Call { func, target, .. } => match self.resolve(body, func) {
                    Ok(i) => {
                        // (a call that does not return, to the code that panics, is not a drop;
                        // what a callee that Verus calls `no_unwind` does when it panics is
                        // what its specification says)
                        let diverges_in_std = target.is_none() && in_std(tcx, i.def_id());
                        if !diverges_in_std {
                            calls.push(i);
                            if named(bb, func) {
                                direct.insert(i);
                            } else {
                                indirect.insert(i);
                            }
                        }
                    }
                    Err(e) => return Scan { problem: Some(e), calls, ..Scan::default() },
                },
                TerminatorKind::TailCall { func, .. } => match self.resolve(body, func) {
                    Ok(i) => {
                        calls.push(i);
                        if named(bb, func) {
                            direct.insert(i);
                        } else {
                            indirect.insert(i);
                        }
                    }
                    Err(e) => return Scan { problem: Some(e), calls, ..Scan::default() },
                },
                _ => {}
            }
        }
        direct.retain(|i| !indirect.contains(i));
        Scan { calls, direct, ..Scan::default() }
    }

    /// Whether the claim of `inst` is `no_unwind when e`
    fn has_when_claim(&self, inst: Instance<'tcx>) -> bool {
        facts_of(self.tcx, self.verus_items, self.table, inst.def_id())
            .is_some_and(|f| f.no_unwind == NoUnwindFact::NoUnwindWhen)
    }

    /// `follow` for the callee of a call in verified code, where Verus checks the condition of a
    /// `no_unwind when` claim of the callee
    fn follow_checked(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        self.when_checked = Some(root);
        self.follow(root, atomic)
    }

    /// Why running the code of `root` (the callee of a call in a verified function, where Verus
    /// relies on no unwinding) may drop a value whose `Drop` impl unwinds (or, if `atomic`, runs
    /// a `Drop` impl at all), through the functions that it calls, to any depth. `Ok` gives the
    /// verified functions that the code calls (`root` itself, if it is verified): their own code
    /// is checked in their instances, which the call relies on.
    fn follow(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        // (a verdict that rests on the condition of a `when` claim is kept for this call only;
        // the condition changes what `scan` does only for a callee whose claim is `when`, so a
        // verdict about any other root is the same as without the condition and is kept)
        let when_root = self.when_checked.take() == Some(root);
        let when_claim = when_root && self.has_when_claim(root);
        // (a call of a trait method through `dyn`: Verus checks the condition of the trait
        // method for every implementation, so the claim of each vtable entry is checked too)
        let virtual_when = when_claim && matches!(root.def, InstanceKind::Virtual(..));
        let cache = !when_claim;
        if cache {
            if let Some(p) = self.bad.get(&(root, atomic)) {
                return Err(p.clone());
            }
            if let Some(r) = self.clean.get(&(root, atomic)) {
                return Ok(r.clone());
            }
        }
        let tcx = self.tcx;
        // breadth first, each instance once; the parent gives the chain of calls
        let mut nodes: Vec<(Instance<'tcx>, Option<usize>)> = vec![(root, None)];
        // (whether the body that names the node covers it: see `scan`; a root is named by
        // verified code or through a `dyn` value, so it is covered only by its own claim)
        let mut node_covered: Vec<bool> = vec![false];
        let mut index: HashSet<(Instance<'tcx>, bool)> = HashSet::from([(root, false)]);
        let mut reached: Vec<Instance<'tcx>> = vec![];
        let chain = |nodes: &Vec<(Instance<'tcx>, Option<usize>)>, mut i: usize| {
            let mut names = vec![];
            loop {
                names.push(format!("{}", nodes[i].0));
                match nodes[i].1 {
                    Some(p) => i = p,
                    None => break,
                }
            }
            names.reverse();
            names
        };
        let mut i = 0;
        while i < nodes.len() {
            if nodes.len() > MAX_FOLLOWED {
                let p = ("is in a chain of calls that is too long to follow".to_string(), vec![]);
                if cache {
                    self.bad.insert((root, atomic), p.clone());
                }
                return Err(p);
            }
            let inst = nodes[i].0;
            self.followed += 1;
            let entry_of_when = virtual_when && nodes[i].1 == Some(0);
            let mut scan =
                self.scan(inst, atomic, node_covered[i], (i == 0 && when_claim) || entry_of_when);
            reached.append(&mut self.glue_reached);
            for g in &self.glue_followed {
                scan.direct.remove(g);
            }
            scan.calls.append(&mut self.glue_followed);
            if let Some(what) = scan.problem {
                let p = (what, chain(&nodes, i));
                if cache {
                    self.bad.insert((root, atomic), p.clone());
                }
                return Err(p);
            }
            if scan.verified {
                // Verus checked the call of `root` from verified code against the callee's
                // specification; a verified function that code Verus does not check calls has
                // no such check: it must be `no_unwind` (atomic) itself
                if i > 0 {
                    let r = reliance_of(tcx, self.verus_items, self.table, inst.def_id())
                        .unwrap_or_default();
                    if !(if atomic { r.atomic } else { r.no_unwind }) {
                        let what = if atomic {
                            "calls a verified function that is not atomic".to_string()
                        } else {
                            "calls a verified function that may unwind".to_string()
                        };
                        let p = (what, chain(&nodes, i));
                        if cache {
                            self.bad.insert((root, atomic), p.clone());
                        }
                        return Err(p);
                    }
                }
                reached.push(inst);
            }
            let body_covered = scan.covered;
            for c in scan.calls {
                // (a callee that the code names in a covered body is covered; a verdict of a
                // root, which no claim covers, does not hold for it)
                let c_covered = body_covered && scan.direct.contains(&c);
                // (a verdict that was stored for `c` does not count the condition of its claim)
                let c_when = i == 0 && virtual_when && self.has_when_claim(c);
                if !c_covered && !c_when {
                    if let Some((what, rest)) = self.bad.get(&(c, atomic)) {
                        let mut names = chain(&nodes, i);
                        names.extend(rest.iter().cloned());
                        let p = (what.clone(), names);
                        if cache {
                            self.bad.insert((root, atomic), p.clone());
                        }
                        return Err(p);
                    }
                }
                if index.contains(&(c, c_covered)) {
                    continue;
                }
                if let Some(r) = self.clean.get(&(c, atomic)) {
                    // (a verified callee reached through it must be `no_unwind`: checked when
                    // it was followed as a root, where it was not the root itself)
                    if !r.contains(&c) {
                        reached.extend(r.iter().copied());
                        index.insert((c, c_covered));
                        continue;
                    }
                }
                index.insert((c, c_covered));
                nodes.push((c, Some(i)));
                node_covered.push(c_covered);
            }
            i += 1;
        }
        reached.sort_by_cached_key(|i| format!("{i}"));
        reached.dedup();
        if cache {
            self.clean.insert((root, atomic), reached.clone());
        }
        Ok(reached)
    }
}

pub(crate) struct CheckResult {
    pub findings: Vec<DropFinding>,
    pub summary: String,
}

pub(crate) fn check_drops<'tcx>(
    tcx: TyCtxt<'tcx>,
    mono: &MonoItems<'tcx>,
    copies: &BodyCopies<'tcx>,
    table: &FunFactsTable,
    verus_items: &VerusItems,
    verbose: bool,
) -> CheckResult {
    let mut cx = Cx {
        tcx,
        verus_items,
        table,
        mono,
        impls_of: HashMap::new(),
        clean: HashMap::new(),
        bad: HashMap::new(),
        trusted: HashSet::new(),
        glue_reached: vec![],
        glue_followed: vec![],
        in_drop: false,
        inert_atomic: false,
        clean_drop: HashMap::new(),
        bad_drop: HashMap::new(),
        followed: 0,
        when_checked: None,
    };
    let mut instances: Vec<Instance<'tcx>> = mono.instances.clone();
    // (inlined callees of the extra roots whose instance cannot be formed: verified ones fail)
    let mut findings_extra_unresolved: Vec<(Instance<'tcx>, DefId, Span)> = vec![];

    // The collector starts from the functions that the crate exports and its entry point. The
    // functions of the crate that it does not reach (a function that nothing calls, or that is
    // visible only in the crate) are verified too: every function of the
    // crate that is not generic is a root here as well, with the instances that it uses, to any
    // depth (as `-C link-dead-code` would list them)
    let mut extra_users: HashMap<Instance<'tcx>, Vec<(Instance<'tcx>, Span)>> = HashMap::new();
    {
        let mut listed: HashSet<Instance<'tcx>> = instances.iter().copied().collect();
        let mut work: Vec<Instance<'tcx>> = vec![];
        for local in tcx.hir_body_owners() {
            let def = local.to_def_id();
            // (only verified code counts: the instances that unverified code makes are trusted,
            // as they are where rustc's collector does not list them)
            if reliance_of(tcx, verus_items, table, def).is_none() {
                continue;
            }
            if matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
                && !tcx.generics_of(def).requires_monomorphization(tcx)
                && tcx.constness(def) != (rustc_hir::Constness::Const { always: true })
            {
                let inst = Instance::mono(tcx, def);
                if listed.insert(inst) {
                    work.push(inst);
                }
            } else if matches!(tcx.def_kind(def), DefKind::Closure) {
                // (a closure that is made but not called: its invariant blocks are checked too)
                use rustc_middle::ty::TypeVisitableExt;
                if let TyKind::Closure(d, args) =
                    tcx.type_of(def).instantiate_identity().skip_norm_wip().kind()
                {
                    if !args.has_param() {
                        let inst = Instance::new_raw(*d, tcx.erase_and_anonymize_regions(*args));
                        if listed.insert(inst) {
                            work.push(inst);
                        }
                    }
                }
            }
        }
        let env = TypingEnv::fully_monomorphized();
        while let Some(inst) = work.pop() {
            if matches!(inst.def, InstanceKind::Item(_)) {
                instances.push(inst);
            }
            if let InstanceKind::Item(def) = inst.def {
                // (the callees that MIR inlining put into the function's code)
                if is_fn_like(tcx, def) {
                    if let Ok(body) = crate::mono_items::instance_mir(tcx, inst) {
                        for data in body.source_scopes.iter() {
                            let Some((callee, call_span)) = data.inlined else { continue };
                            match inst.try_instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                env,
                                EarlyBinder::bind(tcx, callee),
                            ) {
                                Ok(c) => {
                                    extra_users.entry(c).or_default().push((inst, call_span));
                                    if listed.insert(c) {
                                        work.push(c);
                                    }
                                }
                                Err(_) => {
                                    if facts_of(tcx, verus_items, table, callee.def_id())
                                        .is_some_and(|f| f.verified_exec())
                                    {
                                        findings_extra_unresolved.push((
                                            inst,
                                            callee.def_id(),
                                            call_span,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let Ok((used, _)) =
                tcx.items_of_instance((inst, rustc_middle::mono::CollectionMode::UsedItems))
            else {
                continue;
            };
            for u in used.iter() {
                if let rustc_middle::mono::MonoItem::Fn(c) = u.node {
                    extra_users.entry(c).or_default().push((inst, u.span));
                    if listed.insert(c) {
                        work.push(c);
                    }
                }
            }
        }
    }

    instances.sort_by_cached_key(|i| (tcx.def_path_hash(i.def_id()), format!("{i}")));
    instances.dedup();
    for inst in instances.iter() {
        if let InstanceKind::Item(def) = inst.def {
            if let Some(ai) = tcx.opt_associated_item(def) {
                cx.impls_of.entry(ai.trait_item_def_id().unwrap_or(def)).or_default().push(*inst);
            }
        }
    }

    let mut findings: Vec<DropFinding> = vec![];
    // An instance of a generic function (or of another crate's function) whose finding comes
    // only from its own `no_unwind` or atomic specification breaks that specification for the
    // type arguments of the instance. This matters where verified code relies on the
    // specification: such findings are kept by instance, and reported if a reliance point
    // reaches the instance (a call to it, also through code that Verus does not check, or a
    // drop that runs it). A function that is not generic is checked by its specification alone.
    let mut conditional: HashMap<Instance<'tcx>, Vec<DropFinding>> = HashMap::new();
    // (the instance whose specification the reliance comes from, if conditional; the
    // verified instance relied on; where)
    let mut marks: Vec<(Option<Instance<'tcx>>, Instance<'tcx>, Span)> = vec![];
    let mut nchecked = 0usize;
    for &inst in instances.iter() {
        let InstanceKind::Item(def) = inst.def else { continue };
        if !is_fn_like(tcx, def) {
            continue;
        }
        let Some(rel) = reliance_of(tcx, verus_items, table, def) else { continue };
        if is_atomically_body(tcx, verus_items, def) {
            continue;
        }
        // (a closure's arguments include its signature: it is generic if its function is)
        let generic = if tcx.is_closure_like(def) {
            tcx.generics_of(tcx.typeck_root_def_id(def)).requires_monomorphization(tcx)
        } else {
            inst.args.non_erasable_generics().next().is_some()
        };
        let note_of = |cx: &Cx<'_, 'tcx>| -> Vec<(Span, String)> {
            if !generic {
                return vec![];
            }
            let mut uses: Vec<(Instance<'tcx>, Span)> =
                cx.mono.users_of(inst).iter().map(|u| (u.user, u.span)).collect();
            uses.extend(extra_users.get(&inst).into_iter().flatten().copied());
            // (the first use in this crate's code, else the first)
            match uses.iter().find(|u| u.0.def_id().is_local()).or(uses.first()) {
                Some((_, span)) => vec![(*span, format!("the instance `{inst}` is made here"))],
                None => vec![],
            }
        };
        let local = def.as_local();
        // the body (with the markers of the invariant blocks, for a function of this crate) and
        // the calls that rely on no unwinding because of a type invariant
        let (body, inv_calls, whole_body): (Body<'tcx>, HashSet<BasicBlock>, bool) = match local {
            Some(l) => match copies.copies.get(&l) {
                Some(c) => (c.body.clone(), c.invariant_calls.clone(), false),
                None if !copies.missing.contains(&l) => continue,
                None => {
                    findings.push(DropFinding {
                        span: tcx.def_span(def),
                        msg: format!(
                            "the MIR of this function is not available to check its drops (instance `{inst}`)"
                        ),
                        notes: note_of(&cx),
                    });
                    continue;
                }
            },
            None => {
                // (the compiled MIR of another crate's function has no invariant block markers:
                // its whole body counts as inside a block)
                if !rel.any() {
                    continue;
                }
                match crate::mono_items::instance_mir(tcx, inst) {
                    Ok(b) => (b.clone(), HashSet::new(), true),
                    Err(r) => {
                        let span = cx.mono.users_of(inst).first().map(|u| u.span);
                        findings.push(DropFinding {
                            span: span.unwrap_or(tcx.def_span(def)),
                            msg: format!(
                                "the code of the verified function `{}` (instance `{inst}`) is not available (its MIR is {})",
                                tcx.def_path_str(def),
                                r.describe()
                            ),
                            notes: vec![],
                        });
                        continue;
                    }
                }
            }
        };
        let body = inst.instantiate_mir_and_normalize_erasing_regions(
            tcx,
            TypingEnv::fully_monomorphized(),
            EarlyBinder::bind(tcx, body),
        );
        nchecked += 1;
        let open = if whole_body { None } else { open_invariants(tcx, &body, verus_items) };
        let (no_unwind, atomic) = (rel.no_unwind, rel.atomic);
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            let (in_block, in_atomic_block) = if whole_body {
                (rel.block, rel.block)
            } else {
                match &open {
                    Some(m) => match m.get(&bb) {
                        Some(o) => (!o.is_empty(), o.contains(&true)),
                        None => continue, // unreachable
                    },
                    // (the markers do not nest: assume the worst)
                    None => (true, true),
                }
            };
            let invariant_call = inv_calls.contains(&bb);
            // (whether the need comes only from the instance's own specification)
            let cond =
                if (generic || !def.is_local()) && !in_block && !in_atomic_block && !invariant_call
                {
                    Some(inst)
                } else {
                    None
                };
            let need_atomic = atomic || in_atomic_block;
            let need_no_unwind = no_unwind || in_block || invariant_call;
            if !need_no_unwind && !need_atomic {
                continue;
            }
            let context = if atomic {
                "an atomic function"
            } else if in_atomic_block {
                "an atomic invariant block"
            } else if in_block {
                "an invariant block"
            } else if no_unwind {
                "a `no_unwind` function"
            } else {
                "a call that takes a mutable reference to a field of a type with a type invariant"
            };
            let term = data.terminator();
            let inst_note =
                if !generic { String::new() } else { format!(" (in the instance `{inst}`)") };
            let span = term.source_info.span;
            let mut report = |cx: &Cx<'_, 'tcx>, span: Span, msg: String| {
                let f = DropFinding { span, msg, notes: note_of(cx) };
                match cond {
                    None => findings.push(f),
                    Some(i) => conditional.entry(i).or_default().push(f),
                }
            };
            // The variables that the body of an `atomically` block names by value are moved into
            // its closure here. The compiled program has no such closure (the body is erased), so
            // it never moves them, and drops them where their scope ends: the closure's creation
            // is where the compiled program may run their drop glue. (A variable that the body
            // only borrows is a reference here, which has no drop glue. The drops that the body
            // itself has are not the compiled program's.)
            for stmt in data.statements.iter() {
                let StatementKind::Assign(assign) = &stmt.kind else { continue };
                let Rvalue::Aggregate(kind, ops) = &assign.1 else { continue };
                let rustc_middle::mir::AggregateKind::Closure(c, _) = **kind else { continue };
                if !is_atomically_body(tcx, verus_items, c) {
                    continue;
                }
                for op in ops.iter() {
                    if let Operand::Move(_) = op {
                        let ty = op.ty(&body, tcx);
                        let sp = stmt.source_info.span;
                        for m in cx.glue_problems_deep(ty, need_atomic) {
                            report(
                                &cx,
                                sp,
                                format!(
                                    "{} (the value is moved into the body of an `atomically` block, which is erased: the compiled program drops it at the end of its scope){inst_note}",
                                    m.direct(context)
                                ),
                            );
                        }
                        for r in std::mem::take(&mut cx.glue_reached) {
                            marks.push((cond, r, sp));
                        }
                    }
                }
            }
            match &term.kind {
                TerminatorKind::Drop { place, .. } if in_block || no_unwind || atomic => {
                    let ty = place.ty(&body, tcx).ty;
                    for m in cx.glue_problems_deep(ty, need_atomic) {
                        report(&cx, span, format!("{}{inst_note}", m.direct(context)));
                    }
                    for r in std::mem::take(&mut cx.glue_reached) {
                        marks.push((cond, r, span));
                    }
                }
                TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                    let diverges = matches!(&term.kind, TerminatorKind::Call { target: None, .. });
                    match cx.resolve(&body, func) {
                        // (a call that does not return, to the code that panics, is not a drop)
                        Ok(callee) if diverges && in_std(tcx, callee.def_id()) => {}
                        Ok(callee) => match cx.follow_checked(callee, need_atomic) {
                            Ok(reached) => {
                                for r in reached {
                                    marks.push((cond, r, span));
                                }
                            }
                            Err((what, chain)) => {
                                let via = if chain.len() > 1 {
                                    format!(
                                        " (`{}`)",
                                        chain
                                            .iter()
                                            .map(|c| c.as_str())
                                            .collect::<Vec<_>>()
                                            .join("` calls `")
                                    )
                                } else {
                                    String::new()
                                };
                                report(
                                    &cx,
                                    span,
                                    format!(
                                        "this calls `{}`, which {what}{via}, in {context}{inst_note}",
                                        tcx.def_path_str(callee.def_id())
                                    ),
                                );
                            }
                        },
                        Err(e) => {
                            report(&cx, span, format!("{e}, in {context}{inst_note}: not followed"))
                        }
                    }
                }
                _ => {}
            }
        }
    }
    // the instances that a reliance point reaches, to a fixpoint
    {
        let mut relied: HashMap<Instance<'tcx>, Span> = HashMap::new();
        let mut work: Vec<(Instance<'tcx>, Span)> =
            marks.iter().filter(|m| m.0.is_none()).map(|m| (m.1, m.2)).collect();
        let mut by_source: HashMap<Instance<'tcx>, Vec<(Instance<'tcx>, Span)>> = HashMap::new();
        for (c, r, sp) in marks.iter() {
            if let Some(c) = c {
                by_source.entry(*c).or_default().push((*r, *sp));
            }
        }
        while let Some((i, sp)) = work.pop() {
            if relied.contains_key(&i) {
                continue;
            }
            relied.insert(i, sp);
            work.extend(by_source.get(&i).into_iter().flatten().copied());
        }
        let mut keys: Vec<_> = conditional.keys().copied().collect();
        keys.sort_by_cached_key(|i| format!("{i}"));
        for k in keys {
            let Some(sp) = relied.get(&k) else { continue };
            for mut f in conditional.remove(&k).unwrap() {
                f.notes.push((*sp, format!("this relies on `{k}` not unwinding")));
                findings.push(f);
            }
        }
    }
    // The list is incomplete where a function has no MIR or an inlined callee cannot be
    // resolved: the instances that such code runs are missing. Instances that code which Verus
    // does not verify makes are trusted (only verified code counts), so this fails only where
    // the code is verified: a verified function whose MIR is missing (the instances of verified
    // functions that it runs could rely on no unwinding) and an inlined verified callee
    // that cannot be resolved.
    let incomplete = mono.is_incomplete();
    for &inst in mono.missing_mir.iter().filter(|_| incomplete) {
        let def = inst.def_id();
        if facts_of(tcx, verus_items, table, def).is_some_and(|f| f.verified_exec()) {
            let span = mono.users_of(inst).first().map(|u| u.span);
            findings.push(DropFinding {
                span: span.unwrap_or(tcx.def_span(def)),
                msg: format!(
                    "the code of the verified function `{}` (instance `{inst}`) is not available (its MIR is missing from its crate's metadata), so its drops cannot be checked",
                    tcx.def_path_str(def)
                ),
                notes: vec![],
            });
        }
    }
    for u in mono.unresolved_inlined.iter() {
        if facts_of(tcx, verus_items, table, u.callee).is_some_and(|f| f.verified_exec()) {
            findings.push(DropFinding {
                span: u.span,
                msg: format!(
                    "the verified function `{}`, inlined here, cannot be checked: its type arguments cannot be resolved (in `{}`)",
                    tcx.def_path_str(u.callee),
                    u.host
                ),
                notes: vec![],
            });
        }
    }
    for (host, callee, span) in findings_extra_unresolved {
        findings.push(DropFinding {
            span,
            msg: format!(
                "the verified function `{}`, inlined here, cannot be checked: its type arguments cannot be resolved (in `{host}`)",
                tcx.def_path_str(callee)
            ),
            notes: vec![],
        });
    }
    // the same finding for several instances that share a span: once each
    let mut seen = HashSet::new();
    findings.retain(|f| seen.insert((f.span, f.msg.clone())));
    findings.sort_by_key(|f| (f.span.lo(), f.span.hi()));
    let mut t: Vec<_> = cx.trusted.iter().cloned().collect();
    t.sort();
    let mut summary = String::new();
    if verbose {
        summary = format!(
            "note: --check-drops: {} mono fn items, {} checked instances, {} callee bodies followed\n",
            mono.instances.len(),
            nchecked,
            cx.followed
        );
        if !t.is_empty() {
            summary += &format!("note: --check-drops trusts the Drop impls of: {}\n", t.join(", "));
        }
    }
    CheckResult { findings, summary }
}
