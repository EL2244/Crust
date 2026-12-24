//! The pieces that build a system of an outer circuit: the shape that its parameters must hold, the placement
//! of its circuit, the stack with the inner proof's six tables, and the checks of its counts and of its
//! second parameter set (aggregate-proof-system.md, sections 5 and 6).

use crate::forms::inner::wirings::StackedInner;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Circuit;
use crate::outer::context::Shape;
use crate::outer::layout::Stack;
use crate::outer::params::Params;
use crate::outer::place;
use crate::outer::place::Goal;
use crate::outer::place::Memo;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::List;
use crate::outer::system::System;
use crate::outer::system::Type;
use std::sync::Arc;

/// The table of an outer system that holds its circuit.
pub const OUTER_CODE: usize = 0;
/// The first of the six tables of the inner proof, 8 to 13 (aggregate-proof-system.md, section 6).
pub const DATA_CODE: usize = 8;
/// The coordinates that name a table in a stack.
pub const CODE_BITS: usize = 4;
/// The field of a system's label that names an outer system.
pub(crate) const SYS_OUTER: u64 = 1;

/// The kind of a circuit from its parameters and its statement's format. It refuses parameters in the other
/// format, a layout beyond the bounds of the constraint system or larger than the stack, parameters that the
/// format refuses, and a statement that does not fit.
pub(crate) fn shape(p: Params, last: bool, f: Format, st: &Stack) -> Result<Kind, String> {
    if p.last() != last {
        return Err("the shape is in another format".into());
    }
    if p.lay.mu > 29 || p.lay.mi > 25 {
        return Err("the shape: the layout is beyond its bounds (MU 29, M 30)".into());
    }
    if p.lay.mu > st.mu || p.lay.m() > st.m {
        return Err(format!("the shape: the layout is larger than the stack {st:?}"));
    }
    if let Some(why) = p.refusal() {
        return Err(format!("the shape: {why}"));
    }
    let k = Kind { params: p, fmt: f, ix: 0 };
    if k.valid() { Ok(k) } else { Err("the shape does not hold its statement".into()) }
}
/// Places a recorded circuit in the layout of its kind.
pub(crate) fn placed(s: Shape, k: &Kind, memo: &mut Memo) -> Result<Arc<Circuit>, String> {
    place::place_with(s, &Goal::default(), Some(k.params.lay), memo)
        .map(Arc::new)
        .ok_or_else(|| format!("a circuit does not fit {:?}", k.params.lay))
}
/// The system of these kinds on the stack of the inner proof: the circuits from table 0 on, the inner proof's
/// six tables from table 8 on, and an unsatisfiable table at every other place. It keys the system and checks
/// its stack and its round errors.
pub(crate) fn system(
    kinds: Vec<Kind>,
    mut types: Vec<Type>,
    base: &StackedInner,
    label: u64,
    list: List,
) -> Result<System, String> {
    types.resize(DATA_CODE, Type::Unsat);
    types.extend(StackedInner::data(&base.sys).into_iter().map(|d| Type::Data(Arc::new(d))));
    System::new_keyed(base.st, kinds, types, label, list)
}
/// The inner proof on a stack, if the stack holds its six tables at DATA_CODE.
pub(crate) fn base(inner: InnerSystem, st: Stack) -> Result<StackedInner, String> {
    let (mu, m) = StackedInner::dims(&inner);
    if st.lty != CODE_BITS || st.mu < mu || st.m < m {
        return Err(format!("the stack {st:?} does not hold the inner proof's tables"));
    }
    Ok(StackedInner { sys: inner, st, ty0: DATA_CODE })
}

/// Checks the claims that each circuit folds and the children that it verifies: want lists (table, claims,
/// children).
pub(crate) fn counts(sys: &System, want: &[(usize, usize, usize)]) -> Result<(), String> {
    #[cfg(feature = "cheat")]
    if crate::cheat::left_out(crate::cheat::Rule::FirstClaim) {
        return Ok(());
    }
    for &(code, claims, kids) in want {
        let c = &sys.circs()[code];
        if c.folds != [claims] || c.children.len() != kids {
            return Err(format!(
                "code {code} folds {:?} claims and verifies {} children, not [{claims}] and {kids}",
                c.folds,
                c.children.len()
            ));
        }
    }
    Ok(())
}

/// The kind of the system's circuit under a second parameter set. It refuses the system's own set, parameters
/// with another layout or that are not valid, and a set whose least line of round errors misses the target.
pub(crate) fn other_set(sys: &System, own_set: bool, r: Params) -> Result<Kind, String> {
    let own = &sys.kinds[0];
    if own_set || r.lay != own.params.lay || !r.valid() {
        return Err("the parameter set is the system's own, or its parameters do not fit the circuit".into());
    }
    let kind = Kind { params: r, ..own.clone() };
    if !crate::outer::system::ledger_runs(&kind).meets() {
        return Err("the parameter set's least ledger line is below the target".into());
    }
    Ok(kind)
}
