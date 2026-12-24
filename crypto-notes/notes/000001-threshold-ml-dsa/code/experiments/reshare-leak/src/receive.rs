//! Three forms of the step in which a receiver removes its pads from the sum that the coordinator delivers.
//!
//! Each takes the delivered word `x` and the integer sum `pads` of the receiver's secret pads. The two repairs also take
//! the number of dealers.
use crate::{P, Q, sub};

/// The form of the receiving step that an honest party runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// It lifts the difference to its centred value modulo P.
    Faulty,
    /// It has no lift, but tests the range after the pads are removed.
    LateRefusal,
    /// It tests the range on the delivered word alone.
    Fixed,
}

/// The step with a centred lift. The branch reads the pads, so the result is off by P for some pads.
pub fn receive_faulty(x: u64, pads: u64) -> Option<u64> {
    let difference = (x % P + P - pads % P) % P;
    if difference > P / 2 { Some(sub(difference, P)) } else { Some(difference % Q) }
}

/// A repair that still leaks. The result is right whenever there is one, but the refusal reads the pads.
pub fn receive_late_refusal(x: u64, pads: u64, dealers: u16) -> Option<u64> {
    if x >= pads && x - pads >= dealers as u64 * Q { None } else { Some(sub(x, pads)) }
}

/// The repair. The refusal reads public values alone, and the result is affine in `x` modulo q.
pub fn receive_fixed(x: u64, pads: u64, dealers: u16) -> Option<u64> {
    if x >= dealers as u64 * Q { None } else { Some(sub(x, pads)) }
}

/// Runs the named form.
pub fn receive(form: Form, x: u64, pads: u64, dealers: u16) -> Option<u64> {
    match form {
        Form::Faulty => receive_faulty(x, pads),
        Form::LateRefusal => receive_late_refusal(x, pads, dealers),
        Form::Fixed => receive_fixed(x, pads, dealers),
    }
}
