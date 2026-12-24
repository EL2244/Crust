//! The switch for faults. The crate as built has no place where a fault can strike, so there the switch does nothing,
//! and a play runs the same moves with no fault. A variant adds such a place and joins it to this call.

/// Arms the fault that a variant has added, with a value that says where and how often it strikes. Zero disarms it.
pub fn arm(value: u64) {
    let _ = value;
}
