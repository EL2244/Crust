//! The sums over the signers for moraine-flat.md, section 5, steps 4 and 5.
//!
//! key_side gives A_0 to A_4, -A_5 and Om*, matrix_side gives S without its error digits, and public_side the
//! half form's cx and wx. Module plain computes them one element at a time, and module quick on eight lanes.
pub mod plain;
#[cfg(feature = "vector")]
pub mod quick;
#[cfg(not(feature = "vector"))]
pub use plain::*;
#[cfg(feature = "vector")]
pub use quick::*;

/// The most signers in a sum. The bounds on unreduced sums rest on it.
pub const MAX_SIGNERS: usize = 1 << 10;
// Every class in the parameter table has at most MAX_SIGNERS slots.
const _: () = {
    let mut i = 0;
    while i < crate::pins::PINS.len() {
        assert!(1 << crate::pins::PINS[i].n <= MAX_SIGNERS);
        i += 1
    }
};
