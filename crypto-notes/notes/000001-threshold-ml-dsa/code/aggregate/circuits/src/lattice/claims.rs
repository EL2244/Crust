//! The order of the rounds of the product trees (aggregate-inner-proof.md, section 1, Dense). Every point
//! lists its lowest coordinate first.

/// The order in which a layer binds its n >= 3 row coordinates, and how many of them come before the position
/// coordinates: row n - 1 down to 3, then the positions from 0 up, then rows 2, 1 and 0.
#[cfg(feature = "wide")]
pub(crate) fn row_order(n: usize) -> (Vec<usize>, usize) {
    ((0..n).rev().collect(), n - 3)
}
/// The layers of a product tree of this height from its roots down, as log2 of their arity: height mod 2
/// layers of arity 2, then floor(height / 2) of arity 4.
pub fn schedule(height: usize) -> Vec<usize> {
    core::iter::repeat_n(1, height & 1).chain(core::iter::repeat_n(2, height / 2)).collect()
}
