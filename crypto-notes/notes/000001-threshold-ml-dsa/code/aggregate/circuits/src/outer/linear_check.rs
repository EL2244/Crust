//! The linear check below the Keccak layers (aggregate-proof-system.md, section 7.1) and the ring switch of
//! the inner format (moraine-tree.md, section 2, step 2).
use crate::outer::field::*;

use super::layout::Layout;
use std::sync::OnceLock;

pub use crate::outer::bit_claim::BitClaim;
pub use crate::outer::bit_claim::RS_CHALS;
pub use crate::outer::bit_claim::sqrt_fast;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod check;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use check::*;

/// Steps of the ring switch that one challenge serves.
pub const RS_STEP: usize = 64 / RS_CHALS;

/// The banks of each class.
pub fn class_ranges(lay: &Layout) -> [(usize, usize); 4] {
    [(0, 0), (0, lay.nb), (lay.nb, lay.nb + lay.na), (lay.nb + lay.na, 1 << lay.lb_front())]
}
/// The class of bank `b`.
pub fn bank_class(lay: &Layout, b: usize) -> usize {
    class_ranges(lay).iter().position(|&(lo, hi)| b >= lo && b < hi).unwrap_or(3)
}
/// The kinds of rows that read lanes of a state.
pub const LANE_KINDS: [usize; 4] = [0, 1, 4, 5];
/// The column of lane `l` in the rows of a kind, if it has one.
pub fn lane_col(l: usize, kind: usize) -> Option<usize> {
    match kind {
        0 => {
            if l < 16 {
                Some(l)
            } else if l == 23 {
                Some(22)
            } else {
                None
            }
        }
        1 => {
            if l < 16 {
                Some(l)
            } else if l == 16 {
                None
            } else {
                Some(l - 1)
            }
        }
        4 | 5 => Some(24 + l),
        _ => None,
    }
}
/// `frob^-i(X^z)` for `i, z < 64`.
pub fn unfrob() -> &'static Vec<[u64; 64]> {
    static U: OnceLock<Vec<[u64; 64]>> = OnceLock::new();
    U.get_or_init(|| (0..64).map(|i| crate::outer::arr::from_fn(|z| kpow2k(1 << z, (64 - i) % 64))).collect())
}
