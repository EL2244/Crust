//! The six constants that change for layouts of at most 656 ciphertexts and 728 pairs whose matrix B has norm at most
//! 4.2. All others are those of the short fit.
pub use crate::engine::params::*;
use crate::ring::I192;

/// The mask ym_1 takes one more weight of the chain, and then 0.6 times that weight, rounded down.
pub const PROJECTION_MASKS: [Chain; 3] = [
    Chain { draws: 22, extra: I192::from_i64(187_917_426_909_946_968) },
    Chain::times(5, 3),
    Chain::plain(6),
];
pub const PRODUCT_MASK: Chain = Chain::times(45, 2);
pub const OPENING_TAIL: Chain = Chain::times(51, 3);
pub const OPENING_INTERVAL: Interval =
    Interval { size: I192::pow2(152).mul_u64(9), margin: I192::pow2(136).mul_u64(9) };
pub const PROJECTION_BITS: [u32; 3] = [68, 22, 23];
pub const SQUARES_BOUNDS: [I192; 3] = [I192::pow2(133), I192::pow2(39).mul_u64(5), I192::pow2(42).mul_u64(3)];
