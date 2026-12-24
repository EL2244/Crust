//! The engine's counts, distributions, gaps, cuts and bounds. They are one joint fit for at most 128 parties
//! and for layouts within the caps.
use crate::ring::{BASE, ESCROW, I192, Modulus, N};

/// The distribution Chain: draws of the Gaussian of width 13.2 times the weights a_1 to a_draws, plus one
/// more draw times the extra weight unless that is 0.
#[derive(Clone, Copy)]
pub struct Chain {
    /// The number of weighted draws.
    pub draws: usize,
    /// The extra weight.
    pub extra: I192,
}

/// The rank of the escrow, and the elements of the escrow's subring that hold (sk, uk).
pub const RANK: usize = 6;
pub const ESCROWED: usize = 2 * N / ESCROW;

/// The rows of each projection matrix, and the elements of the base subring that the projection masks ym
/// fill.
pub const ROWS: usize = 256;
pub const YM: usize = 3 * ROWS / BASE;

/// The linking claims of each projection, and the modulus of each projection. The second projection reads the
/// noise of Ka and Kb, which are mod Q2.
pub const LINKS_EACH: usize = 4;
pub const LINKS: usize = 3 * LINKS_EACH;
pub const LINK_MODULI: [Modulus; 3] = [Modulus::Q1, Modulus::Q2, Modulus::Q3];

/// The lanes of the opening claims, and the digits of a lane's weights with their base.
pub const LANES: usize = 3;
pub const DIGITS: usize = 8;
pub const RADIX: i64 = 45;

/// All claims, and the elements of the base subring that the committed relation Cm holds.
pub const CLAIMS: usize = LINKS + LANES * DIGITS;
pub const LOW: usize = YM + CLAIMS;

/// The modulus of claim c.
pub const fn claim_modulus(c: usize) -> Modulus {
    if c < LINKS { LINK_MODULI[c / LINKS_EACH] } else { Modulus::Q1 }
}

/// The distributions of the noise nz_k of a ciphertext, of the projection masks ym_1 to ym_3, of the product
/// masks pm_p, of the opening claims' tails beside their interval masks, of lk and fk, of the tails of their
/// masks, of all other masks, and of the wide values of share conversion.
pub const NOISE: Chain = Chain::times(16, 3);
pub const PROJECTION_MASKS: [Chain; 3] = [Chain::times(21, 4), Chain::times(5, 3), Chain::plain(6)];
pub const PRODUCT_MASK: Chain = Chain::plain(45);
pub const OPENING_TAIL: Chain = Chain::plain(51);
pub const KEY: Chain = Chain::times(13, 3);
pub const KEY_MASK: Chain = Chain::times(15, 2);
pub const MASK: Chain = Chain::plain(3);
/// The wide integers that hide shares when they move from mod P to mod q.
pub const WIDE: Chain = Chain::plain(13);

/// A mask uniform on [-size, size), with the margin of its inner range [-size + margin, size - margin).
#[derive(Clone, Copy)]
pub struct Interval {
    pub size: I192,
    pub margin: I192,
}

/// x times 2^k.
const fn times(x: u64, k: u32) -> I192 {
    I192::pow2(k).mul_u64(x)
}

pub const OPENING_INTERVAL: Interval = Interval { size: times(9, 152), margin: times(15, 134) };
pub const KEY_INTERVAL: Interval = Interval { size: times(3, 47), margin: times(17, 15) };

/// The gaps Upsilon (of the joint key) and Theta (of the escrow and commitment).
pub const UPSILON: I192 = times(29, 54);
pub const THETA: I192 = times(1, 40);

/// The low bits that Ko and its first move drop.
pub const KEY_CUT: u32 = 41;
pub const KEY_MASK_CUT: u32 = 47;

/// The bits of the projections and of a response, with their signs.
pub const PROJECTION_BITS: [u32; 3] = [67, 22, 23];
pub const RESPONSE_BITS: u32 = 14;

/// The bits of a party's values in the multiply step: 40 plus the bit length of 15 times the parties.
pub const fn product_bits(parties: usize) -> u32 {
    40 + (15 * parties).ilog2() + 1
}

/// One party's bounds in E1, E2, E5 (twice) and E7. A check on sums takes them times the count of parties,
/// and E2 times its square.
pub const KEY_STEP_BOUND: I192 = times(27, 38);
pub const SQUARES_BOUNDS: [I192; 3] = [times(17, 127), times(5, 39), times(3, 42)];
pub const RESPONSE_BOUND: I192 = times(4_600, 0);
pub const KEY_RESPONSE_BOUND: I192 = times(27, 45);
pub const OPENING_BOUND: I192 = times(19, 151);
