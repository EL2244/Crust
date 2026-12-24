//! Two roundings. The first moves a share from mod P to mod q with no interaction: y = round((q x + dither)/P) mod q
//! takes multiples of P to multiples of q, so the results sum to the scaled nonce up to the dithers. The second cuts a
//! coefficient of w to 14 bits. Neither branches or divides on its input, and no quotient ends in a half.
use crate::field::{Fp, Fq, Q};

const P: i128 = crate::field::P as i128;

/// The bound on the size of a dither.
pub const DITHER_BOUND: i128 = 1 << 62;

/// round((q x + dither)/P) mod q, for |dither| < 2^62. With e the centred residue of -q x - dither mod P, the rounded
/// quotient times P is q x + dither + e, and P = 1 mod q gives dither + e mod q.
pub fn round_to_q(x: Fp, dither: i128) -> Fq {
    // Adding 2^40 q keeps the sum in [0, 2^64).
    let e = residue(x, dither).centred();
    Fq::reduce((dither + e as i128 + ((Q as i128) << 40)) as u64)
}

/// -q x - dither mod P.
pub fn residue(x: Fp, dither: i128) -> Fp {
    // Adding 2^19 P keeps the dither in [0, 2^64).
    -(Fp::from_i64(Q as i64) * x) - Fp::reduce((dither + (P << 19)) as u64)
}

/// ceil(2^63/(2q)). For n < 2^39, n times it over 2^63 passes n/(2q) by less than 1/(2q), so the floor is exact.
const RECIPROCAL: u64 = ((1u64 << 63) + 2 * Q as u64 - 1) / (2 * Q as u64);

/// The phase of w: round(2^14 w/q) mod 2^14.
pub fn phase(w: Fq) -> u16 {
    let n = ((w.value() as u64) << 15) + Q as u64;
    ((n as u128 * RECIPROCAL as u128) >> 63) as u16 & 0x3fff
}

#[cfg(test)]
mod tests;
