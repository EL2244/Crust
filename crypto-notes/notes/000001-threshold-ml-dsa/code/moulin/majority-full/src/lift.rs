//! Two public roundings of the signing layer. `round_to_q` is step 2 of Lift (section 4.2): y = round((q x +
//! dth)/P) mod q, on a rounding party's lifted term x in [0, P) and a dither dth. `phase` is rd of section
//! 4.3: rd(w) = round(2^14 w/q) mod 2^14, on w in [0, q). No quotient ends in a half, since P and q are odd.
//! x and dth are secret, so no step branches or divides on them, and y comes from a centred residue mod P.
use crate::field::{Fp, Fq, Q};

const P: i128 = crate::field::P as i128;

/// Returns y = round((q x + dth)/P) mod q, for x in [0, P) and |dth| < 2^62.
///
/// It uses the form y = dth + e mod q, where e is the centred residue of -q x - dth mod P. Since P is 1 mod
/// q, P round((q x + dth)/P) = q x + dth + e gives the same y without a division.
pub fn round_to_q(x: Fp, dither: i128) -> Fq {
    // Adding 2^40 q, which is 0 mod q, lifts dth + e above 0 and keeps it below 2^64.
    let e = residue(x, dither).centred();
    Fq::reduce((dither + e as i128 + ((Q as i128) << 40)) as u64)
}

/// Returns the residue -q x - dth mod P, before it is centred.
pub fn residue(x: Fp, dither: i128) -> Fp {
    // Adding 2^19 P, which exceeds 2^62 and is 0 mod P, lifts the dither above 0 and keeps it below 2^64.
    -(Fp::from_i64(Q as i64) * x) - Fp::reduce((dither + (P << 19)) as u64)
}

/// ceil(2^63/(2q)). It exceeds 2^63/(2q) by e/(2q) with e < 2q < 2^24, so for n < 2^39 the product of n and
/// this constant, over 2^63, exceeds n/(2q) by less than 1/(2q), and its floor is floor(n/(2q)). The division
/// therefore needs no correction step.
const RECIPROCAL: u64 = ((1u64 << 63) + 2 * Q as u64 - 1) / (2 * Q as u64);

/// Returns rd(w) = floor((2^15 w + q)/(2q)) mod 2^14, which is round(2^14 w/q) mod 2^14, for w in [0, q).
pub fn phase(w: Fq) -> u16 {
    let n = ((w.value() as u64) << 15) + Q as u64;
    ((n as u128 * RECIPROCAL as u128) >> 63) as u16 & 0x3fff
}
