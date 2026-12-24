//! Shamir shares modulo p'. Party i has the point i + 1.
use crate::prime;
use crate::prime::PRIME;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::SignedPoly;

/// The Lagrange weight at x of member i on the points of a public set.
pub(crate) fn weight(set: &[usize], i: usize, x: usize) -> u32 {
    let (mut above, mut below) = (1u32, 1u32);
    for a in 0..set.len() {
        if set[a] != i {
            above = prime::mul(above, prime::reduce_signed(x as i64 - set[a] as i64 - 1));
            below = prime::mul(below, prime::reduce_signed(i as i64 - set[a] as i64));
        }
    }
    prime::mul(above, prime::inverse(below))
}
/// The share times a public factor, as centred residues.
pub(crate) fn scaled(share: &[Poly], factor: u32) -> Wiped<Vec<SignedPoly>> {
    let (mut out, half) = (Wiped::new(vec![[0; 256]; share.len()]), (PRIME - 1) / 2);
    for p in 0..256 * share.len() {
        let lifted = prime::mul(share[p / 256][p % 256], factor).wrapping_add(half);
        out.0[p / 256][p % 256] = (prime::reduce(u64::from(lifted)) as i32).wrapping_sub(half as i32);
    }
    out
}
/// One step of Horner's rule at the point of party i: acc becomes acc (i + 1) + next.
pub(crate) fn step(acc: &mut [Poly], i: usize, next: &[Poly]) {
    for p in 0..256 * acc.len() {
        let up = u64::from(acc[p / 256][p % 256]).wrapping_mul(i as u64 + 1);
        acc[p / 256][p % 256] = prime::reduce(up.wrapping_add(u64::from(next[p / 256][p % 256])));
    }
}
/// Adds the share times a public factor.
pub(crate) fn add_times(sum: &mut [Poly], share: &[Poly], factor: u32) {
    for p in 0..256 * sum.len() {
        let term = u64::from(share[p / 256][p % 256]).wrapping_mul(u64::from(factor));
        sum[p / 256][p % 256] = prime::reduce(term.wrapping_add(u64::from(sum[p / 256][p % 256])));
    }
}
