//! Shamir shares modulo the prime of the responses. Party i has the point i + 1.
use glaze::ring::Int;
use glaze_joined::rows::RESPONSE_PRIME;
use glaze_joined::wire::prime;

/// The Lagrange weight at x of member i on the points of a public set.
pub fn weight(set: &[usize], i: usize, x: i64) -> u32 {
    let (mut above, mut below) = (1u32, 1u32);
    for at in 0..set.len() {
        if set[at] != i {
            above = prime::mul(above, prime::reduce_signed(x - set[at] as i64 - 1));
            below = prime::mul(below, prime::reduce_signed(i as i64 - set[at] as i64));
        }
    }
    prime::mul(above, prime::inverse(below as i64))
}

/// The share times a public factor, as centred residues, with zeros up to polys polynomials.
pub fn scaled(share: &[[u32; 256]], factor: u32, polys: usize) -> Vec<Int> {
    let (mut out, half) = (vec![[0i64; 256]; polys], (RESPONSE_PRIME - 1) / 2);
    for j in 0..share.len() {
        for c in 0..256 {
            let value = prime::reduce(prime::mul(share[j][c], factor) as u64 + half as u64) as i64 - half;
            out[j][c] = value;
        }
    }
    out
}

/// One step of Horner's rule at the point of party i: acc becomes acc (i + 1) + next.
pub fn step(acc: &mut [[u32; 256]], i: usize, next: &[[u32; 256]]) {
    for j in 0..acc.len() {
        for c in 0..256 {
            acc[j][c] = prime::reduce(acc[j][c] as u64 * (i as u64 + 1) + next[j][c] as u64);
        }
    }
}
