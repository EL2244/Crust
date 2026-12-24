//! Shamir shares of vectors mod q, and weighted sums of a holding.
use crate::shape::LOT;
use mldsa::Q;
use mldsa::ring::{add, mul, reduce, sub};
use zeroize::Zeroize;

/// x mod q, for x below 2^61. 2^32 is 4,193,792 mod q.
pub fn reduce_wide(x: u64) -> u32 {
    reduce((x >> 32).wrapping_mul(4193792).wrapping_add(x & 0xffff_ffff))
}

/// The inverse mod q of a public value other than zero.
pub fn inverse(x: u32) -> u32 {
    let mut result = 1;
    let mut base = x;
    let mut e = Q - 2;
    while e > 0 {
        if e % 2 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        e /= 2;
    }
    result
}

fn weight(points: &[u32], j: usize, at: u32) -> u32 {
    let mut above = 1;
    let mut below = 1;
    for k in 0..points.len() {
        if k != j {
            above = mul(above, sub(at, points[k]));
            below = mul(below, sub(points[j], points[k]));
        }
    }
    mul(above, inverse(below))
}

/// The Lagrange weights that carry values at distinct points to the value at one point.
pub fn lagrange(points: &[u32], at: u32) -> Vec<u32> {
    let mut weights = Vec::new();
    for j in 0..points.len() {
        weights.push(weight(points, j, at));
    }
    weights
}

fn add_scaled(sum: &mut [u64], row: &[u32], weight: u32) {
    for k in 0..sum.len() {
        sum[k] = sum[k].wrapping_add((row[k] as u64).wrapping_mul(weight as u64));
    }
}

/// The weighted sum of at most 64 rows, on the n places from place at.
pub fn blend(rows: &[Vec<u32>], weights: &[u32], at: usize, n: usize) -> Vec<u32> {
    let mut sum = vec![0u64; n];
    for j in 0..weights.len() {
        add_scaled(&mut sum, &rows[j][at..at + n], weights[j]);
    }
    let mut out = Vec::with_capacity(n);
    for k in 0..n {
        out.push(reduce(sum[k]));
    }
    sum.zeroize();
    out
}

/// The inner product of two vectors of fewer than 2^15 values.
pub fn inner(a: &[u32], b: &[u32]) -> u32 {
    let mut sum: u64 = 0;
    for k in 0..a.len() {
        sum = sum.wrapping_add((a[k] as u64).wrapping_mul(b[k] as u64));
    }
    reduce_wide(sum)
}

/// The numbers below n.
pub fn every(n: usize) -> Vec<usize> {
    let mut all = Vec::new();
    for a in 0..n {
        all.push(a);
    }
    all
}

/// The number of weights that a test with this many repeats reads.
pub fn weight_count(repeats: usize, lots: usize) -> usize {
    repeats * (LOT + lots)
}

/// Repeat r of a test on the listed lots: the sum of alpha(r, a) beta(r, k) times value k of lot a, for k from place
/// from on. The weights of a repeat are the betas, then the alphas.
pub fn score(values: &[u32], lots: &[usize], from: usize, weights: &[u32], r: usize) -> u32 {
    let base = r * (LOT + lots.len());
    let mut total = 0;
    for j in 0..lots.len() {
        let at = LOT * lots[j];
        let part = inner(&values[at + from..at + LOT], &weights[base + from..base + LOT]);
        total = add(total, mul(weights[base + LOT + j], part));
    }
    total
}

/// Adds b to a, value by value.
pub fn add_values(a: &mut [u32], b: &[u32]) {
    for k in 0..a.len() {
        a[k] = add(a[k], b[k]);
    }
}

/// Takes b from a, value by value.
pub fn sub_values(a: &mut [u32], b: &[u32]) {
    for k in 0..a.len() {
        a[k] = sub(a[k], b[k]);
    }
}
