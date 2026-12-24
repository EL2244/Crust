//! Sums over rows of values mod q.
use mldsa::ring::{add, mul, sub};
use range_keys::share::{inner, inverse, reduce_wide};
use zeroize::Zeroize;

fn add_scaled(sum: &mut [u64], row: &[u32], weight: u32) {
    for k in 0..sum.len() {
        sum[k] = sum[k].wrapping_add((row[k] as u64).wrapping_mul(weight as u64));
    }
}

/// The weighted sum of the rows of these parties, on the n places from place at.
pub fn blend_of(rows: &[Vec<u32>], parties: &[u32], weights: &[u32], at: usize, n: usize) -> Vec<u32> {
    let mut sum = vec![0u64; n];
    for j in 0..parties.len() {
        add_scaled(&mut sum, &rows[parties[j] as usize - 1][at..at + n], weights[j]);
    }
    let mut out = Vec::with_capacity(n);
    for k in 0..n {
        out.push(reduce_wide(sum[k]));
    }
    sum.zeroize();
    out
}

/// The weights that one repeat of a test reads on len values in chunks of this width.
pub fn weight_count(len: usize, width: usize) -> usize {
    width + (len + width - 1) / width
}

/// The sum of alpha(a) beta(k) times value k of chunk a. The weights are the betas, then the alphas.
pub fn score(values: &[u32], width: usize, weights: &[u32]) -> u32 {
    let mut total = 0;
    let mut at = 0;
    while at < values.len() {
        let len = if values.len() - at < width { values.len() - at } else { width };
        total = add(total, mul(weights[width + at / width], inner(&values[at..at + len], weights)));
        at += len;
    }
    total
}

/// The scores of a row that ends in one mask for each repeat.
pub fn masked_scores(row: &[u32], width: usize, repeats: usize, weights: &[u32], out: &mut Vec<u32>) {
    let len = row.len() - repeats;
    for r in 0..repeats {
        out.push(add(row[len + r], score(&row[..len], width, &weights[weight_count(len, width) * r..])));
    }
}

/// The coefficients of the polynomial that is one at point j and zero at the other points.
fn basis(points: &[u32], j: usize) -> Vec<u32> {
    let mut p = vec![0; points.len()];
    let mut below = 1;
    p[0] = 1;
    for k in 0..points.len() {
        if k != j {
            times_root(&mut p, points[k]);
            below = mul(below, sub(points[j], points[k]));
        }
    }
    let scale = inverse(below);
    for e in 0..p.len() {
        p[e] = mul(p[e], scale);
    }
    p
}

/// p (X - x), where the last coefficient of p is zero.
fn times_root(p: &mut [u32], x: u32) {
    let mut e = p.len() - 1;
    while e > 0 {
        p[e] = sub(p[e - 1], mul(x, p[e]));
        e -= 1;
    }
    p[0] = sub(0, mul(x, p[0]));
}

/// For each power of X, the weights that carry values at distinct points to its coefficient.
pub fn to_coefficients(points: &[u32]) -> Vec<Vec<u32>> {
    let mut out = vec![vec![0; points.len()]; points.len()];
    for j in 0..points.len() {
        let p = basis(points, j);
        for e in 0..points.len() {
            out[e][j] = p[e];
        }
    }
    out
}

/// Whether two vectors of one length are equal. Only the verdict shows.
pub fn same(a: &[u32], b: &[u32]) -> bool {
    let mut differ = 0;
    for k in 0..a.len() {
        differ |= a[k] ^ b[k];
    }
    ct::open(differ == 0)
}
