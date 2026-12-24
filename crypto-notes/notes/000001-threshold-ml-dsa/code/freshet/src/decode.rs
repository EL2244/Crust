//! Reed-Solomon decoding up to half the distance, by the extended Euclidean algorithm (Gao). Polynomials are lists
//! of coefficients, lowest first, with no zero at the end. No input is secret.
use crate::setting::Setting;
use mldsa::ring::{add, mul, sub};
use range_keys::share::inverse;

fn trim(p: &mut Vec<u32>) {
    while !p.is_empty() && p[p.len() - 1] == 0 {
        p.pop();
    }
}

/// The value at x.
pub fn evaluate(p: &[u32], x: u32) -> u32 {
    let mut y = 0;
    for k in 0..p.len() {
        y = add(mul(y, x), p[p.len() - 1 - k]);
    }
    y
}

/// p (X - x) + c.
fn step(p: &mut Vec<u32>, x: u32, c: u32) {
    p.push(0);
    let mut k = p.len() - 1;
    while k > 0 {
        p[k] = sub(p[k - 1], mul(x, p[k]));
        k -= 1;
    }
    p[0] = sub(c, mul(x, p[0]));
}

/// One level of Newton's divided differences.
fn differences(setting: &Setting, x: &[u32], d: &mut [u32], level: usize) {
    let mut k = x.len() - 1;
    while k >= level {
        d[k] = mul(sub(d[k], d[k - 1]), setting.inverse_gap(x[k], x[k - level]));
        k -= 1;
    }
}

/// The polynomial of least degree through the points.
fn interpolate(setting: &Setting, x: &[u32], y: &[u32]) -> Vec<u32> {
    let mut d = y.to_vec();
    for level in 1..x.len() {
        differences(setting, x, &mut d, level);
    }
    let mut p = Vec::new();
    for k in 0..x.len() {
        step(&mut p, x[x.len() - 1 - k], d[x.len() - 1 - k]);
    }
    trim(&mut p);
    p
}

/// The product of all X - x.
fn vanishing(x: &[u32]) -> Vec<u32> {
    let mut p = Vec::new();
    p.push(1);
    for k in 0..x.len() {
        step(&mut p, x[k], 0);
    }
    p
}

/// Takes c X^shift b from a, which is long enough.
fn take(a: &mut [u32], b: &[u32], c: u32, shift: usize) {
    for k in 0..b.len() {
        a[k + shift] = sub(a[k + shift], mul(c, b[k]));
    }
}

/// Leaves the remainder of a by b in a, and gives the quotient. b is not zero.
fn divide(a: &mut Vec<u32>, b: &[u32]) -> Vec<u32> {
    let lead = inverse(b[b.len() - 1]);
    let mut quotient = vec![0; (a.len() + 1).saturating_sub(b.len())];
    while a.len() >= b.len() {
        let shift = a.len() - b.len();
        quotient[shift] = mul(a[a.len() - 1], lead);
        take(a, b, quotient[shift], shift);
        trim(a);
    }
    quotient
}

/// a - q b.
fn less_product(a: &[u32], q: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = a.to_vec();
    while out.len() < q.len() + b.len() {
        out.push(0);
    }
    for k in 0..q.len() {
        take(&mut out, b, q[k], k);
    }
    trim(&mut out);
    out
}

/// The polynomial of this degree or less that misses at most (len - degree - 1) / 2 of the points, if there is one.
/// Otherwise it gives None or a polynomial that misses more. The points are distinct parties, more than degree.
pub fn nearest(setting: &Setting, x: &[u32], y: &[u32], degree: usize) -> Option<Vec<u32>> {
    let mut high = vanishing(x);
    let mut low = interpolate(setting, x, y);
    let mut earlier = Vec::new();
    let mut factor = Vec::new();
    factor.push(1);
    while 2 * low.len() > x.len() + degree + 2 {
        let quotient = divide(&mut high, &low);
        let next = less_product(&earlier, &quotient, &factor);
        (high, low) = (low, high);
        earlier = factor;
        factor = next;
    }
    let found = divide(&mut low, &factor);
    if low.is_empty() && found.len() <= degree + 1 { Some(found) } else { None }
}
