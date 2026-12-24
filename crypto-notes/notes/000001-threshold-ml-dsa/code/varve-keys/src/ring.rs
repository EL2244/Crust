//! The ring of ML-KEM-1024. Algorithm numbers are those of FIPS 203. A vector is 1,024 values, four
//! polynomials in turn. All maps are linear, so they run on shares as on values.
use varve::field::{add, mul, sub};

/// The values of a vector.
pub const VECTOR: usize = 1024;

/// The seven low bits of i in the opposite order.
fn reversed(i: usize) -> usize {
    let mut out = 0;
    for bit in 0..7usize {
        out |= ((i >> bit) & 1) << (6 - bit);
    }
    out
}

/// 17 to the power of the bit reversal of i, for i below 128.
fn zetas() -> [u16; 128] {
    let mut powers = [1; 128];
    for i in 1..128 {
        powers[i] = mul(powers[i - 1], 17);
    }
    let mut out = [0; 128];
    for i in 0..128 {
        out[i] = powers[reversed(i)];
    }
    out
}

/// One layer of butterflies of NTT (Algorithm 9).
fn forward(f: &mut [u16], zetas: &[u16; 128], len: usize) {
    for j in 0..128 {
        let block = j / len;
        let at = 2 * len * block + j % len;
        let t = mul(zetas[128 / len + block], f[at + len]);
        let low = f[at];
        f[at + len] = sub(low, t);
        f[at] = add(low, t);
    }
}

/// One layer of butterflies of the inverse (Algorithm 10).
fn backward(f: &mut [u16], zetas: &[u16; 128], len: usize) {
    for j in 0..128 {
        let block = j / len;
        let at = 2 * len * block + j % len;
        let (low, high) = (f[at], f[at + len]);
        f[at] = add(low, high);
        f[at + len] = mul(zetas[256 / len - 1 - block], sub(high, low));
    }
}

/// NTT on each polynomial of a vector.
pub fn ntt(v: &mut [u16]) {
    let zetas = zetas();
    for step in 0..7 * (v.len() / 256) {
        let i = step / 7;
        forward(&mut v[256 * i..256 * (i + 1)], &zetas, 128 >> (step % 7));
    }
}

/// The inverse NTT on each polynomial of a vector.
pub fn inverse_ntt(v: &mut [u16]) {
    let zetas = zetas();
    for step in 0..7 * (v.len() / 256) {
        let i = step / 7;
        backward(&mut v[256 * i..256 * (i + 1)], &zetas, 2 << (step % 7));
    }
    for j in 0..v.len() {
        v[j] = mul(v[j], 3303);
    }
}

/// Adds MultiplyNTTs(a, b) (Algorithms 11 and 12) to sum.
fn add_product(sum: &mut [u16], a: &[u16], b: &[u16], zetas: &[u16; 128]) {
    for i in 0..128 {
        let gamma = mul(17, mul(zetas[i], zetas[i]));
        let (a0, a1, b0, b1) = (a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1]);
        let even = add(mul(a0, b0), mul(mul(a1, b1), gamma));
        let odd = add(mul(a0, b1), mul(a1, b0));
        let (old_even, old_odd) = (sum[2 * i], sum[2 * i + 1]);
        sum[2 * i] = add(old_even, even);
        sum[2 * i + 1] = add(old_odd, odd);
    }
}

/// The matrix of the seed rho (Algorithm 13, lines 3 to 7) times a vector in NTT form.
pub fn matrix_times(rho: &[u8], v: &[u16]) -> Vec<u16> {
    let zetas = zetas();
    let mut out = vec![0; VECTOR];
    for place in 0..16 {
        let (i, j) = (place / 4, place % 4);
        let entry = crate::hash::matrix_entry(rho, i, j);
        add_product(&mut out[256 * i..256 * (i + 1)], &entry, &v[256 * j..256 * (j + 1)], &zetas);
    }
    out
}
