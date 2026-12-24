//! Matrices of ring elements, slots and norms. Everything is flat and row-major.

use crate::ring::Ring;
use crate::zq::Zq;
use alloc::vec::Vec;

/// The values (NTT form) of ring elements given by integer coefficients.
pub fn to_ntt(rg: &Ring, a: &[i64]) -> Vec<u64> {
    let mut v = rg.zq.vfrom_i64(a);
    rg.ntt_vec(&mut v);
    v
}

/// The values of ring elements given by coefficients mod q.
pub fn ntt_of(rg: &Ring, a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    rg.ntt_vec(&mut v);
    v
}

/// Appends column j of a matrix.
fn push_column(deg: usize, x: &[u64], rows: usize, cols: usize, j: usize, out: &mut Vec<u64>) {
    let mut i = 0;
    while i < rows {
        let o = (i * cols + j) * deg;
        out.extend_from_slice(&x[o..o + deg]);
        i += 1;
    }
}

/// The transpose of a rows x cols matrix.
pub fn transpose(deg: usize, x: &[u64], rows: usize, cols: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < cols {
        push_column(deg, x, rows, cols, j, &mut out);
        j += 1;
    }
    out
}

/// The product of x (a x k) and y (k x b), on values.
pub fn matmul(rg: &Ring, x: &[u64], a: usize, k: usize, y: &[u64], b: usize) -> Vec<u64> {
    let len = k * rg.n;
    let mut out = Vec::new();
    let mut i = 0;
    while i < a {
        let row = rg.matvec_t(y, k, b, &x[i * len..(i + 1) * len]);
        out.extend_from_slice(&row);
        i += 1;
    }
    out
}

/// Writes a to out[off], out[off + stride], ...
pub fn scatter(a: &[i64], off: usize, stride: usize, out: &mut [i64]) {
    let mut c = 0;
    while c < a.len() {
        out[off + stride * c] = a[c];
        c += 1;
    }
}

/// Position of coefficient 0 of slot j, for s slots per ring element.
pub fn slot_base(deg: usize, s: usize, j: usize) -> usize {
    j / s * deg + j % s
}

/// Ring elements from a list of slots of d coefficients each.
pub fn from_slots(deg: usize, s: usize, d: usize, a: &[i64]) -> Vec<i64> {
    let mut out = alloc::vec![0i64; a.len()];
    let n = a.len() / d;
    let mut j = 0;
    while j < n {
        scatter(&a[j * d..(j + 1) * d], slot_base(deg, s, j), s, &mut out);
        j += 1;
    }
    out
}

/// The squared norm of integers below 2^47 in absolute value.
pub fn norm_sq(a: &[i64]) -> u128 {
    let mut s = 0u128;
    let mut i = 0;
    while i < a.len() {
        let x = a[i] as i128;
        s += (x * x) as u128;
        i += 1;
    }
    s
}

/// The squared norm of the centred coefficients a[lo..hi].
pub fn norm_sq_q(z: &Zq, a: &[u64], lo: usize, hi: usize) -> u128 {
    norm_sq(&z.vcentre(&a[lo..hi]))
}
