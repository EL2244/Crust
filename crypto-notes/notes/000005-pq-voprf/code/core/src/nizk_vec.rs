//! Vector helpers for the proof system. A vector over K is a list of at most e planes over F_q;
//! missing planes are zero.
use crate::zq::{AccVec, Zq};
use crate::ext::{Ext, K, K0};
use crate::pack::pack;
use alloc::vec;
use alloc::vec::Vec;

/// sum_i x[i] * rows[i], on the first len entries of each row.
pub fn lincomb(z: &Zq, x: &[u64], rows: &[Vec<u64>], len: usize) -> Vec<u64> {
    let mut acc = AccVec::new(len);
    let mut i = 0;
    while i < x.len() {
        acc.axpy(z, x[i], &rows[i][0..len]);
        i += 1;
    }
    acc.finish(z)
}

/// The inner product of each of the first n rows with pw.
pub fn dots(z: &Zq, rows: &[Vec<u64>], n: usize, pw: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        out.push(z.dot(&rows[i], pw));
        i += 1;
    }
    out
}

/// Cuts v[off..off + n * len] into n rows of length len.
pub fn cut(v: &[u64], off: usize, n: usize, len: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(n);
    let mut o = off;
    let mut i = 0;
    while i < n {
        out.push(v[o..o + len].to_vec());
        o += len;
        i += 1;
    }
    out
}

/// The rows one after another.
pub fn concat(rows: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        out.extend_from_slice(&rows[i]);
        i += 1;
    }
    out
}

/// Entry c of every plane.
pub fn column(v: &[Vec<u64>], c: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(v[i][c]);
        i += 1;
    }
    out
}

/// Entries lo..hi of every plane.
pub fn window(v: &[Vec<u64>], lo: usize, hi: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(v[i][lo..hi].to_vec());
        i += 1;
    }
    out
}

/// hi - lo over K.
pub fn kv_sub(z: &Zq, hi: &[Vec<u64>], lo: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let n = if hi.len() < lo.len() { lo.len() } else { hi.len() };
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        if i >= lo.len() {
            out.push(hi[i].clone());
        } else if i >= hi.len() {
            out.push(vscale(z, &lo[i], z.q - 1));
        } else {
            out.push(vsub(z, &hi[i], &lo[i]));
        }
        i += 1;
    }
    out
}

/// lo + r * d over K for vectors of length len; mr = kmat(r). Two zero vectors give a zero vector.
pub fn kv_fold(z: &Zq, mr: &[Vec<u64>], lo: &[Vec<u64>], d: &[Vec<u64>], len: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::new();
    if d.len() == 0 && lo.len() == 0 {
        return out;
    }
    let mut i = 0;
    while i < mr.len() {
        let t = lincomb(z, &mr[i][0..d.len()], d, len);
        if i < lo.len() {
            out.push(vadd(z, &lo[i], &t));
        } else {
            out.push(t);
        }
        i += 1;
    }
    out
}

/// 2e - 1 accumulators, one per power of Y.
pub fn kacc_new(e: usize, len: usize) -> Vec<AccVec> {
    let mut out = Vec::with_capacity(2 * e - 1);
    let mut i = 0;
    while i < 2 * e - 1 {
        out.push(AccVec::new(len));
        i += 1;
    }
    out
}

fn kacc_mac_plane(z: &Zq, acc: &mut Vec<AccVec>, i: usize, a: &[u64], b: &[Vec<u64>]) {
    let mut j = 0;
    while j < b.len() {
        acc[i + j].mac(z, a, &b[j]);
        j += 1;
    }
}

/// acc += a * b entrywise over K.
pub fn kacc_mac(z: &Zq, acc: &mut Vec<AccVec>, a: &[Vec<u64>], b: &[Vec<u64>]) {
    let mut i = 0;
    while i < a.len() {
        kacc_mac_plane(z, acc, i, &a[i], b);
        i += 1;
    }
}

/// The accumulated vector over K, with Y^e replaced by beta.
pub fn kacc_finish(z: &Zq, e: usize, beta: u64, acc: &[AccVec]) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(e);
    let mut i = 0;
    while i < e {
        let lo = acc[i].finish(z);
        if i + 1 < e {
            let hi = acc[i + e].finish(z);
            out.push(vadd(z, &lo, &vscale(z, &hi, beta)));
        } else {
            out.push(lo);
        }
        i += 1;
    }
    out
}

/// The sum of the entries of v.
pub fn vsum(z: &Zq, v: &[u64]) -> u64 {
    let mut s = 0;
    let mut i = 0;
    while i < v.len() {
        s = z.add(s, v[i]);
        i += 1;
    }
    s
}

/// The sum of the entries of a vector over K.
pub fn kv_sum(z: &Zq, v: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(vsum(z, &v[i]));
        i += 1;
    }
    out
}

/// The unit vector e_c of length len, as a vector over K.
pub fn kv_unit(len: usize, c: usize) -> Vec<Vec<u64>> {
    let mut v = vec![0u64; len];
    v[c] = 1;
    let mut out = Vec::with_capacity(1);
    out.push(v);
    out
}

/// v placed at offset lo in a zero vector of length len.
pub fn placed(v: &[u64], lo: usize, len: usize) -> Vec<u64> {
    let mut out = vec![0u64; lo];
    out.extend_from_slice(v);
    out.resize(len, 0);
    out
}

/// v in reverse order.
pub fn reversed(v: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(v.len());
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        out.push(v[i]);
    }
    out
}

/// The packed words of v.
pub fn packed(bits: u32, v: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    pack(bits, v, &mut out);
    out
}

pub fn vadd(z: &Zq, a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = a.to_vec();
    z.vadd(&mut out, b);
    out
}

pub fn vsub(z: &Zq, a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = a.to_vec();
    z.vsub(&mut out, b);
    out
}

pub fn vscale(z: &Zq, a: &[u64], x: u64) -> Vec<u64> {
    let mut out = a.to_vec();
    z.vscale(&mut out, x);
    out
}

fn to_k(r: &[u64]) -> K {
    let mut o = K0;
    let mut i = 0;
    while i < r.len() {
        o[i] = r[i];
        i += 1;
    }
    o
}

/// The e x e matrix of multiplication by r in K.
pub fn kmat(z: &Zq, x: &Ext, r: &[u64]) -> Vec<Vec<u64>> {
    let m = x.mulmat(z, &to_k(r));
    let mut out = Vec::with_capacity(x.e);
    let mut i = 0;
    while i < x.e {
        out.push(m[i][0..x.e].to_vec());
        i += 1;
    }
    out
}

/// 1 / r in K.
pub fn kinv(z: &Zq, x: &Ext, r: &[u64]) -> Vec<u64> {
    x.kinv(z, &to_k(r))[0..x.e].to_vec()
}

/// Whether a[i] = b[i] for all i < a.len().
pub fn same(a: &[u64], b: &[u64]) -> bool {
    let mut d = 0;
    let mut i = 0;
    while i < a.len() {
        d |= a[i] ^ b[i];
        i += 1;
    }
    d == 0
}
