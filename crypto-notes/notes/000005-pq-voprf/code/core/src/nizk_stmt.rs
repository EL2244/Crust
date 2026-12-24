//! The client's statement: for each copy g, the derived values are ct[g] - M w[g] over R_q, where M is the key
//! matrix [[A^T, U], [t B^T, t V]] with tag rows below it.
//! Committed values: r[0..G) | beta[0..G). Derived values: e[0..G) | w^[0..G) | e'[0..G).
use crate::ntt::Ntt;
use crate::zq::{AccVec, Zq};
use alloc::vec;
use alloc::vec::Vec;

/// Ring degree, copies, rank n, columns m per key block, nb = tau m elements of beta per copy, and
/// nx tag rows (0 or m). Tag row i has x0 in column n + i and x1 in column n + m + i.
#[derive(Clone, Copy)]
pub struct Shape {
    pub deg: usize,
    pub copies: usize,
    pub n: usize,
    pub m: usize,
    pub nb: usize,
    pub nx: usize,
}

/// Writes ring element l of v, optionally conjugated (X -> X^-1), into lane l of the w lanes of out.
fn put_lane(z: &Zq, v: &[u64], deg: usize, w: usize, l: usize, conj: bool, out: &mut [u64]) {
    let a = &v[l * deg..(l + 1) * deg];
    out[l] = a[0];
    let mut c = 1;
    while c < deg {
        out[c * w + l] = if conj { z.neg(a[deg - c]) } else { a[c] };
        c += 1;
    }
}

/// Lane l of v.
fn get_lane(v: &[u64], deg: usize, w: usize, l: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(deg);
    let mut c = 0;
    while c < deg {
        out.push(v[c * w + l]);
        c += 1;
    }
    out
}

/// Appends lane l of v, optionally conjugated.
fn push_lane(z: &Zq, v: &[u64], deg: usize, w: usize, l: usize, conj: bool, out: &mut Vec<u64>) {
    out.push(v[l]);
    let mut c = 1;
    while c < deg {
        out.push(if conj { z.neg(v[(deg - c) * w + l]) } else { v[c * w + l] });
        c += 1;
    }
}

fn interleave(z: &Zq, v: &[u64], deg: usize, w: usize, conj: bool) -> Vec<u64> {
    let mut out = vec![0u64; deg * w];
    let mut l = 0;
    while l < w {
        put_lane(z, v, deg, w, l, conj, &mut out);
        l += 1;
    }
    out
}

/// The NTTs of the w ring elements in v, optionally conjugated first.
pub fn ntt_many(z: &Zq, t: &Ntt, v: &[u64], deg: usize, w: usize, conj: bool) -> Vec<Vec<u64>> {
    let mut x = interleave(z, v, deg, w, conj);
    t.fwd(z, &mut x);
    let mut out = Vec::with_capacity(w);
    let mut l = 0;
    while l < w {
        out.push(get_lane(&x, deg, w, l));
        l += 1;
    }
    out
}

/// The coefficients of the w ring elements whose NTTs are in v, optionally conjugated.
pub fn intt_many(z: &Zq, t: &Ntt, v: &[u64], deg: usize, w: usize, conj: bool) -> Vec<u64> {
    let mut x = interleave(z, v, deg, w, false);
    t.inv(z, &mut x);
    let mut out = Vec::with_capacity(deg * w);
    let mut l = 0;
    while l < w {
        push_lane(z, &x, deg, w, l, conj, &mut out);
        l += 1;
    }
    out
}

/// sum_i m[i][j] * gh[i] over the key rows.
fn column_acc(z: &Zq, m: &[Vec<Vec<u64>>], j: usize, gh: &[Vec<u64>], deg: usize) -> AccVec {
    let mut acc = AccVec::new(deg);
    let mut i = 0;
    while i < m.len() {
        acc.mac(z, &m[i][j], &gh[i]);
        i += 1;
    }
    acc
}

/// M^T gh in the NTT domain.
fn transpose_mul(z: &Zq, s: &Shape, m: &[Vec<Vec<u64>>], x0: &[u64], x1: &[u64], gh: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::with_capacity((s.n + s.nb) * s.deg);
    let mut j = 0;
    while j < s.n + s.nb {
        let mut acc = column_acc(z, m, j, gh, s.deg);
        if s.n <= j && j < s.n + s.nx {
            acc.mac(z, x0, &gh[s.m + j]);
        } else if s.n + s.m <= j && j < s.n + s.m + s.nx {
            acc.mac(z, x1, &gh[j]);
        }
        out.extend_from_slice(&acc.finish(z));
        j += 1;
    }
    out
}

/// The derived values of copy g: e[g] | w^[g] | e'[g].
fn derived_of(s: &Shape, v: &[u64], g: usize) -> Vec<u64> {
    let a = s.n * s.deg;
    let b = s.m * s.deg;
    let c = s.nx * s.deg;
    let ob = s.copies * a;
    let oc = ob + s.copies * b;
    let mut out = v[g * a..(g + 1) * a].to_vec();
    out.extend_from_slice(&v[ob + g * b..ob + (g + 1) * b]);
    out.extend_from_slice(&v[oc + g * c..oc + (g + 1) * c]);
    out
}

/// The vector a with <a, w> = <ge, M w> for all w, on coefficients, over all copies.
/// m, x0 and x1 are in NTT form.
pub fn adjoint(z: &Zq, t: &Ntt, s: &Shape, m: &[Vec<Vec<u64>>], x0: &[u64], x1: &[u64], ge: &[u64]) -> Vec<u64> {
    let a = s.n * s.deg;
    let b = s.nb * s.deg;
    let mut out = Vec::with_capacity(s.copies * (a + b));
    let mut ob = Vec::with_capacity(s.copies * b);
    let mut g = 0;
    while g < s.copies {
        let gh = ntt_many(z, t, &derived_of(s, ge, g), s.deg, s.n + s.m + s.nx, true);
        let v = intt_many(z, t, &transpose_mul(z, s, m, x0, x1, &gh), s.deg, s.n + s.nb, true);
        out.extend_from_slice(&v[0..a]);
        ob.extend_from_slice(&v[a..a + b]);
        g += 1;
    }
    out.extend_from_slice(&ob);
    out
}

/// sum_j row[j] * wh[j].
fn row_mul(z: &Zq, row: &[Vec<u64>], wh: &[Vec<u64>], deg: usize) -> Vec<u64> {
    let mut acc = AccVec::new(deg);
    let mut j = 0;
    while j < row.len() {
        acc.mac(z, &row[j], &wh[j]);
        j += 1;
    }
    acc.finish(z)
}

fn key_mul(z: &Zq, m: &[Vec<Vec<u64>>], wh: &[Vec<u64>], deg: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(m.len() * deg);
    let mut i = 0;
    while i < m.len() {
        out.extend_from_slice(&row_mul(z, &m[i], wh, deg));
        i += 1;
    }
    out
}

fn tag_mul(z: &Zq, s: &Shape, x0: &[u64], x1: &[u64], wh: &[Vec<u64>], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < s.nx {
        let mut acc = AccVec::new(s.deg);
        acc.mac(z, x0, &wh[s.n + i]);
        acc.mac(z, x1, &wh[s.n + s.m + i]);
        out.extend_from_slice(&acc.finish(z));
        i += 1;
    }
}

/// M w over all copies, in the order of the derived values.
pub fn forward(z: &Zq, t: &Ntt, s: &Shape, m: &[Vec<Vec<u64>>], x0: &[u64], x1: &[u64], w: &[u64]) -> Vec<u64> {
    let a = s.n * s.deg;
    let b = s.nb * s.deg;
    let c = s.m * s.deg;
    let x = s.nx * s.deg;
    let ob = s.copies * a;
    let mut out = Vec::with_capacity(s.copies * (a + c + x));
    let mut oc = Vec::with_capacity(s.copies * c);
    let mut ox = Vec::with_capacity(s.copies * x);
    let mut g = 0;
    while g < s.copies {
        let mut wg = w[g * a..(g + 1) * a].to_vec();
        wg.extend_from_slice(&w[ob + g * b..ob + (g + 1) * b]);
        let wh = ntt_many(z, t, &wg, s.deg, s.n + s.nb, false);
        let mut y = key_mul(z, m, &wh, s.deg);
        tag_mul(z, s, x0, x1, &wh, &mut y);
        let v = intt_many(z, t, &y, s.deg, s.n + s.m + s.nx, false);
        out.extend_from_slice(&v[0..a]);
        oc.extend_from_slice(&v[a..a + c]);
        ox.extend_from_slice(&v[a + c..a + c + x]);
        g += 1;
    }
    out.extend_from_slice(&oc);
    out.extend_from_slice(&ox);
    out
}
