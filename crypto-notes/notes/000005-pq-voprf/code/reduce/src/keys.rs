//! Public keys from challenges. Challenges are given by their coefficients, row by row.

use crate::draw::{small, small_words, uniform_ring, WIDE};
use alloc::vec::Vec;
use sylvanite_core::keygen::{diagonal, lifts};
use sylvanite_core::linalg::{matmul, ntt_of, transpose};
use sylvanite_core::params::FP_WORDS;
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::wire::put_fp;

/// The matrices on values, and the PRF keys that the reduction knows (zero otherwise).
pub struct Start {
    pub a: Vec<u64>,
    pub b: Vec<u64>,
    pub u: Vec<u64>,
    pub v: Vec<u64>,
    pub k0: F,
    pub k1: F,
}

/// The rows x cols matrix whose column i is y, with earlier columns from x and later ones from w.
fn mix(deg: usize, rows: usize, cols: usize, i: usize, x: &[u64], y: &[u64], w: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut e = 0;
    while e < rows * cols {
        let col = e % cols;
        if col < i {
            out.extend_from_slice(&x[e * deg..(e + 1) * deg]);
        } else if col == i {
            let r = e / cols;
            out.extend_from_slice(&y[r * deg..(r + 1) * deg]);
        } else {
            out.extend_from_slice(&w[e * deg..(e + 1) * deg]);
        }
        e += 1;
    }
    out
}

fn wides(cx: &Ctx, n: usize, c: &[u64], o: usize) -> Vec<F> {
    let mut k = Vec::new();
    let mut b = 0;
    while b < n {
        k.push(cx.fc.from_wide(&c[o + b * FP_WORDS..o + (b + 1) * FP_WORDS]));
        b += 1;
    }
    k
}

/// x s + e for x of a x k and s of k x b elements.
fn sample(cx: &Ctx, x: &[u64], a: usize, k: usize, s: &[u64], b: usize, e: &[u64]) -> Vec<u64> {
    let mut y = matmul(&cx.rg, x, a, k, s, b);
    cx.rg.zq.vadd(&mut y, e);
    y
}

/// Adds t^-1 [k~_0 I | k~_1 I] to v.
fn start(cx: &Ctx, a: Vec<u64>, b: Vec<u64>, u: Vec<u64>, v0: Vec<u64>, k: &[F]) -> Start {
    let mut v = v0;
    cx.rg.zq.vadd(&mut v, &diagonal(cx, &cx.rg.scale(&cx.tinv, &lifts(cx, k))));
    let k1 = if cx.s.tau == 2 { k[1] } else { cx.fc.zero() };
    Start { a, b, u, v, k0: k[0], k1 }
}

/// Words for P_r, P_u, P_v and the keys.
fn words_p(cx: &Ctx) -> usize {
    let tm = cx.s.tau * cx.s.m;
    2 * small_words(cx, cx.s.n * tm) + small_words(cx, cx.s.m * tm) + cx.s.tau * FP_WORDS
}

pub fn words_b(cx: &Ctx) -> usize {
    let nm = cx.s.n * cx.s.m;
    2 * small_words(cx, nm) + words_p(cx) + WIDE * nm * cx.s.deg
}

/// The challenge is A and column i of B. Coins: S, E, P_r, P_u, P_v, keys, uniform columns.
pub fn key_b(cx: &Ctx, a0: &[u64], y: &[u64], i: usize, c: &[u64]) -> Start {
    let deg = cx.s.deg;
    let n = cx.s.n;
    let m = cx.s.m;
    let tm = cx.s.tau * m;
    let o1 = small_words(cx, n * m);
    let o2 = 2 * o1;
    let o3 = o2 + small_words(cx, n * tm);
    let o4 = o3 + small_words(cx, n * tm);
    let o5 = o4 + small_words(cx, m * tm);
    let a = ntt_of(&cx.rg, a0);
    let real = sample(cx, &a, n, n, &small(cx, n * m, c, 0), m, &small(cx, n * m, c, o1));
    let b = mix(deg, n, m, i, &uniform_ring(cx, n * m, c, o2 + words_p(cx)), &ntt_of(&cx.rg, y), &real);
    let pr = small(cx, n * tm, c, o2);
    let u = sample(cx, &transpose(deg, &a, n, n), n, n, &pr, tm, &small(cx, n * tm, c, o3));
    let v = sample(cx, &transpose(deg, &b, n, m), m, n, &pr, tm, &small(cx, m * tm, c, o4));
    start(cx, a, b, u, v, &wides(cx, cx.s.tau, c, o5))
}

pub fn words_uv(cx: &Ctx) -> usize {
    words_p(cx) + WIDE * (cx.s.n + cx.s.m) * cx.s.tau * cx.s.m * cx.s.deg
}

/// The challenge is [A^T; B^T] and column i of [U; V - t^-1 k~]. Coins: P_r, P_u, P_v, keys, uniform columns.
pub fn key_uv(cx: &Ctx, m0: &[u64], y0: &[u64], i: usize, c: &[u64]) -> Start {
    let deg = cx.s.deg;
    let n = cx.s.n;
    let m = cx.s.m;
    let tm = cx.s.tau * m;
    let o1 = small_words(cx, n * tm);
    let o2 = 2 * o1;
    let o3 = o2 + small_words(cx, m * tm);
    let o4 = words_p(cx);
    let mx = ntt_of(&cx.rg, m0);
    let y = ntt_of(&cx.rg, y0);
    let at = &mx[0..n * n * deg];
    let bt = &mx[n * n * deg..(n + m) * n * deg];
    let pr = small(cx, n * tm, c, 0);
    let ru = sample(cx, at, n, n, &pr, tm, &small(cx, n * tm, c, o1));
    let rv = sample(cx, bt, m, n, &pr, tm, &small(cx, m * tm, c, o2));
    let u = mix(deg, n, tm, i, &uniform_ring(cx, n * tm, c, o4), &y[0..n * deg], &ru);
    let v = mix(deg, m, tm, i, &uniform_ring(cx, m * tm, c, o4 + WIDE * n * tm * deg), &y[n * deg..(n + m) * deg], &rv);
    start(cx, transpose(deg, at, n, n), transpose(deg, bt, m, n), u, v, &wides(cx, cx.s.tau, c, o3))
}

pub fn words_prf(cx: &Ctx) -> usize {
    let tm = cx.s.tau * cx.s.m;
    (cx.s.tau - 1) * FP_WORDS + WIDE * cx.s.deg * (cx.s.n * cx.s.n + cx.s.n * cx.s.m + cx.s.n * tm + cx.s.m * tm)
}

/// A uniform public key. Coins: k_1, A, B, U, V.
pub fn key_prf(cx: &Ctx, c: &[u64]) -> Start {
    let n = cx.s.n;
    let m = cx.s.m;
    let tm = cx.s.tau * m;
    let w = WIDE * cx.s.deg;
    let o0 = (cx.s.tau - 1) * FP_WORDS;
    let o1 = o0 + w * n * n;
    let o2 = o1 + w * n * m;
    let o3 = o2 + w * n * tm;
    let k1 = if cx.s.tau == 2 { cx.fc.from_wide(&c[0..FP_WORDS]) } else { cx.fc.zero() };
    Start {
        a: uniform_ring(cx, n * n, c, o0),
        b: uniform_ring(cx, n * m, c, o1),
        u: uniform_ring(cx, n * tm, c, o2),
        v: uniform_ring(cx, m * tm, c, o3),
        k0: cx.fc.zero(),
        k1,
    }
}

/// enc(chi(k0 + x)) for x = enc^-1(point); empty if point is not an encoding.
pub fn symbol(cx: &Ctx, k0: &F, point: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    match cx.fc.from_bytes(point) {
        Some(x) => put_fp(cx, &cx.chi(&cx.fc.add(k0, &x)), &mut out),
        None => {}
    }
    out
}
