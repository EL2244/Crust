//! Samplers on given uniform words.

use alloc::vec::Vec;
use sylvanite_core::linalg::{ntt_of, to_ntt};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::sample::cbd2;

/// Words per value modulo q.
pub const WIDE: usize = 5;
/// Tries per Gaussian coordinate.
pub const TRIES: usize = 2048;

fn wide(q: u64, c: &[u64], o: usize) -> u64 {
    let mut r = 0u128;
    let mut i = WIDE;
    while i > 0 {
        i -= 1;
        r = ((r << 64) + c[o + i] as u128) % (q as u128);
    }
    r as u64
}

/// n values modulo q from the 5 n words at o.
pub fn uniform(q: u64, n: usize, c: &[u64], o: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(wide(q, c, o + WIDE * i));
        i += 1;
    }
    out
}

/// count uniform ring elements, on values.
pub fn uniform_ring(cx: &Ctx, count: usize, c: &[u64], o: usize) -> Vec<u64> {
    ntt_of(&cx.rg, &uniform(cx.s.q, count * cx.s.deg, c, o))
}

pub fn small_words(cx: &Ctx, count: usize) -> usize {
    (count * cx.s.deg + 15) / 16
}

/// count ring elements with CBD(2) coefficients, on values.
pub fn small(cx: &Ctx, count: usize, c: &[u64], o: usize) -> Vec<u64> {
    let mut a = alloc::vec![0i64; count * cx.s.deg];
    cbd2(&c[o..o + small_words(cx, count)], &mut a);
    to_ntt(&cx.rg, &a)
}

fn pass(cs: &[u64], y: u64, c: &[u64], o: usize) -> bool {
    let mut ok = true;
    let mut r = y;
    let mut i = 0;
    while i < cs.len() {
        if r % 2 == 1 && c[o + i] >= cs[i] {
            ok = false;
        }
        r /= 2;
        i += 1;
    }
    ok
}

pub fn gauss_words(cs: &[u64], n: usize) -> usize {
    n * TRIES * (cs.len() + 1)
}

/// A Gaussian value in [-2^(b-1), 2^(b-1)) by rejection, for b <= 28; 0 if every try fails.
/// It reads from o on and returns the position after the words read.
fn gauss_one(cs: &[u64], b: u32, c: &[u64], o: usize) -> (i64, usize) {
    let h = 1u64 << (b - 1);
    let mut r = 0;
    let mut at = o;
    let mut t = 0;
    while t < TRIES {
        let u = c[at] % (2 * h);
        let x = if u >= h { u - h } else { h - u };
        let ok = pass(cs, x * x, c, at + 1);
        at += cs.len() + 1;
        if ok {
            r = u as i64 - h as i64;
            t = TRIES;
        } else {
            t += 1;
        }
    }
    (r, at)
}

/// n values, from gauss_words(cs, n) words read in order.
pub fn gauss(cs: &[u64], b: u32, n: usize, c: &[u64]) -> Vec<i64> {
    let mut out = Vec::new();
    let mut at = 0;
    let mut i = 0;
    while i < n {
        let (x, p) = gauss_one(cs, b, c, at);
        out.push(x);
        at = p;
        i += 1;
    }
    out
}
