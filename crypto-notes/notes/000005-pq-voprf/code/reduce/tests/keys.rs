//! Keys from challenges, in a suite whose dimensions all differ. The coins are read in the stated order, to their end.
use sylvanite_core::keygen::{diagonal, lifts};
use sylvanite_core::linalg::{matmul, ntt_of, transpose};
use sylvanite_core::params::FP_WORDS;
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::suites::V192T;
use sylvanite_reduce::draw::{small, uniform_ring};
use sylvanite_reduce::keys::*;
use sylvanite_reduce::omu::{Conf, Phase, step};

struct Coins<'a>(&'a Ctx, Vec<u64>, usize);
impl<'a> Coins<'a> {
    fn new(cx: &'a Ctx, n: usize) -> Self {
        Coins(cx, (1..=n as u64).map(|i| i.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(i as u32)).collect(), 0)
    }
    fn next(&mut self, n: usize) -> usize {
        self.2 += n;
        self.2 - n
    }
    fn small(&mut self, count: usize) -> Vec<u64> {
        let at = self.next(count * self.0.s.deg / 16);
        small(self.0, count, &self.1, at)
    }
    fn uniform(&mut self, count: usize) -> Vec<u64> {
        let at = self.next(5 * count * self.0.s.deg);
        uniform_ring(self.0, count, &self.1, at)
    }
    fn key(&mut self) -> F {
        let at = self.next(FP_WORDS);
        self.0.fc.from_wide(&self.1[at..at + FP_WORDS])
    }
}

fn sum(cx: &Ctx, mut a: Vec<u64>, b: &[u64]) -> Vec<u64> {
    cx.rg.zq.vadd(&mut a, b);
    a
}
/// Columns before i from x, column i from y, later ones from w.
fn columns(deg: usize, cols: usize, i: usize, x: &[u64], y: &[u64], w: &[u64]) -> Vec<u64> {
    let rows = x.chunks(cols * deg).zip(y.chunks(deg)).zip(w.chunks(cols * deg));
    rows.flat_map(|((x, y), w)| [&x[..i * deg], y, &w[(i + 1) * deg..]].concat()).collect()
}
fn ramp(cx: &Ctx, count: usize) -> Vec<u64> {
    (0..(count * cx.s.deg) as u64).map(|x| x * x + count as u64).collect()
}
fn check(cx: &Ctx, got: Start, want: [Vec<u64>; 4], k: [F; 2], c: Coins) {
    assert!([got.a, got.b, got.u, got.v] == want && cx.fc.eq(&got.k0, &k[0]) & cx.fc.eq(&got.k1, &k[1]) == 1);
    assert_eq!(c.2, c.1.len());
}
fn with_keys(cx: &Ctx, v: Vec<u64>, k: &[F]) -> Vec<u64> {
    sum(cx, v, &diagonal(cx, &cx.rg.scale(&cx.tinv, &lifts(cx, k))))
}

#[test]
fn a_column_of_b() {
    let cx = &Ctx::new(&V192T);
    let (deg, n, m, tm) = (cx.s.deg, cx.s.n, cx.s.m, 2 * cx.s.m);
    let (a0, y, mut c) = (ramp(cx, n * n), ramp(cx, n), Coins::new(cx, words_b(cx)));
    let (s, e, pr, pu, pv) = (c.small(n * m), c.small(n * m), c.small(n * tm), c.small(n * tm), c.small(m * tm));
    let (k, free, a) = ([c.key(), c.key()], c.uniform(n * m), ntt_of(&cx.rg, &a0));
    let b = columns(deg, m, 2, &free, &ntt_of(&cx.rg, &y), &sum(cx, matmul(&cx.rg, &a, n, n, &s, m), &e));
    let u = sum(cx, matmul(&cx.rg, &transpose(deg, &a, n, n), n, n, &pr, tm), &pu);
    let v = sum(cx, matmul(&cx.rg, &transpose(deg, &b, n, m), m, n, &pr, tm), &pv);
    check(cx, key_b(cx, &a0, &y, 2, &c.1), [a, b, u, with_keys(cx, v, &k)], k, c);
}

#[test]
fn a_column_of_u_and_v() {
    let cx = &Ctx::new(&V192T);
    let (deg, n, m, tm) = (cx.s.deg, cx.s.n, cx.s.m, 2 * cx.s.m);
    let (m0, y0, mut c) = (ramp(cx, (n + m) * n), ramp(cx, n + m), Coins::new(cx, words_uv(cx)));
    let (pr, noise) = (c.small(n * tm), [c.small(n * tm), c.small(m * tm)].concat());
    let (k, free, mx) = ([c.key(), c.key()], c.uniform((n + m) * tm), ntt_of(&cx.rg, &m0));
    let real = sum(cx, matmul(&cx.rg, &mx, n + m, n, &pr, tm), &noise);
    let mut u = columns(deg, tm, 3, &free, &ntt_of(&cx.rg, &y0), &real);
    let v = u.split_off(n * tm * deg);
    let (at, bt) = mx.split_at(n * n * deg);
    check(cx, key_uv(cx, &m0, &y0, 3, &c.1), [transpose(deg, at, n, n), transpose(deg, bt, m, n), u, with_keys(cx, v, &k)], k, c);
}

#[test]
fn a_uniform_key() {
    let cx = &Ctx::new(&V192T);
    let (n, m, mut c) = (cx.s.n, cx.s.m, Coins::new(cx, words_prf(cx)));
    let (k1, want) = (c.key(), [n * n, n * m, 2 * n * m, 2 * m * m].map(|count| c.uniform(count)));
    check(cx, key_prf(cx, &c.1), want, [cx.fc.zero(), k1], c);
}

#[test]
fn the_challenge_is_cut_after_the_matrix() {
    let cx = &Ctx::new(&V192T);
    let (n, m) = (cx.s.n, cx.s.m);
    for (kind, matrix, column, words) in [(0, n * n, n, words_b(cx)), (1, (n + m) * n, n + m, words_uv(cx))] {
        let (cf, c) = (Conf { kind, col: 1, cs: vec![], bits: 2 }, Coins::new(cx, words).1);
        let (a, y) = (ramp(cx, matrix), ramp(cx, column));
        let want = if kind == 0 { key_b(cx, &a, &y, 1, &c) } else { key_uv(cx, &a, &y, 1, &c) };
        let Phase::Marked(got, 256) = step(&cf, cx, Phase::Given([a, y].concat()), 0, vec![], c).0 else { panic!() };
        assert!([got.b, got.u, got.v] == [want.b, want.u, want.v]);
    }
}
