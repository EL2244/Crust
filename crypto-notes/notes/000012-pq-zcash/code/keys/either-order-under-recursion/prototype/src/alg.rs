//! The algebra in which relations are written: words, 64-bit numbers and bits, with the ledger's hash.
//! `Values` runs a relation on values, and `OnCx` lays it out as a circuit.
use ledger::net::Net;
use prover::cx::{Cx, Dv, In, Kv};
use prover::hash::{lf, Dg, END, ROOT};

pub trait Alg {
    type W: Clone;
    type N: Clone;
    type B: Clone;
    /// Fresh variables.
    fn w(&mut self, v: &Dg) -> Self::W;
    fn n(&mut self, v: u64) -> Self::N;
    fn b(&mut self, v: bool) -> Self::B;
    fn cn(&mut self, v: u64) -> Self::N;
    fn cb(&mut self, v: bool) -> Self::B;
    fn h(&mut self, t: u64, xs: &[&Self::W]) -> Self::W;
    /// One step of a path from `c`, under tag `t.1` if bit `t.0` is set and otherwise `t.2`; the sibling is fresh, on the left if
    /// `side`.
    fn node(&mut self, t: (Option<&Self::B>, u64, u64), side: &Self::B, c: &Self::W, sib: &Dg) -> Self::W;
    fn pack(&mut self, x: [&Self::N; 4]) -> Self::W;
    fn sel(&mut self, b: &Self::B, x: &Self::W, y: &Self::W) -> Self::W;
    fn lt(&mut self, x: &Self::N, y: &Self::N) -> Self::B;
    fn add(&mut self, x: &Self::N, y: &Self::N) -> Self::N;
    fn bits(&mut self, b: &[Self::B]) -> Self::N;
    fn and(&mut self, x: &Self::B, y: &Self::B) -> Self::B;
    fn not(&mut self, x: &Self::B) -> Self::B;
    /// Checks, each under a name by which a test can remove it, and in force if the gate `g` is set.
    fn eq_w(&mut self, name: &'static str, g: &Self::B, x: &Self::W, y: &Self::W);
    fn eq_n(&mut self, name: &'static str, g: &Self::B, x: &Self::N, y: &Self::N);
    fn is(&mut self, name: &'static str, g: &Self::B, x: &Self::B);

    fn zero(&mut self) -> Self::W {
        let z = self.cn(0);
        self.pack([&z, &z, &z, &z])
    }
    fn num2(&mut self, x: &Self::N, y: &Self::N) -> Self::W {
        let z = self.cn(0);
        self.pack([x, y, &z, &z])
    }
    fn le(&mut self, x: &Self::N, y: &Self::N) -> Self::B {
        let b = self.lt(y, x);
        self.not(&b)
    }
    fn or(&mut self, x: &Self::B, y: &Self::B) -> Self::B {
        let (a, b) = (self.not(x), self.not(y));
        let c = self.and(&a, &b);
        self.not(&c)
    }
    /// Follows a path of fresh variables, and gives its end and its sides.
    fn climb(&mut self, t: u64, x: &Self::W, path: &[(bool, Dg)]) -> (Self::W, Vec<Self::B>) {
        let (mut x, mut sides) = (x.clone(), vec![]);
        for (side, sib) in path {
            let s = self.b(*side);
            x = self.node((None, t, t), &s, &x, sib);
            sides.push(s);
        }
        (x, sides)
    }
}

/// A relation run on values: lists the checks that fail and the fresh variables, and counts compressions (one per pair of hashed
/// words).
pub struct Values<'a> {
    pub net: &'a Net,
    pub off: &'a [&'a str],
    pub failed: Vec<&'static str>,
    pub fresh: Vec<u64>,
    pub calls: usize,
}
impl<'a> Values<'a> {
    pub fn new(net: &'a Net, off: &'a [&'a str]) -> Self {
        Values { net, off, failed: vec![], fresh: vec![], calls: 0 }
    }
    fn check(&mut self, name: &'static str, ok: bool) {
        if !ok && !self.off.contains(&name) {
            self.failed.push(name);
        }
    }
}
impl Alg for Values<'_> {
    type W = Dg;
    type N = u64;
    type B = bool;
    fn w(&mut self, v: &Dg) -> Dg {
        self.fresh.extend(v);
        *v
    }
    fn n(&mut self, v: u64) -> u64 {
        self.fresh.push(v);
        v
    }
    fn b(&mut self, v: bool) -> bool {
        self.fresh.push(v as u64);
        v
    }
    fn cn(&mut self, v: u64) -> u64 {
        v
    }
    fn cb(&mut self, v: bool) -> bool {
        v
    }
    fn h(&mut self, t: u64, xs: &[&Dg]) -> Dg {
        self.calls += xs.len().div_ceil(2);
        self.net.h(t, &xs.iter().map(|x| **x).collect::<Vec<_>>())
    }
    fn node(&mut self, t: (Option<&bool>, u64, u64), side: &bool, c: &Dg, sib: &Dg) -> Dg {
        let t = if t.0 == Some(&true) { t.1 } else { t.2 };
        self.fresh.extend(sib);
        self.h(t, &if *side { [sib, c] } else { [c, sib] })
    }
    fn pack(&mut self, x: [&u64; 4]) -> Dg {
        x.map(|v| *v)
    }
    fn sel(&mut self, b: &bool, x: &Dg, y: &Dg) -> Dg {
        *if *b { x } else { y }
    }
    fn lt(&mut self, x: &u64, y: &u64) -> bool {
        x < y
    }
    fn add(&mut self, x: &u64, y: &u64) -> u64 {
        x.wrapping_add(*y)
    }
    fn bits(&mut self, b: &[bool]) -> u64 {
        b.iter().enumerate().map(|(i, x)| (*x as u64) << i).sum()
    }
    fn and(&mut self, x: &bool, y: &bool) -> bool {
        *x && *y
    }
    fn not(&mut self, x: &bool) -> bool {
        !*x
    }
    fn eq_w(&mut self, name: &'static str, g: &bool, x: &Dg, y: &Dg) {
        self.check(name, !g || x == y)
    }
    fn eq_n(&mut self, name: &'static str, g: &bool, x: &u64, y: &u64) {
        self.check(name, !g || x == y)
    }
    fn is(&mut self, name: &'static str, g: &bool, x: &bool) {
        self.check(name, !g || *x)
    }
}

/// A relation laid out on the circuit builder.
pub struct OnCx<'a> {
    pub c: &'a mut Cx,
    pub net: &'a Net,
    pub off: &'a [&'a str],
}
impl Alg for OnCx<'_> {
    type W = Dv;
    type N = Kv;
    type B = Kv;
    fn w(&mut self, v: &Dg) -> Dv {
        self.c.digest(v)
    }
    fn n(&mut self, v: u64) -> Kv {
        self.c.word(v)
    }
    fn b(&mut self, v: bool) -> Kv {
        self.c.bit(v)
    }
    fn cn(&mut self, v: u64) -> Kv {
        self.c.ck(v)
    }
    fn cb(&mut self, v: bool) -> Kv {
        self.c.ck(v as u64)
    }
    fn h(&mut self, t: u64, xs: &[&Dv]) -> Dv {
        let (mut k, n, t0) = (self.c.cd(&self.net.cv(t)), xs.len().div_ceil(2), self.c.ck(0));
        for (i, p) in xs.chunks(2).enumerate() {
            let lf = self.c.ck(lf(32 * p.len() as u64, if i + 1 == n { END | ROOT } else { 0 }));
            let inp = std::array::from_fn(|w| match w / 4 {
                0 => In::Wire(&k[w]),
                g => p.get(g - 1).map_or(In::Zero, |x| In::Wire(&x[w % 4])),
            });
            k = self.c.compress(&t0, &lf, &inp, None).1;
        }
        k
    }
    fn node(&mut self, t: (Option<&Kv>, u64, u64), side: &Kv, c: &Dv, sib: &Dg) -> Dv {
        let (x, y) = (self.net.cv(t.1), self.net.cv(t.2));
        let mut key = self.c.cd(&y);
        if let Some(b) = t.0 {
            (0..4).for_each(|i| key[i].acc_bit(b, x[i] ^ y[i]));
        }
        let t0 = self.c.ck(0);
        self.c.node(&t0, lf(64, END | ROOT), &key, c, side, sib)
    }
    fn pack(&mut self, x: [&Kv; 4]) -> Dv {
        x.map(|v| v.clone())
    }
    fn sel(&mut self, b: &Kv, x: &Dv, y: &Dv) -> Dv {
        std::array::from_fn(|i| self.c.selk(b, &y[i], &x[i]))
    }
    fn lt(&mut self, x: &Kv, y: &Kv) -> Kv {
        let (ny, one) = (y.xor(&self.c.ck(!0)), self.c.ck(1));
        self.c.alu(x, &ny, &one).1.xor(&one)
    }
    fn add(&mut self, x: &Kv, y: &Kv) -> Kv {
        let z = self.c.ck(0);
        self.c.alu(x, y, &z).0
    }
    fn bits(&mut self, b: &[Kv]) -> Kv {
        let mut s = self.c.ck(0);
        b.iter().enumerate().for_each(|(i, x)| s.acc_bit(x, 1 << i));
        s
    }
    fn and(&mut self, x: &Kv, y: &Kv) -> Kv {
        self.c.mulk(x, y)
    }
    fn not(&mut self, x: &Kv) -> Kv {
        x.xor(&self.c.ck(1))
    }
    fn eq_w(&mut self, name: &'static str, g: &Kv, x: &Dv, y: &Dv) {
        (0..4).for_each(|i| self.eq_n(name, g, &x[i], &y[i]));
    }
    fn eq_n(&mut self, name: &'static str, g: &Kv, x: &Kv, y: &Kv) {
        if !self.off.contains(&name) {
            let z = self.c.ck(0);
            self.c.enforcek(g, &x.xor(y), &z);
        }
    }
    fn is(&mut self, name: &'static str, g: &Kv, x: &Kv) {
        let one = self.c.ck(1);
        self.eq_n(name, g, x, &one);
    }
}
