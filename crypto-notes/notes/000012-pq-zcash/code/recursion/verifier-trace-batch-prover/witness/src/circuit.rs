//! The base system's builder without linear combinations. It allocates words and constraints in the same order.
use crate::claims::{Claim, Leaf};
use base::block::*; use base::field::*; use base::hash::*;
pub use base::circuit::{Circuit, Count, Csr, Level, Mode, Shape, NS, S_DA, S_DB, S_DC, S_Q, S_SEL};
use std::arch::x86_64::*;
use wide::{circuit::Table, f8::F8, shape::WORDS};
#[derive(Clone, Copy, Default)] pub struct Fv { pub v: F }
#[derive(Clone, Copy, Default)] pub struct Kv(Fv);
pub type Dv = [Kv; 4];
impl Fv {
    #[inline] pub fn add(&self, o: &Fv) -> Fv { Fv { v: self.v + o.v } }
    #[inline] pub fn acc(&mut self, o: &Fv) { self.v += o.v; }
    #[inline] pub fn scale(&self, c: F) -> Fv { Fv { v: self.v * c } }
    #[inline] pub fn scalek(&self, c: u64) -> Fv { Fv { v: self.v.mulk(c) } }
    #[inline] pub fn pack(w: &[Kv]) -> Fv { Fv { v: F([w[0].v(), w[1].v(), w[2].v()]) } }
}
impl Kv {
    #[inline] fn new(v: u64) -> Kv { Kv(Fv { v: F::k(v) }) }
    #[inline] pub fn v(&self) -> u64 { self.0.v.0[0] }
    #[inline] pub fn f(&self) -> &Fv { &self.0 }
    #[inline] pub fn xor(&self, o: &Kv) -> Kv { Kv::new(self.v() ^ o.v()) }
    #[inline] pub fn scale(&self, c: u64) -> Kv { Kv::new(kmul(self.v(), c)) }
    #[inline] pub fn acc_bit(&mut self, b: &Kv, c: u64) { self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1); }
}
pub enum In<'a> { New(u64), Wire(&'a Kv), Zero }
/// Where one copy of the wiring puts its next block, free word, product and dot group. Slot s is block s * step + off, and likewise for groups.
#[derive(Default)] struct St { step: usize, off: usize, hi: usize, next: usize, aux: (usize, usize), free: Vec<usize>, mul: usize, dot: usize }
const AUX: [usize; 18] = [14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39];
use wide::circuit::{W_CTR, W_CUR, W_CV, W_LF, W_MSG, W_OUT};
pub struct Cx<'a> { pub mode: Mode, t: Option<&'a mut Table>, s: St, par: Vec<St>, pub ok: bool, pub n: Count, pub leaf: Option<&'a Leaf>, pub claims: Vec<Claim> }
impl<'a> Cx<'a> {
    pub fn native() -> Cx<'a> { Cx { mode: Mode::Native, t: None, s: St::default(), par: vec![], ok: true, n: Count::default(), leaf: None, claims: vec![] } }
    /// Writes the witness of c into t. Every run writes the same places, so a table can be used again.
    pub fn new(c: &wide::circuit::Circuit, t: &'a mut Table, leaf: &'a Leaf) -> Cx<'a> { let (k, top, nb) = (1 << c.kb, c.rep.groups << c.kb, c.shape.blocks());
        assert!(t.w.len() == nb * WORDS && t.a.len() == c.groups() && t.b.len() == c.groups()); t.w[W_MSG] = 1;
        let s = St { step: 1, hi: if c.tb > 0 { c.tb } else { nb }, next: 1, mul: 8 * top, dot: top + c.top.dots.start, ..St::default() };
        let par = if c.tb > 0 { (0..k).map(|i| St { step: k, off: i, hi: nb / k, next: c.tb / k, aux: (c.tb / k, 0), dot: c.rep.dots.start, ..St::default() }).collect() } else { vec![] };
        Cx { mode: Mode::Witness, t: Some(t), s, par, leaf: Some(leaf), ..Cx::native() } }
    pub fn copy<T>(&mut self, i: usize, f: impl FnOnce(&mut Cx<'a>) -> T) -> T { if self.par.is_empty() { return f(self); }
        std::mem::swap(&mut self.s, &mut self.par[i]); let r = f(self); std::mem::swap(&mut self.s, &mut self.par[i]); r }
    pub fn block_value(&mut self, alpha: [F; 2], z: F, xw: &[Fv], rl: &[Fv]) -> Option<F> { let (c, v) = self.leaf?.block(alpha, z, xw, rl); self.claims.push(c); Some(v) }
    pub fn glue_value(&mut self, _: &Circuit, coef: &[Fv], xg: &[Fv], rw: &[Fv]) -> Option<F> { let (c, v) = self.leaf?.glue(coef, xg, rw); self.claims.push(c); Some(v) }
    #[inline] pub fn cf(&self, c: F) -> Fv { Fv { v: c } }
    #[inline] pub fn ck(&self, c: u64) -> Kv { Kv::new(c) }
    pub fn cd(&self, d: &Dg) -> Dv { d.map(Kv::new) }
    #[inline] pub fn not(&self, a: &Fv) -> Fv { Fv { v: a.v + F::ONE } }
    pub fn public(&mut self, i: usize, v: &Kv) { let t = self.t.as_mut().unwrap(); t.w[W_MSG + i] = v.v(); t.x[i] = v.v(); t.x[0] = 1; }
    #[inline] pub fn word(&mut self, v: u64) -> Kv { let Some(t) = &mut self.t else { return Kv::new(v) }; let s = &mut self.s;
        let p = s.free.pop().unwrap_or_else(|| { if s.aux.1 == AUX.len() { s.aux = (s.aux.0 + 1, 0); assert!(s.aux.0 < s.hi, "out of free words"); } s.aux.1 += 1; (s.aux.0 * s.step + s.off) * WORDS + AUX[s.aux.1 - 1] });
        t.w[p] = v; Kv::new(v) }
    #[inline] pub fn elem(&mut self, v: F) -> Fv { for i in 0..3 { self.word(v.0[i]); } Fv { v } }
    pub fn digest(&mut self, d: &Dg) -> Dv { d.map(|x| self.word(x)) }
    #[inline] fn ahead(t: &Table, g: usize) { unsafe { for p in [t.a.as_ptr(), t.b.as_ptr()] { for l in 0..3 { _mm_prefetch(p.wrapping_add(g).cast::<i8>().wrapping_add(64 * l), _MM_HINT_ET0); } } } }
    #[inline] fn rec(&mut self, a: &Fv, b: &Fv) { let Some(t) = &mut self.t else { return }; let s = &mut self.s; let (g, i) = ((s.mul >> 3) * s.step + s.off, s.mul & 7); s.mul += 1;
        t.a[g].set(i, a.v); t.b[g].set(i, b.v); if i == 0 { Self::ahead(t, g + 2 * s.step); } }
    #[inline] pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) { self.ok &= a.v * b.v == c.v; self.rec(a, b); }
    pub fn dot<'b>(&mut self, p: impl IntoIterator<Item = (&'b Fv, &'b Fv)>, c: &Fv) -> Fv { let (mut it, mut c) = (p.into_iter(), *c);
        loop { let Some(x) = it.next() else { return c }; let Some(y) = it.next() else { return self.mul_add(x.0, x.1, &c) };
            let (mut a, mut b) = (F8::zero(), F8::zero()); for (i, e) in [x, y].into_iter().chain(it.by_ref().take(6)).enumerate() { a.set(i, e.0.v); b.set(i, e.1.v); }
            let mut u = wide::f8::Sum::zero(); u.acc(&a.wide(&b)); c = self.elem(u.get() + c.v);
            if let Some(t) = &mut self.t { let s = &mut self.s; let g = s.dot * s.step + s.off; s.dot += 1; t.a[g] = a; t.b[g] = b; Self::ahead(t, g + 2 * s.step); } } }
    #[inline] pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv { let c = self.elem(a.v * b.v); self.rec(a, b); c }
    #[inline] pub fn mul_add(&mut self, a: &Fv, b: &Fv, c: &Fv) -> Fv { let o = self.elem(a.v * b.v + c.v); self.rec(a, b); o }
    #[inline] pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv { let c = self.word(kmul(a.v(), b.v())); self.rec(&a.0, &b.0); c }
    pub fn div(&mut self, a: &Fv, b: &Fv) -> Fv { self.quotient(a, b, a.v * b.v.inv()) }
    /// a / b, given its value
    pub fn quotient(&mut self, a: &Fv, b: &Fv, q: F) -> Fv { let q = self.elem(q); self.enforce(&q, b, a); q }
    #[inline] pub fn eqk(&mut self, a: &Kv, b: &Kv) { self.ok &= a.v() == b.v(); }
    pub fn bits(&mut self, w: &Kv, lo: u32, hi: u32) -> Vec<Kv> { let mut s = 0; let b = (lo..hi).map(|i| { let b = self.word(w.v() >> i & 1); self.rec(&b.0, &b.0); s |= b.v() << i; b }).collect(); self.ok &= s == w.v(); b }
    fn compress(&mut self, t: &Kv, inp: &[In; 12], sel: Option<(&Dv, u64)>) -> ([Kv; 12], Dv) { self.n.hash += 1;
        let iv: [u64; 12] = std::array::from_fn(|i| match inp[i] { In::New(v) => v, In::Wire(k) => k.v(), In::Zero => 0 }); let (k, m): (&Dg, &[u64; 8]) = (iv[..4].try_into().unwrap(), iv[4..].try_into().unwrap()); let o = h(t.v(), k, m);
        if let Some((cur, e)) = sel { for i in 0..12 { self.ok &= e >> (i / 2) & 1 == 0 || iv[i] == cur[i % 4].v(); } }
        if let Some(tb) = &mut self.t { let s = &mut self.s; assert!(s.next < s.hi, "out of blocks"); let p = (s.next * s.step + s.off) * WORDS; s.next += 1; let w = &mut tb.w[p..p + WORDS];
            unsafe { for l in 0..5 { _mm_prefetch(w.as_ptr().wrapping_add(2 * s.step * WORDS + 8 * l).cast(), _MM_HINT_ET0); } }
            w[W_CV..W_CV + 4].copy_from_slice(k); w[W_MSG..W_MSG + 8].copy_from_slice(m); w[W_OUT..W_OUT + 4].copy_from_slice(&o); w[W_CTR] = t.v(); w[W_LF] = LF ^ 1 << CTL;
            if let Some((cur, e)) = sel { w[W_LF] ^= e << (CTL + 1); for i in 0..4 { w[W_CUR + i] = cur[i].v(); } } else { s.free.extend(p + W_CUR..p + W_CUR + 4); } }
        (iv.map(Kv::new), o.map(Kv::new)) }
    pub fn h(&mut self, t: &Kv, inp: &[In; 12]) -> ([Kv; 12], Dv) { self.compress(t, inp, None) }
    pub fn hw(&mut self, t: u64, w: &[Kv]) -> Dv { self.h(&Kv::new(t), &std::array::from_fn(|i| w.get(i).map_or(In::Zero, In::Wire))).1 }
    pub fn node(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> Dv { self.node_iv(t, cur, e1, e2, s).1 }
    pub fn node_iv(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> ([Kv; 12], Dv) { let p = (e1.v() + 2 * e2.v()) as usize;
        let inp = std::array::from_fn(|i| In::New(if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] })); self.compress(t, &inp, Some((cur, 3 << (2 * p)))) }
    pub fn node2(&mut self, t: &Kv, cur: &Dv, b: &Kv, s: &Dg) -> Dv {
        let inp = std::array::from_fn(|i| if i < 4 { In::Zero } else { In::New(if i as u64 / 4 == 1 + b.v() { cur[i % 4].v() } else { s[i % 4] }) }); self.compress(t, &inp, Some((cur, 12 << (2 * b.v())))).1 }
}
