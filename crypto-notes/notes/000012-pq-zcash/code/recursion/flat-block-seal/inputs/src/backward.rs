//! The verifier's pass through one class's circuit (steps 4 and 5): weights in GF(2^128) on the check wires are pulled back to the committed bits.
//! The challenges of all layers are known, so one pass in reverse order serves them all.
use crate::{call::*, form::*, trace::*, Rng};
use prover::{block::J_OUT, field::F};
use std::arch::x86_64::*;

type G = u128;
/// Weights on the 192 bits of an element of the wallet proof's field.
type Weights = [G; 192];

#[inline(always)]
fn mul(a: G, b: G) -> G {
    unsafe {
        let (a, b, p): (__m128i, __m128i, _) = (std::mem::transmute(a), std::mem::transmute(b), _mm_set1_epi64x(0x87));
        let (l, h) = (_mm_clmulepi64_si128(a, b, 0), _mm_clmulepi64_si128(a, b, 0x11));
        let m = _mm_ternarylogic_epi64(_mm_clmulepi64_si128(a, b, 1), _mm_clmulepi64_si128(a, b, 0x10), _mm_clmulepi64_si128(h, p, 1), 0x96);
        let t = _mm_clmulepi64_si128(_mm_xor_si128(h, _mm_srli_si128(m, 8)), p, 0);
        std::mem::transmute(_mm_ternarylogic_epi64(l, _mm_slli_si128(m, 8), t, 0x96))
    }
}
fn apply(w: &[G], x: F) -> G {
    let mut s = 0;
    for (k, mut y) in x.0.into_iter().enumerate() {
        while y != 0 { s ^= w[64 * k + y.trailing_zeros() as usize]; y &= y - 1; }
    }
    s
}
fn basis(i: usize) -> F {
    let mut e = F::ZERO;
    e.0[i / 64] = 1 << (i % 64);
    e
}
fn eq(s: &[G], scale: G) -> Vec<G> {
    s.iter().fold(vec![scale], |t, x| { let hi: Vec<G> = t.iter().map(|e| mul(*e, *x)).collect(); t.iter().zip(&hi).map(|(a, b)| a ^ b).chain(hi.iter().copied()).collect() })
}

struct Layer { s: Vec<G>, hi: Vec<G>, mid: Vec<G>, low: Vec<G>, left: Vec<G>, right: Vec<G>, alpha: [G; 2] }
impl Layer {
    fn new(nu: usize, r: &mut Rng) -> Layer {
        let s: Vec<G> = (0..nu.max(12)).map(|i| if i < nu { draw(r) } else { 0 }).collect();
        let alpha = [draw(r), draw(r)];
        Layer { hi: eq(&s[12..], 1), mid: eq(&s[6..12], 1), low: eq(&s[..6], 1), left: eq(&s[..12], alpha[0]), right: eq(&s[..12], alpha[1]), alpha, s }
    }
    /// alpha eq(s, chi) and alpha' eq(s, chi)
    #[inline(always)]
    fn at(&self, chi: usize) -> (G, G) {
        (mul(self.hi[chi >> 12], self.left[chi & 4095]), mul(self.hi[chi >> 12], self.right[chi & 4095]))
    }
    /// eq over the bits of chi above the sixth
    fn word(&self, chi: usize) -> G { mul(self.hi[chi >> 12], self.mid[chi >> 6 & 63]) }
}
fn draw(r: &mut Rng) -> G { (r.next() as G) << 64 | r.next() as G }

struct Pass<'a> { g: &'a GateForm, slot: Vec<u32>, w: Vec<[G; 64]>, lambda: G, used: usize, rng: &'a mut Rng }
impl Pass<'_> {
    /// The weight of the next check wire: a challenge for every 128 wires, times a basis element.
    #[inline(always)]
    fn check(&mut self) -> G {
        self.lambda = if self.used % 128 == 0 { draw(self.rng) } else { self.lambda << 1 ^ (0x87 & 0u128.wrapping_sub(self.lambda >> 127)) };
        self.used += 1;
        self.lambda
    }
    fn word(&mut self, v: u32) -> &mut [G; 64] {
        if self.slot[v as usize] == 0 { self.w.push([0; 64]); self.slot[v as usize] = self.w.len() as u32; }
        &mut self.w[self.slot[v as usize] as usize - 1]
    }
    /// Moves weights on the value of a form to its variables.
    fn push(&mut self, w: &Weights, f: &Form) {
        let mut table: Vec<G> = vec![];
        for &(v, c) in f {
            if let Def::Bit(u, i) = self.g.t.def[v as usize] { self.word(u)[i as usize] ^= apply(w, c); continue; }
            if self.g.t.is_bit(v) { self.word(v)[0] ^= apply(w, c); continue; }
            if let Some(k) = [F::ONE, F::Y, F::Y2].iter().position(|p| *p == c) {
                for (a, b) in self.word(v).iter_mut().zip(&w[64 * k..]) { *a ^= b; }
                continue;
            }
            if table.is_empty() {
                table = vec![0; 48 * 16];
                for n in 0..48 { for x in 1..16usize { table[16 * n + x] = table[16 * n + (x & (x - 1))] ^ w[4 * n + x.trailing_zeros() as usize]; } }
            }
            let o = self.word(v);
            for k in 0..3 {
                let mut y = c.0[k];
                if y == 0 { continue; }
                for a in o.iter_mut() {
                    for n in 0..16 { *a ^= table[256 * k + 16 * n + (y >> (4 * n) & 15) as usize]; }
                    y = y << 1 ^ (0x1b & 0u64.wrapping_sub(y >> 63));
                }
            }
        }
    }
}

/// Weights on b of alpha' sum_i eq(s, chi + i) w(beta_i b), from the tensor form of eq.
fn right(l: &Layer, w: &Weights, chi: usize, left: usize, limbs: usize) -> Weights {
    let mut o = [0; 192];
    if left == 1 {
        let e = l.at(chi).1;
        for i in 0..64 * limbs { o[i] = mul(e, w[i]); }
        return o;
    }
    let mut u = *w;
    for k in 0..left / 64 {
        let e = mul(l.alpha[1], l.word(chi + 64 * k));
        for i in 0..64 * limbs { o[i] ^= mul(e, u[i]); }
        for i in 0..64 { (u[i], u[64 + i], u[128 + i]) = (u[64 + i], u[128 + i], u[i] ^ u[64 + i]); }
    }
    for q in o.chunks_mut(64).take(limbs) {
        for k in 0..6 {
            let mut x = [0; 96];
            x[..64].copy_from_slice(q);
            for m in 0..1 << k { x[64 + m] = q[m] ^ q[m + 1] ^ q[m + 3] ^ q[m + 4]; }
            for i in 0..64 { q[i] = x[i] ^ mul(l.s[k], x[i] ^ x[i + (1 << k)]); }
        }
    }
    o
}

/// Runs the pass. Given a string w, it also follows the claimed value through the layers from the wires' values, and returns whether the last weights give it on w.
pub fn pull(g: &GateForm, rng: &mut Rng, test: Option<&Witness>) -> bool {
    let layers: Vec<Layer> = g.nu().iter().map(|n| Layer::new(*n as usize, rng)).collect();
    let val = test.map(|w| g.derive(w).0);
    let mut p = Pass { g, slot: vec![0; g.t.def.len()], w: Vec::with_capacity(g.t.def.len() / 16), lambda: 0, used: 0, rng };
    let (mut v, mut end) = (0, 0);
    let mut advice = vec![0; g.t.calls.len() * g.call.advice];
    for f in g.claims.iter().flat_map(|c| c.wires()) {
        let w: Weights = std::array::from_fn(|_| draw(p.rng));
        p.push(&w, f);
        if let Some(x) = &val { v ^= apply(&w, g.t.eval(x, f)); }
    }
    for &(u, m) in &g.t.zero_bits {
        for i in (0..64).filter(|i| m >> i & 1 == 1) { let c = p.check(); p.word(u)[i] ^= c; }
    }
    let (mut wire, mut bit) = (vec![0; FIRST + g.call.gates.len()], vec![]);
    for n in g.order.iter().rev() {
        match *n {
            Node::Row(r) => {
                let row = &g.t.rows[r];
                let mut w: Weights = [0; 192];
                if row.out.is_empty() || g.committed[r] { for i in 0..row.width { w[i] = p.check(); } }
                for (k, u) in row.out.iter().enumerate() {
                    if g.committed[r] { for (a, b) in p.word(*u).iter_mut().zip(&w[64 * k..]) { *a ^= b; } } else { w[64 * k..64 * k + 64].copy_from_slice(p.word(*u)); }
                }
                p.push(&w, &row.rest);
                for a in &row.squares { p.push(&std::array::from_fn(|i| apply(&w, basis(i).sq())), a); }
                for ((a, b), at) in row.products.iter().zip(&g.place[r]) {
                    let (a, b) = if at.swap { (b, a) } else { (a, b) };
                    let (l, n) = (&layers[at.layer - 1], g.t.width(a));
                    if at.first {
                        let mut e = [0; 192];
                        if n == 1 { e[0] = l.at(at.chi).0 }
                        for k in 0..n / 64 { let h = mul(l.alpha[0], l.word(at.chi + 64 * k)); for i in 0..64 { e[64 * k + i] = mul(h, l.low[i]); } }
                        p.push(&e, a);
                    }
                    p.push(&right(l, &w, at.chi, n, g.t.width(b).div_ceil(64)), b);
                    if let Some(x) = &val {
                        let (a, b) = (g.t.eval(x, a), g.t.eval(x, b));
                        v ^= apply(&w, a * b);
                        for i in 0..n {
                            let e = l.at(at.chi + i);
                            v ^= mul(e.1, apply(&w, basis(i) * b)) ^ if at.first && a.0[i / 64] >> (i % 64) & 1 == 1 { e.0 } else { 0 };
                        }
                    }
                }
            }
            Node::Call(b) => {
                wire.fill(0);
                for k in 0..4 {
                    let u = var(b, J_OUT + k);
                    for i in 0..64 {
                        let c = if g.committed[g.t.rows.len() + 4 * b + k] { let c = p.check(); p.word(u)[i] ^= c; c } else { p.word(u)[i] };
                        wire[g.call.out[64 * k + i] as usize] ^= c;
                    }
                }
                if let (Some(x), Some(w)) = (&val, test) { g.call.run(x[g.t.one as usize], &g.call_input(x, b), &mut w.adv[b].clone(), false, &mut bit); }
                let (mut ands, mut adv) = (g.call.ands, g.call.advice);
                for (i, gate) in g.call.gates.iter().enumerate().rev() {
                    let w = wire[FIRST + i];
                    match *gate {
                        Gate::Xor(x, y) => { wire[x as usize] ^= w; wire[y as usize] ^= w; }
                        Gate::Advice(x) => { adv -= 1; let c = p.check(); wire[x as usize] ^= c; advice[b * g.call.advice + adv] = w ^ c; }
                        Gate::And(x, y) => {
                            ands -= 1;
                            let (l, (chi, first)) = (g.call.height[FIRST + i] as usize - 1, g.call.chi[ands]);
                            let e = layers[l].at(b * g.call.left[l] + chi as usize);
                            let u = mul(e.1, w);
                            if first { wire[x as usize] ^= e.0; }
                            wire[y as usize] ^= u;
                            if !bit.is_empty() { v ^= w * bit[FIRST + i] as G ^ e.0 * (first as u8 & bit[x as usize]) as G ^ u * bit[y as usize] as G; }
                        }
                    }
                }
                let one = wire[ONE as usize];
                p.word(g.t.one)[0] ^= one;
                for (k, f) in g.t.calls[b].iter().enumerate() { p.push(&std::array::from_fn(|i| if i < 64 { wire[2 + 64 * k + i] } else { 0 }), f); }
            }
        }
    }
    std::hint::black_box(&advice);
    let Some(w) = test else { return true };
    for u in g.words().iter().map(|x| x.0).chain([g.t.one]) { end ^= apply(p.word(u), F::k(w.val[u as usize])); }
    for (a, c) in w.adv.iter().flatten().zip(&advice) { end ^= c * *a as G; }
    p.used == g.check_wires() && v == end
}
