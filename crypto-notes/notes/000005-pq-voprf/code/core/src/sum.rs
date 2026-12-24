//! A check value over the data that a loaded key reads when it answers. code/sylvanite takes it when the key
//! is loaded and compares it before and after each answer.

use crate::api::{self, gather_words};
use crate::fp::{Fp, FpCtx};
use crate::nizk_a::ParamsA;
use crate::nizk_decs::Decs;
use crate::nizk_proj::{Proj, Seg};
use crate::nizk_stmt::Shape;
use crate::params::{ClientNizk, Group, Ladder, PkNizk, Suite};
use crate::params_ctx::Ctx;
use crate::ring::Ring;
use crate::server::EvalKey;
use crate::slot::Slots;
use crate::zq::{Tw, Zq};
use alloc::vec::Vec;
use sylvanite_ct::public_bool;

/// Four sums of words, then the four sums of their running values, which weigh a word by its position.
pub type Sum = [u64; 8];

#[inline(always)]
fn four(s: &mut Sum, w: u64, x: u64, y: u64, z: u64) {
    s[0] = s[0].wrapping_add(w);
    s[1] = s[1].wrapping_add(x);
    s[2] = s[2].wrapping_add(y);
    s[3] = s[3].wrapping_add(z);
    s[4] = s[4].wrapping_add(s[0]);
    s[5] = s[5].wrapping_add(s[1]);
    s[6] = s[6].wrapping_add(s[2]);
    s[7] = s[7].wrapping_add(s[3]);
}

#[inline(always)]
fn one(s: &mut Sum, x: u64) {
    s[0] = s[0].wrapping_add(x);
    s[4] = s[4].wrapping_add(s[0]);
}

fn sizes(s: &mut Sum, w: usize, x: usize, y: usize, z: usize) {
    four(s, w as u64, x as u64, y as u64, z as u64);
}

fn wide(s: &mut Sum, x: u128, y: u128) {
    four(s, x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64);
}

/// The length, then the entries. So do the other functions on slices.
fn words(s: &mut Sum, x: &[u64]) {
    one(s, x.len() as u64);
    let mut t = *s;
    let mut i = 0;
    while x.len() - i >= 4 {
        let y = &x[i..i + 4];
        four(&mut t, y[0], y[1], y[2], y[3]);
        i += 4;
    }
    while i < x.len() {
        one(&mut t, x[i]);
        i += 1;
    }
    *s = t;
}

fn words32(s: &mut Sum, x: &[u32]) {
    one(s, x.len() as u64);
    let mut t = *s;
    let mut i = 0;
    while x.len() - i >= 4 {
        let y = &x[i..i + 4];
        four(&mut t, y[0] as u64, y[1] as u64, y[2] as u64, y[3] as u64);
        i += 4;
    }
    while i < x.len() {
        one(&mut t, x[i] as u64);
        i += 1;
    }
    *s = t;
}

fn bytes(s: &mut Sum, x: &[u8]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        one(s, x[i] as u64);
        i += 1;
    }
}

fn signed(s: &mut Sum, x: &[i64]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        one(s, x[i] as u64);
        i += 1;
    }
}

fn signed32(s: &mut Sum, x: &[i32]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        one(s, x[i] as u32 as u64);
        i += 1;
    }
}

fn pairs(s: &mut Sum, x: &[(i64, i64)]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        let (a, b) = x[i];
        four(s, a as u64, b as u64, 0, 0);
        i += 1;
    }
}

fn tws(s: &mut Sum, x: &[Tw]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        four(s, x[i].a, x[i].b, 0, 0);
        i += 1;
    }
}

fn segs(s: &mut Sum, x: &[Seg]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        four(s, x[i].off as u64, x[i].len as u64, x[i].weight, 0);
        i += 1;
    }
}

fn elements<const L: usize>(s: &mut Sum, x: &[Fp<L>]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        words32(s, &x[i].v);
        i += 1;
    }
}

fn rows(s: &mut Sum, x: &[Vec<u64>]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        words(s, &x[i]);
        i += 1;
    }
}

fn matrix(s: &mut Sum, x: &[Vec<Vec<u64>>]) {
    one(s, x.len() as u64);
    let mut i = 0;
    while i < x.len() {
        rows(s, &x[i]);
        i += 1;
    }
}

fn ladder(s: &mut Sum, x: &Ladder) {
    one(s, x.len as u64);
    pairs(s, &x.steps);
}

fn client_nizk(s: &mut Sum, x: &ClientNizk) {
    sizes(s, x.log_d, x.k, x.rows, x.mu);
    four(s, x.ell as u64, x.eta as u64, x.grind as u64, 0);
}

fn group(s: &mut Sum, x: &Group) {
    sizes(s, x.first, x.count, x.fb, x.nb);
    four(s, x.f2, x.spectral as u64, 0, 0);
    words32(s, &x.bd);
}

fn pk_nizk(s: &mut Sum, x: &PkNizk) {
    sizes(s, x.log_d, x.k, x.rows, x.ell);
    sizes(s, x.eta, x.rho, x.jg, x.zbg);
    one(s, x.grind as u64);
    wide(s, x.tg2, 0);
    ladder(s, &x.lad_g);
    group(s, &x.groups[0]);
    group(s, &x.groups[1]);
    group(s, &x.groups[2]);
}

fn suite(s: &mut Sum, x: &Suite) {
    four(s, x.id as u64, x.mode as u64, x.kappa_beta as u64, x.fh_sq);
    sizes(s, x.deg, x.n, x.d, x.s);
    sizes(s, x.m, x.tau, x.cts, x.slots);
    sizes(s, x.n_main, x.reps, x.fold, x.qb);
    four(s, x.q, x.prim, x.beta, x.weight);
    sizes(s, x.e, x.du, x.dv, 0);
    sizes(s, x.j1, x.j2, x.zb1, x.zb2);
    wide(s, x.t1_sq, x.t2_sq);
    wide(s, x.b_sq, x.w_sq);
    wide(s, x.lc_sq, 0);
    words(s, &x.pd);
    signed32(s, &x.t);
    ladder(s, &x.lad_r);
    ladder(s, &x.lad_w);
    ladder(s, &x.lad_y1);
    ladder(s, &x.lad_y2);
    ladder(s, &x.lad_beta);
    client_nizk(s, &x.client);
    pk_nizk(s, &x.pk);
}

fn zq(s: &mut Sum, x: &Zq) {
    four(s, x.q, x.bits as u64, x.small as u64, 0);
    four(s, x.c, x.qi, x.mu, 0);
    four(s, x.t24.a, x.t24.b, x.t32.a, x.t32.b);
    four(s, x.t58.a, x.t58.b, x.t64.a, x.t64.b);
}

fn ring(s: &mut Sum, x: &Ring) {
    zq(s, &x.zq);
    four(s, x.n as u64, x.ntt.logn as u64, x.ntt.ninv.a, x.ntt.ninv.b);
    tws(s, &x.ntt.f);
    tws(s, &x.ntt.i);
}

fn field<const L: usize>(s: &mut Sum, x: &FpCtx<L>) {
    four(s, x.ninv, x.nwords as u64, x.nbytes as u64, 0);
    words32(s, &x.p);
    words32(s, &x.one.v);
    words32(s, &x.c64.v);
    words32(s, &x.r.v);
    words(s, &x.pm2);
}

fn slots<const L: usize>(s: &mut Sum, x: &Slots<L>) {
    wide(s, x.ninv, 0);
    signed(s, &x.t);
    elements(s, &x.lo);
    elements(s, &x.hi);
    words32(s, &x.off.v);
    elements(s, &x.tq);
}

fn decs(s: &mut Sum, x: &Decs) {
    four(s, x.suite as u64, x.sys as u64, x.psi, x.logn as u64);
    sizes(s, x.lc, x.d1, x.nopen, x.nr);
    four(s, x.eta as u64, x.ell as u64, x.grind as u64, 0);
}

fn proj(s: &mut Sum, x: &Proj) {
    four(s, x.rows as u64, x.cols as u64, x.zb as u64, 0);
    wide(s, x.zsq, 0);
    segs(s, &x.segs);
}

fn shape(s: &mut Sum, x: &Shape) {
    sizes(s, x.deg, x.copies, x.n, x.m);
    sizes(s, x.nb, x.nx, 0, 0);
}

fn params_a(s: &mut Sum, x: &ParamsA) {
    decs(s, &x.decs);
    four(s, x.k as u64, x.m as u64, x.mu as u64, x.e as u64);
    four(s, x.beta, x.ext.e as u64, x.ext.tb.a, x.ext.tb.b);
    sizes(s, x.nw, x.ne, 0, 0);
    proj(s, &x.p1);
    proj(s, &x.p2);
    shape(s, &x.shape);
}

fn context(s: &mut Sum, x: &Ctx) {
    suite(s, &x.s);
    ring(s, &x.rg);
    field(s, &x.fc);
    slots(s, &x.sl);
    words(s, &x.th);
    words(s, &x.tinv);
    params_a(s, &x.pa);
    words(s, &x.g);
}

fn eval_key(s: &mut Sum, x: &EvalKey) {
    words(s, &x.kid);
    elements(s, &x.k);
}

/// All but A and the body of the public key, which no call reads after loading.
#[inline(never)]
pub fn server(x: &api::Server) -> Sum {
    let mut s = [0u64; 8];
    context(&mut s, &x.cx);
    words(&mut s, &x.key.key.kid);
    matrix(&mut s, &x.key.key.mx);
    words(&mut s, &x.key.st);
    eval_key(&mut s, &x.key.ek);
    words(&mut s, &x.second);
    bytes(&mut s, &x.sk);
    one(&mut s, x.check as u64);
    s
}

#[inline(never)]
pub fn evaluator(x: &api::Evaluator) -> Sum {
    let mut s = [0u64; 8];
    context(&mut s, &x.cx);
    eval_key(&mut s, &x.ek);
    s
}

/// Whether two check values are equal. The caller returns the verdict.
#[inline(never)]
pub fn same(a: &Sum, b: &Sum) -> bool {
    public_bool(gather_words(a, b) == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of<T: ?Sized>(f: fn(&mut Sum, &T), x: &T) -> Sum {
        let mut s = [0; 8];
        f(&mut s, x);
        s
    }

    #[test]
    fn lengths_count_in_full() {
        let n = 300;
        assert_eq!(of(words32, &alloc::vec![0; n])[0], 300);
        assert_eq!(of(bytes, &alloc::vec![0; n])[0], 300);
        assert_eq!(of(pairs, &alloc::vec![(0, 0); n])[0], 300);
        assert_eq!(of(segs, &alloc::vec![Seg { off: 0, len: 0, weight: 0 }; n])[0], 300);
        assert_eq!(of(rows, &alloc::vec![Vec::new(); n])[0], 300);
        assert_eq!(of(matrix, &alloc::vec![Vec::new(); n])[0], 300);
    }

    #[test]
    fn every_entry_counts() {
        for n in 0..12 {
            let x: Vec<u32> = (1..=n).map(|i| 1 << (2 * i)).collect();
            let s = of(words32, &x);
            assert_eq!(s[..4].iter().sum::<u64>(), n + x.iter().map(|&v| v as u64).sum::<u64>());
        }
        let mut s = [0; 8];
        wide(&mut s, 1 | 2 << 64 | 1 << 127, 3 | 5 << 64 | 1 << 127);
        assert_eq!(s[..4], [1, 2 | 1 << 63, 3, 5 | 1 << 63]);
    }

    /// Changing a low or a high bit of any single named number changes the check value.
    macro_rules! counted {
        ($cx:ident: $($($field:tt).+),*) => {
            let before = of(context, &$cx);
            $(for bit in [0, 8 * size_of_val(&$cx.$($field).+) - 2] {
                $cx.$($field).+ ^= 1 << bit;
                assert_ne!(of(context, &$cx), before, stringify!($($field).+));
                $cx.$($field).+ ^= 1 << bit;
            })*
        };
    }

    #[test]
    fn every_number_of_the_tables_counts() {
        let mut cx = Ctx::new(&crate::suites::V192T);
        counted!(cx: s.id, s.mode, s.deg, s.n, s.d, s.s, s.m, s.tau, s.cts, s.slots, s.n_main, s.reps, s.fold, s.q, s.qb, s.prim, s.e, s.beta,
            s.du, s.dv, s.weight, s.j1, s.j2, s.t1_sq, s.t2_sq, s.zb1, s.zb2, s.b_sq, s.w_sq, s.lc_sq, s.fh_sq, s.kappa_beta,
            s.lad_r.len, s.lad_w.len, s.lad_y1.len, s.lad_y2.len, s.lad_beta.len, s.pk.lad_g.len,
            s.client.log_d, s.client.k, s.client.rows, s.client.mu, s.client.ell, s.client.eta, s.client.grind,
            s.pk.log_d, s.pk.k, s.pk.rows, s.pk.ell, s.pk.eta, s.pk.rho, s.pk.grind, s.pk.jg, s.pk.tg2, s.pk.zbg,
            rg.n, rg.ntt.logn, rg.ntt.ninv.a, rg.ntt.ninv.b, rg.zq.q, rg.zq.bits, rg.zq.c, rg.zq.qi, rg.zq.mu,
            fc.ninv, fc.nwords, fc.nbytes, sl.ninv,
            pa.k, pa.m, pa.mu, pa.e, pa.beta, pa.ext.e, pa.ext.tb.a, pa.ext.tb.b, pa.nw, pa.ne,
            pa.decs.suite, pa.decs.sys, pa.decs.psi, pa.decs.logn, pa.decs.lc, pa.decs.d1, pa.decs.nopen, pa.decs.nr, pa.decs.eta, pa.decs.ell, pa.decs.grind,
            pa.p1.rows, pa.p1.cols, pa.p1.zb, pa.p1.zsq, pa.p2.rows, pa.p2.cols, pa.p2.zb, pa.p2.zsq,
            pa.shape.deg, pa.shape.copies, pa.shape.n, pa.shape.m, pa.shape.nb, pa.shape.nx);
        let before = of(context, &cx);
        cx.s.lad_r.steps[1].0 ^= 256;
        assert_ne!(of(context, &cx), before);
    }
}
