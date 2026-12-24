//! Single functions on short inputs, with the modulus of P192T (31 bits) and of the other suites (48 bits).
use crate::{Case, Env};
use std::hint::black_box;
use sylvanite_core::nizk_proj::{self, Proj, Seg};
use sylvanite_core::nizk_vec::{self, cut};
use sylvanite_core::params::{FP_BYTES, FP_WORDS};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::{P192T, V192};
use sylvanite_core::{ext::K, fp_lanes::pow_all, linalg, nizk_stmt, ntt::roots, pack, rs::*, slot::mul_t, zq::AccVec};

type Cx = &'static Ctx;

fn publics(e: &mut Env, cx: Cx, n: usize) -> &'static [u64] {
    e.kept::<Vec<u64>>("public", |e| e.publics(n, |x| cx.rg.zq.reduce(x)))
}

fn zq_add(e: &mut Env, cx: Cx) {
    let (z, mut a, b) = (&cx.rg.zq, e.values(cx, 64), e.values(cx, 64));
    e.run(|| (z.vadd(&mut a, &b), z.vsub(&mut a, &b), z.vsub(&mut a, &b)));
    e.show(&a)
}

fn zq_mul(e: &mut Env, cx: Cx) {
    let (z, mut a, b) = (&cx.rg.zq, e.values(cx, 64), e.values(cx, 1));
    e.shown(|| (z.vscale(&mut a, b[0]), z.powers(a[0], 16)).1)
}

fn zq_dot(e: &mut Env, cx: Cx) {
    let (a, b) = (e.values(cx, 128), e.values(cx, 128));
    e.shown(|| [cx.rg.zq.dot(&a, &b)])
}

fn zq_centre(e: &mut Env, cx: Cx) {
    let (z, a, w) = (&cx.rg.zq, e.values(cx, 64), e.words::<8>());
    e.shown(|| black_box((z.vfrom_i64(&z.vcentre(&a)), linalg::norm_sq_q(z, &a, 0, 64), w.map(|x| z.reduce(x)))).0)
}

fn zq_inv(e: &mut Env, cx: Cx) {
    let a = e.values(cx, 1);
    e.shown(|| [cx.rg.zq.inv(a[0])])
}

fn acc(e: &mut Env, cx: Cx) {
    let (z, x, a, b) = (&cx.rg.zq, e.values(cx, 1), e.values(cx, 64), e.values(cx, 64));
    e.shown(|| {
        let mut acc = AccVec::new(64);
        acc.axpy(z, x[0], &a);
        acc.mac(z, &a, &b);
        acc.finish(z)
    })
}

fn ntt_fwd(e: &mut Env, cx: Cx) {
    let mut a = e.values(cx, cx.s.deg);
    e.run(|| cx.rg.ntt_vec(&mut a));
    e.show(&a)
}

fn ntt_inv(e: &mut Env, cx: Cx) {
    let mut a = e.values(cx, cx.s.deg);
    e.run(|| cx.rg.intt_vec(&mut a));
    e.show(&a)
}

fn ntt_many(e: &mut Env, cx: Cx) {
    let (z, t, a) = (&cx.rg.zq, &cx.rg.ntt, e.values(cx, 2 * cx.s.deg));
    e.shown(|| nizk_stmt::intt_many(z, t, &nizk_vec::concat(&nizk_stmt::ntt_many(z, t, &a, cx.s.deg, 2, true)), cx.s.deg, 2, true))
}

fn ring(e: &mut Env, cx: Cx) {
    let (r, m, v) = (&cx.rg, e.values(cx, 2 * cx.s.deg), e.values(cx, 2 * cx.s.deg));
    e.shown(|| r.scale(&r.matvec(&m, 1, 2, &v), &r.matvec_t(&m, 2, 1, &v)))
}

fn rs(e: &mut Env, cx: Cx) {
    let z = &cx.rg.zq;
    let t = e.kept("table", |_| coset_tw::<4>(z, &roots(z, 13, 3), 7, 8));
    let (row, mut out) = (e.values(cx, 71), vec![[0u64; 4]; 128]);
    e.run(|| rs_encode(z, t, &row, &mut out));
    e.show(&out)
}

fn element(e: &mut Env, cx: Cx) -> K {
    let mut a = [0; 8];
    a[..cx.s.e].copy_from_slice(&e.values(cx, cx.s.e));
    a
}

fn ext_mul(e: &mut Env, cx: Cx) {
    let (z, k, a, b) = (&cx.rg.zq, &cx.pa.ext, element(e, cx), element(e, cx));
    e.shown(|| k.mulmat(z, &k.kmul(z, &a, &b)))
}

fn ext_inv(e: &mut Env, cx: Cx) {
    let a = element(e, cx);
    e.shown(|| cx.pa.ext.kinv(&cx.rg.zq, &a))
}

fn packing(e: &mut Env, cx: Cx) {
    let (z, a) = (&cx.rg.zq, e.values(cx, 128));
    e.shown(|| {
        let (c, mut w, mut bytes) = (pack::compress_vec(z, &a, cx.s.dv as u32), Vec::new(), Vec::new());
        pack::pack(cx.s.dv as u32, &c, &mut w);
        pack::words_to_bytes(&w, &mut bytes);
        black_box((pack::decompress_vec(z, &c, cx.s.dv as u32), bytes)).1
    })
}

fn project(e: &mut Env, cx: Cx) {
    let (z, r, x) = (&cx.rg.zq, publics(e, cx, 64), e.values(cx, 256));
    let p = Proj { rows: 8, cols: 256, zb: 60, zsq: u128::MAX, segs: vec![Seg { off: 0, len: 256, weight: cx.s.weight }] };
    e.shown(|| {
        let u = nizk_proj::z_shift(z, 20, &nizk_proj::project(z, &p, r, &nizk_proj::gather(z, &p.segs, &x)));
        assert!(nizk_proj::z_ok(p.zb - 8, p.zsq, &u));
        u
    })
}

fn rows(e: &mut Env, cx: Cx) {
    let (z, x, rows) = (&cx.rg.zq, publics(e, cx, 64), cut(&e.values(cx, 8 * 64), 0, 8, 64));
    e.shown(|| nizk_vec::vsub(z, &nizk_vec::lincomb(z, &x[..8], &rows, 64)[..8], &nizk_vec::dots(z, &rows, 8, x)))
}

fn planes(e: &mut Env, cx: Cx) {
    let (z, n) = (&cx.rg.zq, cx.s.e);
    let (x, a, b) = (publics(e, cx, 16 * n), cut(&e.values(cx, 16 * n), 0, n, 16), cut(&e.values(cx, 16 * n), 0, n, 16));
    let (mr, by) = (cut(x, 0, n, n), cut(x, 0, n, 16));
    e.shown(|| {
        let (diff, mut acc) = (nizk_vec::kv_sub(z, &a, &b), nizk_vec::kacc_new(n, 16));
        nizk_vec::kacc_mac(z, &mut acc, &by, &nizk_vec::kv_fold(z, &mr, &a, &diff, 16));
        nizk_vec::kv_sum(z, &nizk_vec::kacc_finish(z, n, cx.s.beta, &acc))
    })
}

fn slot_value(e: &mut Env, cx: Cx) {
    let a = e.signed(cx.s.deg, 48);
    e.shown(|| cx.sl.pi(&cx.fc, &a, 0, cx.s.s).v)
}

fn slot_lift(e: &mut Env, cx: Cx) {
    let (c, k) = (e.secrets(cx.s.d, |x| (x as u128) << 64 | x as u128), e.signed(cx.s.d, 17));
    e.shown(|| black_box((mul_t(&cx.sl.t, &k), cx.sl.lift_with(&c, &k))).1)
}

fn slot_round(e: &mut Env, cx: Cx) {
    let mu = e.field(cx, 1);
    e.shown(|| cx.sl.round_lift(&cx.fc, &mu[0]))
}

fn fp_mul(e: &mut Env, cx: Cx) {
    let (a, b) = (e.field(cx, 1), e.field(cx, 1));
    e.shown(|| cx.fc.mul(&a[0], &b[0]).v)
}

fn fp_sqr(e: &mut Env, cx: Cx) {
    let a = e.field(cx, 1);
    e.shown(|| cx.fc.sqr(&a[0]).v)
}

fn fp_add(e: &mut Env, cx: Cx) {
    let (c, a, b, bit) = (&cx.fc, e.field(cx, 1)[0], e.field(cx, 1)[0], e.bytes::<1>());
    e.shown(|| {
        let x = c.select(bit[0] as u64 & 1, &c.add(&a, &b), &c.neg(&a));
        c.select(c.eq(&a, &b) | c.is_zero(&x), &a, &x).v
    })
}

fn fp_wide(e: &mut Env, cx: Cx) {
    let w = e.words::<FP_WORDS>();
    e.shown(|| cx.fc.to_bytes(&cx.fc.from_wide(&w)))
}

fn fp_decode(e: &mut Env, cx: Cx) {
    let mut b = e.bytes::<{ FP_BYTES / 8 * 8 + 8 }>();
    b[FP_BYTES - 1] &= 31;
    e.shown(|| black_box((pack::bytes_to_words(&b), cx.fc.from_bytes(&b[..FP_BYTES]).unwrap().v)).1)
}

fn fp_fold(e: &mut Env, cx: Cx) {
    let z = e.field(cx, 3);
    e.shown(|| cx.fc.fold(&z).v)
}

fn fp_pow(e: &mut Env, cx: Cx) {
    let a = e.field(cx, 1);
    e.shown(|| cx.fc.pow_pub(&a[0], &[77]).v)
}

fn fp_lanes(e: &mut Env, cx: Cx) {
    let a = e.field(cx, 8);
    e.shown(|| pow_all(&cx.fc, &a, &[77])[0].v)
}

fn fp_inv(e: &mut Env, cx: Cx) {
    let a = e.field(cx, 1);
    e.shown(|| cx.fc.inv(&a[0]).v)
}

fn fp_all(e: &mut Env, cx: Cx) {
    let a = e.field(cx, 15);
    e.shown(|| pow_all(&cx.fc, &a, &[77, 5])[14].v)
}

pub fn cases() -> Vec<Case> {
    macro_rules! with {
        ($suite:ident, $end:literal, $($f:ident)*) => { [$(Case {
            name: concat!(stringify!($f), $end), run: |e| { let cx = e.kept("ctx", |_| Ctx::new(&$suite)); $f(e, cx) }, timed: true
        }),*] };
    }
    macro_rules! both { ($($f:ident)*) => { with!(P192T, "_31", $($f)*).into_iter().chain(with!(V192, "_48", $($f)*)) } }
    both!(zq_add zq_mul zq_dot zq_centre zq_inv acc ntt_fwd ntt_inv ntt_many ring rs ext_mul ext_inv packing project rows planes slot_value slot_lift slot_round)
        .chain(with!(V192, "", fp_mul fp_sqr fp_add fp_wide fp_decode fp_fold fp_pow fp_lanes fp_inv fp_all))
        .collect()
}
