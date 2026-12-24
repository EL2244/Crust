//! The six layers on the verifier's side, in the inner format. They refuse nothing: the linear check tests
//! the claim that they leave.
use super::*;
use crate::outer::keccak::RHO;
use crate::outer::keccak::pi;
use crate::outer::transcript::Verifier;

/// `Cubic`.
pub(super) fn cubic_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V) -> C::V {
    let m = tr.read_es(c, 3);
    let x = tr.chal(c);
    let s = c.add(&m[1], &m[2]);
    let t = mul_add(c, &x, &m[2], &s);
    let s = c.add(claim, &t);
    let u = mul_add(c, &x, &t, &s);
    *claim = mul_add(c, &x, &u, &m[0]);
    x
}
/// `Eq_n`.
pub(super) fn eq_round<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    claim: &mut C::V,
    e: &C::V,
    n: usize,
) -> C::V {
    let h = tr.read_es(c, n);
    let x = tr.chal(c);
    let mut t = h[n - 1].clone();
    for k in (0..n - 1).rev() {
        t = mul_add(c, &x, &t, &h[k])
    }
    let s = c.sum(&h);
    *claim = dot_add(c, &[(e.clone(), s), (x.clone(), t)], claim);
    x
}

pub(super) fn rot(l: usize) -> usize {
    (RHO[l] as usize) % 64
}
/// `R(d)` at the `d` that a layer needs: coefficients of the product over `k` of
/// `(1 + a_k + b_k) + a_k (1 + b_k) X^(2^k) + b_k (1 + a_k) X^(-2^k)` modulo `X^64 - 1`. The factors with
/// `k < 3` and the others are multiplied apart.
pub fn correlation<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> Vec<Option<One<C::V>>> {
    let plain = |v: C::V| One(false, v);
    let f: Vec<Vec<One<C::V>>> = (0..5)
        .map(|k| {
            let (up, dn) = (mul_add(c, &a[k], &b[k], &a[k]), mul_add(c, &a[k], &b[k], &b[k]));
            let z = One(true, c.add(&up, &dn));
            vec![plain(dn), z, plain(up)]
        })
        .collect();
    // p has exponents from -(s - 1) to s - 1 at index e + s - 1; times a factor of step s it has those up to
    // 2 s - 1.
    let step = |c: &mut C, p: &[One<C::V>], f: &[One<C::V>]| {
        let s = p.len().div_ceil(2);
        let mut n = vec![None; 4 * s - 1];
        for d in 0..3 {
            n[s - 1 + d * s] = Some(times(c, &f[d], &p[s - 1], None))
        }
        for e in 1..s {
            let (hi, lo) = (&p[e + s - 1].1, &p[e - 1].1);
            let (top, bot, sum) = (c.mul(&f[2].1, hi), c.mul(&f[0].1, lo), c.add(hi, lo));
            let (l0, l1) = (c.add(hi, &bot), c.add(lo, &top));
            n[e + 2 * s - 1] = Some(One(false, mul_add(c, &f[1].1, &sum, &l0)));
            n[e + s - 1] = Some(One(false, mul_add(c, &f[1].1, &sum, &l1)));
            (n[e + 3 * s - 1], n[e - 1]) = (Some(One(false, top)), Some(One(false, bot)));
        }
        n.into_iter().map(Option::unwrap).collect::<Vec<_>>()
    };
    let l1 = step(c, &f[0], &f[1]);
    let q = step(c, &f[3], &f[4]);
    let lo = step(c, &l1, &f[2]);
    // The last factor is (1 + s) + s X^32.
    let s = c.add(&a[5], &b[5]);
    let hi: Vec<_> = (0..8)
        .map(|i| {
            if i % 4 == 0 {
                return times(c, &One(i == 0, s.clone()), &q[3], None);
            }
            let (x, y) = (&q[(i + 3) % 8].1, &q[(i + 7) % 8].1);
            let d = c.add(x, y);
            plain(mul_add(c, &s, &d, x))
        })
        .collect();
    let mut ds = vec![0];
    for l in (0..5).flat_map(|x| (0..5).map(move |y| x + 5 * y)) {
        for d in [rot(l), (rot(l) + 1) % 64] {
            if !ds.contains(&d) {
                ds.push(d)
            }
        }
    }
    let first: Vec<_> = ds
        .iter()
        .map(|d| (d % 8 > 0).then(|| times(c, &lo[d % 8 - 1], &hi[(d / 8 + 1) % 8], None).1))
        .collect();
    let mut out = vec![None; 64];
    for (&d, t) in ds.iter().zip(&first) {
        out[d] = Some(times(c, &lo[d % 8 + 7], &hi[d / 8], t.as_ref()))
    }
    out
}
/// `w_x` of a lower layer.
pub fn lower_weights<C: Ctx>(
    c: &mut C,
    ep: &[C::V],
    ey: &[C::V],
    ry: &[C::V],
    en: &[C::V],
    r: &[Option<One<C::V>>],
) -> Vec<C::V> {
    // ps = 1 + r_2 + pl_4.
    let sig = One(true, c.add(&ry[2], &en[4]));
    let mut k: Vec<_> = (0..5).map(|y| c.mul(&ep[y], &en[y])).collect();
    k.extend((0..5).map(|y| times(c, &One(false, ep[y].clone()), &sig, None).1).collect::<Vec<_>>());
    let p: Vec<Vec<Vec<_>>> = (0..2)
        .map(|d| {
            (0..5)
                .map(|x| {
                    (0..5)
                        .map(|y| {
                            let l = x + 5 * y;
                            times(
                                c,
                                &One(false, ey[pi(l) / 5].clone()),
                                r[(rot(l) + d) % 64].as_ref().unwrap(),
                                None,
                            )
                            .1
                        })
                        .collect()
                })
                .collect()
        })
        .collect();
    (0..5)
        .map(|x| {
            let mut v = p[0][x].clone();
            v.extend((0..5).map(|y| c.add(&p[0][(x + 1) % 5][y], &p[1][(x + 4) % 5][y])));
            c.dot(&k, &v)
        })
        .collect()
}

/// `kf_i`, and the coefficient of the layer's round constant.
pub fn lower_scales<C: Ctx>(c: &mut C, w0: &C::V, e0: &C::V, r0: &One<C::V>) -> (C::V, C::V) {
    (times(c, &One(false, e0.clone()), r0, None).1, c.mul(e0, w0))
}

pub(super) fn eta<C: Ctx>(c: &mut C, tr: &mut Verifier<C>) -> Vec<C::V> {
    let e = tr.chal(c);
    powers(c, &e)
}
pub(super) fn top<C: Ctx>(lay: &Layout, c: &mut C, tr: &mut Verifier<C>) -> (Step<C::V>, Vec<Carried<C::V>>) {
    let (v, lu) = (row_vars(lay), lay.lu);
    let mut p = vec![tr.chal(c), tr.chal(c)];
    let a = p[0].clone();
    let (mut claim, mut k) = (c.zero(), 0);
    let mut rounds = |c: &mut C, tr: &mut Verifier<C>, site: &'static str, len: usize, n: usize| {
        c.each(site, len, |c, _| {
            k += 1;
            let e = p[k].clone();
            let x = eq_round(c, tr, &mut claim, &e, n);
            // The last square is not used. It keeps the iterations equal.
            let s = c.sq(&e);
            p.push(s);
            x
        })
    };
    let rz = rounds(c, tr, "bit", 6, 2);
    let ry = rounds(c, tr, "plane", 3, 3);
    let mut rt = rounds(c, tr, "unit", lu - 3, 2);
    rt.extend(rounds(c, tr, "bank", v - lu, 3));
    rt.extend(rounds(c, tr, "lane", 3, 2));
    let b = tr.read_es(c, 5);
    let ep = eta(c, tr);
    let ey = plane_table(c, &ry, if lay.na > 0 { 8 } else { 5 });
    let w = top_weights(c, lay, &a, &ey, &rt[lu - 3], &rt[lu - 2..v - 3]);
    let claim = close(c, &claim, &w, &b, &ep);
    let carried = top_carried(c, lay, &w, &ey, &ep);
    (Step { ep, ey, rz, rt, claim }, carried)
}
pub(super) fn lower<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, s: &Step<C::V>) -> (Step<C::V>, C::V, C::V) {
    let mut claim = s.claim.clone();
    let r = c.each("cubic", 9, |c, _| cubic_round(c, tr, &mut claim));
    let rt = c.each("row", s.rt.len(), |c, k| eq_round(c, tr, &mut claim, &s.rt[k], 2));
    let b = tr.read_es(c, 5);
    let ep = eta(c, tr);
    let ey = plane_table(c, &r[6..], 5);
    let rr = correlation(c, &s.rz, &r[..6]);
    let w = lower_weights(c, &s.ep, &s.ey, &r[6..], &ey, &rr);
    let (k0, rw) = lower_scales(c, &w[0], &ey[0], rr[0].as_ref().unwrap());
    let claim = close(c, &claim, &w, &b, &ep);
    (Step { ep, ey, rz: r[..6].to_vec(), rt, claim }, k0, rw)
}
/// The six layers.
pub fn verify<C: Ctx>(lay: &Layout, c: &mut C, tr: &mut Verifier<C>) -> LayerClaim<C::V> {
    assert!(lay.front_valid());
    let (mut s, carried) = c.scope("kec top", |c| top(lay, c, tr));
    let mut ks = c.each("kec layer", STRIDE - 1, |c, _| {
        let (t, k0, rw) = lower(c, tr, &s);
        s = t;
        (k0, rw)
    });
    ks.reverse();
    let (k0, rw): (Vec<_>, Vec<_>) = ks.into_iter().unzip();
    last_form(c, s, carried, &k0, &rw)
}
/// Their round errors. `small` says that they run over a smaller field, with nonces.
pub fn ledger_in(lay: &Layout, l: &mut crate::outer::ledger::Ledger, small: bool) {
    let (v, lu) = (row_vars(lay), lay.lu);
    if !small {
        l.round("kec top point", 2f64.powi(9 + v as i32) + 3.0)
    }
    let mut line = |s: String, d: usize| {
        if small { l.round_e2(s, d as f64, l.short_nonce(d)) } else { l.round(s, d as f64) }
    };
    if small {
        line("kec top point".into(), 13 + v)
    }
    let top = [(6, 2, "bit"), (3, 3, "plane"), (lu - 3, 2, "unit"), (v - lu, 3, "bank"), (3, 2, "lane")];
    for (n, d, s) in top {
        for k in 0..n {
            line(format!("kec top {s} {k}"), d)
        }
    }
    line("kec top eta".into(), 5);
    for i in (0..STRIDE - 1).rev() {
        for k in 0..9 {
            line(format!("kec layer {i} cubic {k}"), 3)
        }
        for k in 0..v {
            line(format!("kec layer {i} row {k}"), 2)
        }
        line(format!("kec layer {i} eta"), 5);
    }
}
/// Their round errors in the inner format.
pub fn ledger(lay: &Layout, l: &mut crate::outer::ledger::Ledger) {
    ledger_in(lay, l, false)
}
