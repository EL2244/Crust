//! The parts of the linear check's matrix and constants that the verifier computes in closed form
//! (aggregate-inner-proof.md, section 8): RR and Kr at the linear check's point, and the row weight wrow of
//! the slot table at the closing rounds' point. The slot table itself is not read here; its value at that
//! point leaves as a claim.

use super::e;
use crate::boolean::circuit::ALPHA;
use crate::boolean::circuit::Circuit;
use crate::boolean::circuit::DELTA;
use crate::boolean::circuit::GAMMA;
use crate::boolean::field as bf;
use crate::boolean::keccak::PI_SRC;
use crate::boolean::keccak::RHO;
use crate::boolean::wide::*;
use crate::outer::context::Ctx;
use crate::outer::field::*;
use std::collections::BTreeSet;

/// f8(a), the byte a as an element (aggregate-inner-proof.md, section 8).
fn f8(a: u8) -> E {
    e(bf::E::from_f8(a))
}
/// The product of xs, as a chain of products in one loop.
pub(crate) fn prod_loop<C: Ctx>(c: &mut C, xs: &[C::V]) -> C::V {
    let Some((f, r)) = xs.split_first() else {
        return c.one();
    };
    let mut p = f.clone();
    c.each("product", r.len(), |c, i| p = c.mul(&p, &r[i]));
    p
}
/// The sum of x, as one linear row.
fn sum<C: Ctx>(c: &C, x: &[C::V]) -> C::V {
    c.lincomb_k(x, &vec![1; x.len()])
}
/// The sum of the entries of x at the set bits of mask, as one linear row.
fn subset<C: Ctx>(c: &C, x: &[C::V], mask: u64) -> C::V {
    c.lincomb_k(x, &core::array::from_fn::<u64, 64, _>(|s| mask >> s & 1))
}

/// What the zerocheck's points and the batching challenges fix on the side of the rows, and the tables made
/// from them.
pub struct Rows<V> {
    /// The Lagrange weights of the skip's points at the skip challenge.
    lag: Vec<V>,
    /// The linear check's batching challenges a.
    al: Vec<V>,
    /// The row points of the two sides, rt and zt.
    r: [Vec<V>; 2],
    /// The lane point zy.
    ry: Vec<V>,
    /// The eq tables of the two sides' row points, made on first use.
    tk: Option<[Vec<V>; 2]>,
    /// wb1, the lanes' weights on side 1.
    wb1: Vec<V>,
    /// wb0, the lanes' weights on side 0, without a_4.
    wb0: [E; 25],
    /// wo, the output lanes' weights.
    wo: [E; 25],
    /// The table zk.
    kappa: [E; 32],
}

impl<V: Clone> Rows<V> {
    /// The weights from the skip weights lag, the batching challenges al, and the points rt, zt and zy.
    pub fn new<C: Ctx<V = V>>(c: &mut C, lag: Vec<V>, al: &[V], r_t: &[V], rho_t: &[V], rho_y: &[V]) -> Self {
        let (g, d, kappa) = (GAMMA.map(f8), DELTA.map(f8), crate::boolean::zerocheck::kappa().map(e));
        let lin: [E; 5] =
            core::array::from_fn(|x| g[x] + g[(x + 3) % 5] + if x == 1 { d[1].sq() } else { E::ZERO });
        let quad = [
            c.add(&al[1], &al[3]),
            c.add(&al[2], &al[3]),
            c.add(&al[0], &al[2]),
            al[1].clone(),
            al[0].clone(),
        ];
        let yt = c.eq_wires(rho_y);
        let wb1 = c.each("wb1", 25, |c, i| {
            let q = c.scale(&quad[i % 5], d[i % 5]);
            c.mul(&yt[i / 5], &q)
        });
        Self {
            lag,
            al: al.to_vec(),
            r: [r_t.to_vec(), rho_t.to_vec()],
            ry: rho_y.to_vec(),
            tk: None,
            wb1,
            kappa,
            wb0: core::array::from_fn(|i| kappa[i / 5] * lin[i % 5]),
            wo: core::array::from_fn(|i| kappa[i / 5] * g[i % 5]),
        }
    }
}

/// sum over 1 <= t < 2^n of eq(a, t) eq(b, t - 1), one loop step a coordinate. s is the sum below 2^i, and w
/// is eq(a's low i coordinates, 0) eq(b's low i coordinates, 2^i - 1). Step i adds the term of t = 2^i, w a_i
/// (1 + b_i), and keeps the terms whose bit i is alike in t and t - 1, s eq(a_i, b_i).
pub fn shifted_pairs<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> C::V {
    assert!(a.len() == b.len() && !a.is_empty());
    let ab = c.mul(&a[0], &b[0]);
    let (mut s, mut w) = (c.add(&a[0], &ab), c.add(&b[0], &ab));
    c.each("shifted pairs", a.len() - 1, |c, j| {
        let i = j + 1;
        let ab = c.mul(&a[i], &b[i]);
        let x = c.mul(&s, &c.eq1(&a[i], &b[i]));
        let y = c.mul(&w, &c.add(&a[i], &ab));
        s = c.add(&x, &y);
        w = c.mul(&w, &c.add(&b[i], &ab));
    });
    s
}

impl<V: Clone> Rows<V> {
    /// The eq tables of the two sides' row points, 2^tl entries each.
    fn slot_tables<C: Ctx<V = V>>(&mut self, c: &mut C, tl: usize) -> [Vec<V>; 2] {
        if self.tk.is_none() {
            let t = [0, 1].map(|k| {
                c.scope("slot eq", |c| {
                    let r = self.r[k][..tl].to_vec();
                    c.eq_wires(&r)
                })
            });
            self.tk = Some(t);
        }
        self.tk.clone().unwrap()
    }
    /// P(w) of section 8 for the 25 lanes: Cr(RHO[m]) (w[m] + cs[(x + 4) mod 5]) + Cr(RHO[m] + 1) cs[(x + 1)
    /// mod 5] for lane m, with x = m mod 5 and cs the column sums of w. r holds the correlations of the skip
    /// weights, Cr(d) at r[(64 - d) mod 64].
    fn pulled<C: Ctx<V = V>>(&self, c: &mut C, r: &[V], w: &[V]) -> Vec<V> {
        let corr = |d: usize| r[(64 - d % 64) % 64].clone();
        let cs: Vec<V> = (0..5)
            .map(|x| {
                let s = sum(c, &(0..5).map(|y| w[x + 5 * y].clone()).collect::<Vec<_>>());
                c.fix(&s)
            })
            .collect();
        c.each("pull", 25, |c, m| {
            let (x, d) = (m % 5, RHO[m] as usize);
            let a = c.add(&w[m], &cs[(x + 4) % 5]);
            c.dot(&[corr(d), corr(d + 1)], &[a, cs[(x + 1) % 5].clone()])
        })
    }
    /// S0 and S1 of section 8: the lanes' values weighed by wb0 and wb1 through Keccak's permutation pi.
    fn by_side<C: Ctx<V = V>>(&self, c: &mut C, u: &[V]) -> [V; 2] {
        let mut dst = [0; 25];
        for i in 0..25 {
            dst[PI_SRC[i]] = i
        }
        let s0 = (0..25).fold(c.zero(), |s, m| c.add(&s, &c.scale(&u[m], self.wb0[dst[m]])));
        let w1: Vec<V> = (0..25).map(|m| self.wb1[dst[m]].clone()).collect();
        [s0, c.dot(&w1, u)]
    }
    /// (RR, Kr) at the linear check's point p = (p_s, p_j), for a slot of one circuit.
    pub fn closed<C: Ctx<V = V>>(&mut self, c: &mut C, cir: &Circuit, p_s: &[V], p_j: &[V]) -> (V, V) {
        assert!(self.r.iter().all(|r| r.len() == cir.tl));
        self.closed_in(c, cir, p_s, p_j, None)
    }
    /// RR and Kr on the low tl coordinates of the sides' row points, with each side's part of RR times its
    /// factor in by, if any. Rows t0 + r of a unit with r > 0 carry a shift (the set SH), and every row of a
    /// unit carries the output term (SM).
    fn closed_in<C: Ctx<V = V>>(
        &mut self,
        c: &mut C,
        cir: &Circuit,
        p_s: &[V],
        p_j: &[V],
        by: Option<&[V; 2]>,
    ) -> (V, V) {
        let tl = cir.tl;
        let tk = self.slot_tables(c, tl);
        let et = c.eq_wires(&p_j[..tl]);
        let mut el = c.eq_wires(&p_j[tl..]);
        el.truncate(25);
        let r = crate::outer::linear_check::correlate(c, p_s, &self.lag);
        let u = self.pulled(c, &r, &el);
        let rv = self.by_side(c, &u);
        let (mut shift, mut same) = (BTreeSet::new(), BTreeSet::new());
        for un in &cir.units {
            for r in 0..un.rc.len() {
                same.insert(un.t0 + r);
                if r > 0 {
                    shift.insert(un.t0 + r);
                }
            }
        }
        let n = 1usize << tl;
        let (xs, xm): (Vec<usize>, Vec<usize>) =
            ((1..n).filter(|t| !shift.contains(t)).collect(), (0..n).filter(|t| !same.contains(t)).collect());
        let pj = p_j[..tl].to_vec();
        // Over all rows in closed form, less the few rows outside the set: sum_(1 <= t < 2^tl) eq(r_k, t)
        // eq(p, t - 1) by shifted_pairs, and sum_t eq(r_0, t) eq(p, t) = eq(r_0, p). The rows left out take
        // one dot each.
        let mut sh: Vec<V> = (0..2)
            .map(|k| {
                let rk = self.r[k][..tl].to_vec();
                let full = shifted_pairs(c, &rk, &pj);
                if xs.is_empty() {
                    return full;
                }
                let (a, b): (Vec<V>, Vec<V>) =
                    xs.iter().map(|&t| (tk[k][t].clone(), et[t - 1].clone())).unzip();
                let out = c.dot(&a, &b);
                c.add(&full, &out)
            })
            .collect();
        let mut sm = {
            let r0 = self.r[0][..tl].to_vec();
            let f: Vec<V> = r0.iter().zip(&pj).map(|(x, y)| c.eq1(x, y)).collect();
            let full = prod_loop(c, &f);
            if xm.is_empty() {
                full
            } else {
                let (a, b): (Vec<V>, Vec<V>) = xm.iter().map(|&t| (tk[0][t].clone(), et[t].clone())).unzip();
                let out = c.dot(&a, &b);
                c.add(&full, &out)
            }
        };
        if let Some(by) = by {
            sh = (0..2).map(|k| c.mul(&sh[k], &by[k])).collect();
            sm = c.mul(&sm, &by[0]);
        }
        let ro = (0..25).fold(c.zero(), |s, l| c.add(&s, &c.scale(&el[l], self.wo[l])));
        let out = c.prod(&[ro, r[0].clone(), sm]);
        let s0 = c.mul(&rv[0], &sh[0]);
        let s0 = c.add(&s0, &out);
        let s0 = c.mul(&self.al[4], &s0);
        let s1 = c.mul(&rv[1], &sh[1]);
        let rr = c.add(&s0, &s1);
        // Kr: all units have Keccak's round constants, so rounds that share a constant share its sum of lag,
        // and one loop over the rounds sums the units' rows of a round.
        let rc0 = &cir.units[0].rc;
        assert!(cir.units.iter().all(|u| u.rc == *rc0), "the units share their round constants");
        let t0: Vec<usize> = cir.units.iter().map(|u| u.t0).collect();
        let nz: Vec<usize> = (0..rc0.len()).filter(|&r| rc0[r] != 0).collect();
        let a = c.each("rc round", nz.len(), |c, j| {
            let s = sum(c, &t0.iter().map(|&t| tk[0][t + nz[j]].clone()).collect::<Vec<_>>());
            c.fix(&s)
        });
        let b: Vec<V> = nz.iter().map(|&r| subset(c, &self.lag, rc0[r])).collect();
        let v = c.dot(&a, &b);
        let v = c.scale(&v, self.wo[0]);
        let crr = c.mul(&self.al[4], &v);
        (rr, crr)
    }
    /// wrow~ at rho = (b': 6, c, idx: L), lowest first: the generic rows' weight gen at c = 0, and the units'
    /// at c = 1.
    pub(crate) fn w_row<C: Ctx<V = V>>(&mut self, c: &mut C, cir: &Circuit, rho: &[V]) -> V {
        let tl = cir.tl;
        assert!(rho.len() >= 12 && self.r.iter().all(|r| r.len() == tl));
        let tk = self.slot_tables(c, tl);
        let (cb, idx) = (&rho[6], &rho[7..]);
        let one = c.one();
        let ([g0, g1], corr) = self.generic(c, tl, rho);
        let r#gen = {
            let s = c.add(&g0, &g1);
            c.mul(&corr[0], &s)
        };
        let nu = cir.units.len();
        // Unit rows: the lane in the low 5 bits of idx, the unit above.
        let mut elo = c.eq_wires(&idx[..5]);
        elo.truncate(25);
        let uhi = &idx[5..];
        let eu = if uhi.is_empty() {
            vec![one.clone()]
        } else {
            let mut t = c.eq_wires(uhi);
            t.truncate(nu.min(1 << uhi.len()));
            t
        };
        let u = self.pulled(c, &corr, &elo);
        let a = self.by_side(c, &u);
        let b: Vec<V> = (0..2)
            .map(|k| {
                let t: Vec<V> = cir.units.iter().take(eu.len()).map(|un| tk[k][un.t0].clone()).collect();
                c.dot(&eu[..t.len()], &t)
            })
            .collect();
        let s0 = c.prod(&[self.al[4].clone(), a[0].clone(), b[0].clone()]);
        let unit = c.dot(&[s0, a[1].clone()], &[one.clone(), b[1].clone()]);
        let (g, u) = (c.mul(&c.add(cb, &one), &r#gen), c.mul(cb, &unit));
        c.add(&g, &u)
    }
    /// The generic rows' weights by side at rho, without the factor Cr_b'(0) and on the low tl coordinates of
    /// the row points; and the correlations Cr of the skip weights at b'.
    fn generic<C: Ctx<V = V>>(&self, c: &mut C, tl: usize, rho: &[V]) -> ([V; 2], Vec<V>) {
        let (sp, idx, l_bits) = (&rho[..6], &rho[7..], rho.len() - 7);
        let one = c.one();
        // The expression in the low 3 bits of idx, then yb, the low 4 bits of the generic row, then its other
        // bits.
        let e8 = c.eq_wires(&idx[..3]);
        let alpha = f8(ALPHA);
        let w0 = {
            let a = c.add(&e8[2], &c.scale(&e8[5], alpha));
            c.mul(&self.al[4], &a)
        };
        let w1 = {
            let a2 = c.scale(&self.al[2], alpha);
            c.dot(
                &[self.al[0].clone(), self.al[1].clone(), a2, self.al[3].clone()],
                &[e8[0].clone(), e8[1].clone(), e8[3].clone(), e8[4].clone()],
            )
        };
        let yb = &idx[3..7.min(l_bits)];
        let y4 = c.eq_wires(yb);
        let ysum0 =
            y4.iter().enumerate().fold(c.zero(), |s, (b, x)| c.add(&s, &c.scale(x, self.kappa[16 + b])));
        // sum_y eq(yb, y) eq(zy, 16 + y) = zy_4 prod_(i < |yb|) eq(yb_i, zy_i) prod_(i >= |yb|) (1 + zy_i).
        let ry = self.ry.clone();
        let mut f: Vec<V> =
            (0..4).map(|i| if i < yb.len() { c.eq1(&yb[i], &ry[i]) } else { c.add(&ry[i], &one) }).collect();
        f.push(ry[4].clone());
        let ysum1 = prod_loop(c, &f);
        let hi = &idx[7.min(l_bits)..];
        let tsum = |c: &mut C, r: &[V]| -> V {
            let n = hi.len().min(r.len());
            let mut f: Vec<V> = (0..n).map(|i| c.eq1(&hi[i], &r[i])).collect();
            f.extend(hi[n..].iter().map(|x| c.add(x, &c.one())));
            f.extend(r[n..].iter().map(|x| c.add(x, &c.one())));
            prod_loop(c, &f)
        };
        let (r0, r1) = (self.r[0][..tl].to_vec(), self.r[1][..tl].to_vec());
        let (t0, t1) = (tsum(c, &r0), tsum(c, &r1));
        let corr = crate::outer::linear_check::correlate(c, sp, &self.lag);
        let g0 = c.prod(&[w0, ysum0, t0]);
        let g1 = c.prod(&[w1, ysum1, t1]);
        ([g0, g1], corr)
    }
}

/// The factors by block of a wide slot's closing rounds, for the two sides (unregistered-keys.md, section 5).
pub struct Blocks<V> {
    /// For each side, whether its row point lies in the signature circuit's blocks, as an extension.
    pub pi: [V; 2],
    /// Whether the column point lies in the signature circuit's blocks, as an extension.
    pub f: V,
    /// For each side, the sum over all blocks b of eq(row point, b) eq(column point, b).
    pub eh: [V; 2],
    /// For each side, the same sum over the block circuit's blocks: eh less the signature circuit's part.
    pub sigma: [V; 2],
}
impl<V: Clone> Rows<V> {
    /// The factors by block at the column point p_j.
    pub fn blocks<C: Ctx<V = V>>(&self, c: &mut C, p_j: &[V]) -> Blocks<V> {
        let f = c.prod(&p_j[SL..TL]);
        let sides = c.each("block factors", 2, |c, x| {
            let r = &self.r[x];
            let (pi, low, high) =
                (c.prod(&r[SL..TL]), c.eq1(&r[BL], &p_j[BL]), c.eq_eval(&r[SL..TL], &p_j[SL..TL]));
            let (eh, sig) = (c.mul(&low, &high), c.prod(&[pi.clone(), f.clone(), low]));
            let sigma = c.add(&eh, &sig);
            [pi, eh, sigma]
        });
        let pick = |i: usize| [sides[0][i].clone(), sides[1][i].clone()];
        Blocks { pi: pick(0), eh: pick(1), sigma: pick(2), f }
    }
    /// RR and Kr for a wide slot. All blocks place their units alike, so each sum is one block's times eh.
    pub(crate) fn closed_wide<C: Ctx<V = V>>(
        &mut self,
        c: &mut C,
        w: &Wide,
        p_s: &[V],
        p_j: &[V],
        b: &Blocks<V>,
    ) -> (V, V) {
        self.closed_in(c, &w.block, p_s, &own_point(p_j, BL), Some(&b.eh))
    }
    /// (wb, ws): wrow~ at rho by side, for the block circuit and for the signature circuit.
    pub(crate) fn w_row_wide<C: Ctx<V = V>>(&mut self, c: &mut C, rho: &[V]) -> ([V; 2], [V; 2]) {
        assert_eq!(rho.len(), 7 + IDX);
        let tk = self.slot_tables(c, BL);
        let (cb, idx) = (&rho[6], &rho[7..]);
        let (g, corr) = self.generic(c, BL, rho);
        let mut elo = c.eq_wires(&idx[..5]);
        elo.truncate(25);
        let eu = c.eq_wires(&idx[5..9]);
        let u = self.pulled(c, &corr, &elo);
        let mut a = self.by_side(c, &u);
        a[0] = c.mul(&self.al[4], &a[0]);
        let on_gen = c.mul(&c.add(cb, &c.one()), &corr[0]);
        let f: Vec<V> = idx[9..].iter().map(|x| c.add(x, &c.one())).chain([cb.clone()]).collect();
        let on_unit = c.prod(&f);
        // The signature circuit's generic rows and first five units lie in its first block, and its other
        // units in the second.
        let sides = c.each("wide row weight", 2, |c, x| {
            let starts: Vec<V> = (0..5).map(|i| tk[x][24 * i].clone()).collect();
            let (first, second) = (c.dot(&eu[..5], &starts), c.dot(&eu[5..10], &starts));
            let (lane, rows) = (c.mul(&on_unit, &a[x]), c.mul(&on_gen, &g[x]));
            let (u0, u1) = (c.mul(&lane, &first), c.mul(&lane, &second));
            let wb = c.add(&rows, &u0);
            let ws = c.lerp(&wb, &u1, &self.r[x][BL]);
            [wb, ws]
        });
        let pick = |i: usize| [sides[0][i].clone(), sides[1][i].clone()];
        (pick(0), pick(1))
    }
}
