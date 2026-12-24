//! The arithmetic table's verifier (aggregate-inner-proof.md, section 6), generic over the context: R0 draws
//! the exponents' bases and the points; R1 checks every row in one zerocheck; after the link (section 7), R2
//! to R8 take its claims to claims on O3, with R2 on gamma's rows, R3 and R4 on the cells, R5 on the bases,
//! R6 on the tree over V1, R7 on the ranks of the signers and R8 on the clear words. It returns the claims on
//! O3, which go to the opening (section 9), and the claims on the wirings gamma, beta and alpha (section 10).

use super::cells;
use super::rounds::BitClaim;
use super::rounds::Level;
use super::rounds::TableClaim;
use super::rounds::dense;
use super::rounds::fma;
use super::rounds::not;
use super::rounds::plain_round;
use super::rounds::poly_round;
use super::rounds::product_tree;
use crate::lattice::inner::arithmetic::PRIMES;
use crate::lattice::inner::arithmetic::SPARE_LOG;
use crate::lattice::inner::arithmetic::lclear;
use crate::lattice::inner::arithmetic::without;
use crate::outer::context::Ctx;
use crate::outer::exponent::CF;
use crate::outer::exponent::DF;
use crate::outer::exponent::FW;
use crate::outer::exponent::KS;
use crate::outer::exponent::LG;
use crate::outer::exponent::LIMB;
use crate::outer::exponent::LTW;
use crate::outer::exponent::R_CLEAR;
use crate::outer::exponent::R_EHAT;
use crate::outer::exponent::R_KP;
use crate::outer::exponent::R_TAU;
use crate::outer::exponent::TW;
use crate::outer::exponent::XTab;
use crate::outer::field::E;
use crate::outer::transcript::Verifier;

/// Small algebra that the steps share.
mod algebra;
/// The columns of O3.
mod columns;
/// R7's parts.
mod rank;
/// R6's table claim.
mod table;
use algebra::*;
pub use columns::Lay;
pub(crate) use rank::prefix_sum_from;
pub(crate) use rank::s_at_most_j;
use table::table_value;

/// R0's challenges.
#[derive(Clone, Debug)]
pub struct Chal<V> {
    /// The nine bases eta_i.
    pub eta: Vec<V>,
    /// chi, the base of the ranks.
    pub chi: V,
    /// chi', the base of the unset bits.
    pub chip: V,
    /// eta', the weight of an entry's words.
    pub etap: V,
    /// The point of R8, with the half last.
    pub zeta: Vec<V>,
    /// The point of R1, with the half last.
    pub xi: Vec<V>,
}
/// Refuses x = 0 by a row x y = 1 with a hint y of its own. A quotient by x is free at x = 0, and this keeps
/// every witness word fixed.
pub(crate) fn no_pole<C: Ctx>(c: &mut C, x: &C::V) {
    c.inv(x);
}
/// R0: eta_0 to eta_8, chi, chi' and eta', then one challenge each for zeta and xi. It refuses eta_i = 0 and
/// chi = 1.
pub fn draw<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, sh: &XTab) -> Chal<C::V> {
    let eta = tr.chals(c, DF);
    let (chi, chip, etap) = (tr.chal(c), tr.chal(c), tr.chal(c));
    // zeta and xi are the points (u, u^2, u^4, ...) of one challenge each.
    let mut point = |c: &mut C, n: usize| -> Vec<C::V> {
        let mut v = vec![tr.chal(c)];
        while v.len() < n {
            let x = c.sq(&v[v.len() - 1]);
            v.push(x)
        }
        v
    };
    let (zeta, xi) = (point(c, lclear(sh) + 1), point(c, sh.lr + 1));
    c.each("pole of eta", DF, |c, t| no_pole(c, &eta[t]));
    let chi1 = c.add(&chi, &c.one());
    no_pole(c, &chi1);
    Chal { eta, chi, chip, etap, zeta, xi }
}
/// What R1 leaves: the point xi' and the five values read.
#[derive(Clone, Debug)]
pub struct RowClaims<V> {
    /// xi', with the half last.
    pub pt: Vec<V>,
    /// LT.
    pub lt: V,
    /// LL0.
    pub ll: V,
    /// NL0.
    pub nl: V,
    /// Rt.
    pub rt: V,
    /// Rk.
    pub rk: V,
}
/// A claim on a wiring: its value at (row, col) is value.
#[derive(Clone, Debug)]
pub struct Wire<V> {
    /// The row point.
    pub row: Vec<V>,
    /// The column point.
    pub col: Vec<V>,
    /// The value.
    pub value: V,
}
/// A claim on O3: sum over its columns c and rows k of wcol[c] wbit[l] eq(prow, k) bit_l(O3[c][k]) = value.
#[derive(Clone, Debug)]
pub struct TableColumns<V> {
    /// The column weights.
    pub wcol: Vec<V>,
    /// The bit weights.
    pub wbit: Vec<V>,
    /// The row point, with the half first.
    pub prow: Vec<V>,
    /// The value.
    pub value: V,
}
/// The link's claims on the bases of the closed blocks, for R5.
#[derive(Clone, Debug)]
pub struct GClaims<V> {
    /// (gp, Gv) on WE's bases.
    pub g: (Vec<V>, V),
    /// (kp, Kv) on WK's bases.
    pub gk: (Vec<V>, V),
    /// The claim on WA's bases, with unregistered keys.
    pub ga: Option<(Vec<V>, V)>,
}
/// What R2 to R8 leave.
#[derive(Clone, Debug)]
pub struct Out<V> {
    /// The claims on O3.
    pub on_table: Vec<TableColumns<V>>,
    /// The claims on gamma, beta and alpha.
    pub wires: Vec<(&'static str, Wire<V>)>,
}

/// R1: sum over the rows of eq(xi, rho) (LT + LL + 1 + eq(rho, ONE) (eta_0 + 1) + Rt Rk NL) = 0, in lr + 1
/// rounds of degree 4, the last over the half.
pub(crate) fn verify_rows<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    sh: &XTab,
    ch: &Chal<C::V>,
) -> RowClaims<C::V> {
    let mut claim = c.zero();
    let pt: Vec<C::V> = c.each("row round", sh.lr + 1, |c, _| poly_round(c, tr, &mut claim, 4));
    let v = tr.read_es(c, 5);
    let one = c.one();
    // Each half has its link block and its row ONE, so these factors do not read the half coordinate.
    let ns = nots(c, &pt[sh.lk..sh.lr]);
    let el = c.prod(&ns);
    let el1 = c.add(&el, &one);
    let ll = fma(c, &el, &v[1], &el1);
    let nn = fma(c, &el, &v[2], &el1);
    let e1 = eq_at(c, &pt[..sh.lr], sh.one);
    let eta1 = c.add(&ch.eta[0], &one);
    let onef = c.mul(&e1, &eta1);
    let rr = c.mul(&v[3], &v[4]);
    let rrn = c.mul(&rr, &nn);
    let f = c.sum(&[v[0].clone(), ll, one, onef, rrn]);
    let e = c.eq_eval(&ch.xi, &pt);
    c.assert_mul(&e, &f, &claim, "rows: R1");
    RowClaims { pt, lt: v[0].clone(), ll: v[1].clone(), nl: v[2].clone(), rt: v[3].clone(), rk: v[4].clone() }
}

/// The ladders of the bases that the leaves of R6's tree read.
struct Ladders<V> {
    /// eta_t^(2^e) for e up to 23.
    eta: Vec<Vec<V>>,
    /// The ladder of eta_t^(q_hf) at t + 9 hf.
    etaq: Vec<Vec<V>>,
    /// At i, the ladder of eta_i^2, the base of zb(v, t) where t + v = i + 9.
    etacf: Vec<Vec<V>>,
}
/// The ladders of R6's leaves, with the hints eta^q checked.
fn ladders<C: Ctx>(c: &mut C, eta: &[C::V], kb: usize) -> Ladders<C::V> {
    let lad = |c: &mut C, x: &C::V, n: usize| -> Vec<C::V> {
        let mut v = vec![x.clone()];
        for _ in 1..n {
            let y = c.sq(v.last().unwrap());
            v.push(y)
        }
        v
    };
    const { assert!(LIMB == 23 && CF == 2) }
    let e: Vec<Vec<C::V>> = c.each("eta ladder", DF, |c, t| lad(c, &eta[t], LIMB + 1));
    // eta^q eta^(2^e) = eta^(2^23) eta for the prime q = 2^23 - 2^e + 1 of each half. The hint is free only
    // if eta = 0, which R0 refuses.
    let etaq = c.each("eta^q ladder", DF * 2, |c, i| {
        let (t, pi) = (i % DF, i / DF);
        let (prime, low) = PRIMES[pi];
        let top = c.mul(&e[t][23], &e[t][0]);
        let q = c.hint_e_as(c.val(&eta[t]).pow(prime), "quotient");
        c.assert_mul(&q, &e[t][low], &top, "rows: eta^q");
        lad(c, &q, kb)
    });
    let etacf = e.iter().map(|x| x[1..].to_vec()).collect();
    Ladders { eta: e, etaq, etacf }
}
/// x eq(a, b), for the half coordinates a and b of a wiring's two points: a wiring joins each half to itself.
fn same_half<C: Ctx>(c: &mut C, x: &C::V, a: &C::V, b: &C::V) -> C::V {
    let e = c.eq1(a, b);
    c.mul(x, &e)
}
/// R2 to R8 with the clear words and the constants of each half. The points of R1's claims and of the link's
/// end with the half coordinate, each claim on O3 has it first in its row point, and the claims on the
/// wirings do not hold it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_after_link<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    sh: &XTab,
    ch: &Chal<C::V>,
    row_claims: &RowClaims<C::V>,
    g: &GClaims<C::V>,
    clear: [&[C::V]; 2],
    konsts: [&[(usize, u64)]; 2],
    bits_b: &[C::V],
    s_bits: &[C::V],
    hc: usize,
) -> Out<C::V> {
    let (xi, xi_h) = row_claims.pt.split_at(sh.lr);
    let one = c.one();
    let zero = c.zero();
    let lay = Lay::new(sh.le, hc);
    let lv1 = sh.lv1();
    // R2: LM on MC, the dense tree over MC's rows, then the rounds over the cells of (W1 + lambda WM)(C + 1).
    // W1, the one cell of each row of the closed blocks in row order, has a closed form; WM, MC's slots,
    // leaves as the claim on gamma.
    let (m0, lmc) = sh.mc;
    let lm = tr.read_e(c);
    let lc = dense(c, tr, LG, Level { row: [&xi[..lmc], xi_h].concat(), pos: vec![], value: lm.clone() });
    let lam = tr.chal(c);
    let e_mc = eq_at(c, &xi[lmc..], m0 >> lmc);
    let lm1 = c.add(&lm, &one);
    let leaf1 = c.add(&lc.value, &one);
    let a = c.add(&row_claims.lt, &one);
    let a = fma(c, &e_mc, &lm1, &a);
    let mut claim = fma(c, &lam, &leaf1, &a);
    let pcl: Vec<C::V> = c.each("gamma round", sh.lc + 1, |c, _| plain_round(c, tr, &mut claim));
    let (pc, pc_h) = pcl.split_at(sh.lc);
    let v = tr.read_es(c, 2);
    let blk = |c: &mut C, first_row: usize, l: usize, first_cell: usize| -> C::V {
        let x = eq_at(c, &xi[l..], first_row >> l);
        let y = eq_at(c, &pc[l..], first_cell >> l);
        let z = c.eq_eval(&xi[..l], &pc[..l]);
        let xy = c.mul(&x, &y);
        c.mul(&xy, &z)
    };
    let mut w1 = blk(c, sh.we.0, sh.we.1, sh.wec);
    if crate::lattice::inner::arithmetic::wk_closed(sh) {
        let t = blk(c, sh.wk.0, sh.wk.1, sh.wkc);
        w1 = c.add(&w1, &t)
    }
    assert_eq!(sh.wa != (0, 0), g.ga.is_some(), "a class with the block WA has a claim on its bases");
    if sh.wa != (0, 0) {
        let t = blk(c, sh.wa.0, sh.wa.1, sh.wac);
        w1 = c.add(&w1, &t)
    }
    let w1 = same_half(c, &w1, &xi_h[0], &pc_h[0]);
    let wm = same_half(c, &v[0], &lc.row[lmc], &pc_h[0]);
    let wsum = fma(c, &lam, &wm, &w1);
    c.assert_mul(&wsum, &v[1], &claim, "rows: gamma rounds");
    let gamma = Wire { row: [&lc.row[..lmc], &lc.pos[..]].concat(), col: pc.to_vec(), value: v[0].clone() };
    let cells_v = c.add(&v[1], &one);
    // R3 and R4: the cells' product tree and the twist, then the limbs' claim on O3 at the word point.
    let l3 = LTW + sh.le + 2;
    let o = c.scope("cells", |c| cells::verify(c, tr, cells_v, pcl, sh.lc + 1, l3 + 2));
    let slot = |p: &[C::V]| without(p, sh.lc);
    let pb = tr.chals(c, 6);
    let wbit = eq_tab(c, &pb);
    let lv = dot(c, &wbit, &o.c3_bits);
    let (wcol, prow) = c.scope("limb weights", |c| lay.at_point(c, &o.c3_pt[..l3]));
    let limb = TableColumns { wcol, wbit, prow: [&o.c3_pt[l3..], &prow].concat(), value: lv };
    let alpha =
        Wire { row: slot(&o.alpha.row), col: o.alpha.col[..l3 + 1].to_vec(), value: o.alpha.val.clone() };
    // R5: the rounds over the bases of V1.
    let pk = tr.chals(c, sh.ck.1 + 1);
    let lam = tr.chal(c);
    let mut vals = vec![
        c.add(&row_claims.rt, &one),
        c.add(&row_claims.rk, &one),
        c.add(&g.g.1, &one),
        c.add(&g.gk.1, &one),
        zero.clone(),
    ];
    vals.extend(g.ga.iter().map(|a| c.add(&a.1, &one)));
    let mut claim = o.v.clone();
    let mut lp = lam.clone();
    for x in &vals {
        claim = fma(c, &lp, x, &claim);
        lp = c.mul(&lp, &lam)
    }
    let px: Vec<C::V> = c.each("bases round", lv1 + 1, |c, _| plain_round(c, tr, &mut claim));
    let v = tr.read_es(c, 2);
    let ext = |c: &C, p: &[C::V], first: usize, l: usize| -> Vec<C::V> {
        assert_eq!(p.len(), l + 1);
        let mut q = p[..l].to_vec();
        for j in l..lv1 {
            q.push(k(c, first >> j & 1 == 1))
        }
        q.extend_from_slice(&p[l..]);
        q
    };
    let mut pts = vec![
        ext(c, &row_claims.pt, 0, sh.lr),
        ext(c, &row_claims.pt, sh.rows(), sh.lr),
        ext(c, &g.g.0, sh.we.0, sh.we.1),
        ext(c, &g.gk.0, sh.wk.0, sh.wk.1),
        ext(c, &pk, sh.ck.0, sh.ck.1),
    ];
    pts.extend(g.ga.iter().map(|a| ext(c, &a.0, sh.wa.0, sh.wa.1)));
    let mut wsum = same_half(c, &v[0], &o.xp[sh.lc], &px[lv1]);
    let mut lp = lam.clone();
    c.each("bases point", pts.len(), |c, i| {
        let e = c.eq_eval(&pts[i], &px);
        wsum = fma(c, &lp, &e, &wsum);
        lp = c.mul(&lp, &lam)
    });
    c.assert_mul(&wsum, &v[1], &claim, "rows: bases");
    let beta = Wire { row: slot(&o.xp), col: px[..lv1].to_vec(), value: v[0].clone() };
    let v1v = c.add(&v[1], &one);
    // R6: the tree over V1, its table by the kind of group, and the split of its bit claim.
    let ngrp = (2 * (sh.rows() >> sh.lm) + DF - 1).next_power_of_two();
    let cut = ngrp.trailing_zeros() as usize;
    let (bc, tc): (BitClaim<C::V>, TableClaim<C::V>) = c.scope("fixed tree", |c| {
        product_tree(
            c,
            tr,
            cut + LTW + 1,
            Level { row: px[..sh.lm].to_vec(), pos: px[sh.lm..].to_vec(), value: v1v },
        )
    });
    let tv = c.scope("fixed table", |c| table_value(c, sh, &ch.eta, &tc, cut));
    c.assert_eq(&tv, &tc.value, "rows: fixed tree table");
    let (wpt, (pg, pg_h)) = (&bc.word[..LTW], bc.word[LTW..].split_at(cut));
    let rowpt: Vec<C::V> = [&bc.row[..], &pg[..sh.lr - sh.lm]].concat();
    let v = tr.read_es(c, 3);
    let mu = tr.chal(c);
    let hb = sh.lr - sh.lm;
    let nz = nots(c, pg);
    let f_rt = c.prod(&nz[hb..]);
    let t = c.prod(&nz[hb + 1..]);
    let f_rk = c.mul(&pg[hb], &t);
    let fb: Vec<C::V> = (1..DF).map(|vv| eq_at(c, pg, 2 * (1usize << hb) + vv - 1)).collect();
    let f_b = c.sum(&fb);
    let a = c.mul(&f_rt, &v[0]);
    let b = fma(c, &f_rk, &v[1], &a);
    let sp = fma(c, &f_b, &v[2], &b);
    c.assert_eq(&sp, &bc.value, "rows: fixed tree split");
    let (fixed_tk, fixed_m) = c.scope("fixed claims", |c| {
        let bitw = eq_tab(c, &bc.bit);
        let ww = eq_tab(c, wpt);
        let (wt, prt) = lay.weights(c, R_TAU, &pad(&rowpt, sh.le, &zero), &ww);
        let (wk, _) = lay.weights(c, R_KP, &pad(&rowpt, sh.le, &zero), &ww);
        let mrow = pad(&[&bc.row[..], &bits(c, sh.mult >> sh.lm, hb)[..]].concat(), sh.le, &zero);
        let (wm, prm) = lay.weights(c, R_TAU, &mrow, &ww);
        let wtk: Vec<C::V> = wt.iter().zip(&wk).map(|(x, y)| fma(c, &mu, y, x)).collect();
        let tkv = fma(c, &mu, &v[1], &v[0]);
        let fixed_tk =
            TableColumns { wcol: wtk, wbit: bitw.clone(), prow: [pg_h, &prt].concat(), value: tkv };
        let fixed_m = TableColumns { wcol: wm, wbit: bitw, prow: [pg_h, &prm].concat(), value: v[2].clone() };
        (fixed_tk, fixed_m)
    });
    // R7 checks the ranks of the signers. With unregistered keys the table has no EH entries, no bitmap and
    // no rank, so R7 does not run.
    let r7 = if sh.nkeys == 0 {
        None
    } else {
        let n = sh.nkeys.next_power_of_two();
        let lj = sh.we.1 - 2;
        assert_eq!((bits_b.len(), s_bits.len()), (n, lj + 1), "rows: bitmap and s bits");
        s_at_most_j(c, s_bits);
        let chi1 = c.add(&ch.chi, &one);
        // p_x = chi^rank(x), with the ranks after the spare slots, and b_x p_x = (p_(x+1) + p_x) /
        // (chi + 1).
        let mut p = (0..SPARE_LOG).fold(ch.chi.clone(), |x, _| c.sq(&x));
        let step: Vec<C::V> = c.each("rank", n, |c, x| {
            let f = fma(c, &bits_b[x], &chi1, &one);
            let q = c.mul(&p, &f);
            let d = c.add(&p, &q);
            p = q;
            d
        });
        // chi^s from the bits of s.
        let mut pw = ch.chi.clone();
        let mut chs = one.clone();
        c.each("chi^s", s_bits.len(), |c, i| {
            let d = c.add(&pw, &one);
            let f = fma(c, &s_bits[i], &d, &one);
            chs = c.mul(&chs, &f);
            pw = c.sq(&pw)
        });
        c.assert_eq(&p, &chs, "rows: weight of the bitmap");
        let mut claim = zero.clone();
        let pt: Vec<C::V> =
            c.each("rank round", n.trailing_zeros() as usize, |c, _| poly_round(c, tr, &mut claim, 2));
        let v = tr.read_es(c, 2);
        let a = {
            let t = eq_tabs(c, &pt);
            let set = fold16(c, "rank set", step, &t);
            let inv = c.hint_e_as(c.val(&set) * c.val(&chi1).inv(), "quotient");
            c.assert_mul(&inv, &chi1, &set, "rows: rank quotient");
            let mut w = ch.chip.clone();
            let mut f = vec![];
            for x in &pt {
                f.push((not(c, x), c.mul(x, &w)));
                w = c.sq(&w)
            }
            let t: Vec<Vec<C::V>> = f
                .chunks(4)
                .map(|q| if q.len() == 1 { vec![q[0].0.clone(), q[0].1.clone()] } else { tensor(c, q) })
                .collect();
            let unset = fold16(c, "rank unset", nots(c, bits_b), &t);
            let sh = ch.chip.clone();
            fma(c, &sh, &unset, &inv)
        };
        // The sum over SPARE <= x < s of eq(pt, x) chi^x, from the bits of s; x's bits from lj on are zero,
        // since s <= 2^lj.
        let b = c.scope("prefix", |c| prefix_sum_from(c, &pt, &ch.chi, s_bits));
        let nd = nots(c, &pt[lj..]);
        let dz = c.prod(&nd);
        let d = c.mul(&dz, &v[1]);
        let x = c.mul(&a, &v[0]);
        let y = fma(c, &b, &d, &x);
        c.assert_eq(&y, &claim, "rows: rank");
        Some((pt, v, lj))
    };
    let (rank, copy) = c.scope("rank and copy claims", |c| {
        let kb = k64_bits(c);
        let rank = r7.as_ref().map(|(pt, v, lj)| {
            let lj = *lj;

            let mut ep = one.clone();
            let ww: Vec<C::V> = (0..TW)
                .map(|w| {
                    if w < FW {
                        let e = ep.clone();
                        ep = c.mul(&ep, &ch.etap);
                        e
                    } else {
                        zero.clone()
                    }
                })
                .collect();
            // The next power of eta' weighs the half, so the ten words that an entry has in both halves take
            // independent weights.
            let half = &[ep][..];
            let (wc, pr) = lay.weights(c, R_EHAT, &pad(pt, sh.le, &zero), &ww);
            let rank_e =
                TableColumns { wcol: wc, wbit: kb.clone(), prow: [half, &pr].concat(), value: v[0].clone() };
            let row: Vec<C::V> = [
                &[zero.clone(), zero.clone()][..],
                &pt[..lj],
                &bits(c, sh.we.0 >> sh.we.1, sh.le - sh.we.1)[..],
            ]
            .concat();
            let (wc, pr) = lay.weights(c, R_TAU, &row, &ww);
            let rank_we =
                TableColumns { wcol: wc, wbit: kb.clone(), prow: [half, &pr].concat(), value: v[1].clone() };
            (rank_e, rank_we)
        });
        // R8: the clear words that the verifier holds, by dot products a call of the transcript at a time,
        // and the constants by linear rows: sum_i lo_i K_i with K_i = sum over blocks b of the constant at 16
        // b + i times eq(zeta_hi, b).
        let (zeta, zeta_h) = ch.zeta.split_at(lclear(sh));
        let ez = eq_tabs(c, zeta);
        let hiw = c.eq_wires(&zeta[4..]);
        let mut value = |c: &mut C, pi: usize| {
            let nb = clear[pi].len().div_ceil(16);
            let mut kcol: Vec<Vec<(usize, u64)>> = vec![vec![]; 16];
            for &(at, w) in konsts[pi] {
                assert!(at >= 16 * nb, "constants follow the front's words");
                kcol[at % 16].push((at / 16, w))
            }
            let kv: Vec<C::V> = (0..16)
                .map(|i| {
                    let t: Vec<C::V> =
                        kcol[i].iter().map(|(b, w)| c.scale(&hiw[*b], E::from_k(*w))).collect();
                    c.sum(&t)
                })
                .collect();
            let sk = c.dot(&ez[0], &kv);
            let mut g = clear[pi].to_vec();
            g.resize(1usize << zeta.len(), zero.clone());
            let x = crate::outer::opening::fold_list(c, &g, zeta);
            c.add(&x, &sk)
        };
        let v = c.each("copy half", 2, &mut value);
        let cv = c.lerp(&v[0], &v[1], &zeta_h[0]);
        let wwz = eq_tab(c, &zeta[..LTW]);
        let (wc, pr) = lay.weights(c, R_CLEAR, &pad(&zeta[LTW..], sh.le, &zero), &wwz);
        let copy = TableColumns { wcol: wc, wbit: kb, prow: [zeta_h, &pr].concat(), value: cv };
        (rank, copy)
    });
    let mut on_table = vec![fixed_tk, fixed_m, limb, copy];
    if let Some((e, w)) = rank {
        on_table.extend([e, w])
    }
    Out { on_table, wires: vec![("gamma", gamma), ("beta", beta), ("alpha", alpha)] }
}
