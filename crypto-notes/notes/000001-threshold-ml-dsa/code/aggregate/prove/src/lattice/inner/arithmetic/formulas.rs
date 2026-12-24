//! The formulas of the arithmetic table's steps over E (aggregate-inner-proof.md, section 6), as the prover
//! computes them. The verifier's side is forms::inner::arithmetic.

use super::*;
use crate::boolean::transcript::Challenger;
use crate::lattice::claims::BitClaim;
use crate::lattice::inner::digest::SPARE;

/// What a group of 2^lm entries of V1 holds (R6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grp {
    /// Rt of the rows.
    Rt,
    /// Rk of the rows.
    Rk,
    /// B_v of MULT's rows.
    B(usize),
    /// Padding.
    Pad,
}
/// The groups of V1: 2^hb of Rt, 2^hb of Rk, B_1 to B_8, then padding to a power of two.
pub fn groups(tab: &XTab) -> Vec<Grp> {
    let ng = 2 * (tab.rows() >> tab.lm) + DF - 1;
    (0..ng.next_power_of_two())
        .map(|g| {
            let h = tab.rows() >> tab.lm;
            if g < h {
                Grp::Rt
            } else if g < 2 * h {
                Grp::Rk
            } else if g < ng {
                Grp::B(g - 2 * h + 1)
            } else {
                Grp::Pad
            }
        })
        .collect()
}
/// eq(p, q) of two points.
pub(crate) fn eq_pts(p: &[E], q: &[E]) -> E {
    p.iter().zip(q).map(|(a, b)| E::ONE + *a + *b).product()
}
/// A claim on O3: sum over its columns c and rows k of wcol[c] wbit[l] eq(prow, k) bit_l(O3[c][k]) = value.
/// Row 2 k + hf of a column is row k of half hf, so prow starts with the half coordinate.
#[derive(Clone, Debug, PartialEq)]
pub struct TableColumns {
    /// The column weights.
    pub(crate) wcol: Vec<E>,
    /// The bit weights.
    pub(crate) wbit: Vec<E>,
    /// The row point.
    pub(crate) prow: Vec<E>,
    /// The value.
    pub value: E,
}
/// The bit weights 2^l of a word.
pub(crate) fn k64_bits() -> Vec<E> {
    (0..64)
        .map(|s| {
            let mut e = E::ZERO;
            e.0[0] = 1 << s;
            e
        })
        .collect()
}
/// p filled with zeros to le coordinates.
pub(crate) fn pad_entry(p: &[E], le: usize) -> Vec<E> {
    let mut q = p.to_vec();
    q.resize(le, E::ZERO);
    q
}
/// The low n bits of x as a point.
pub(crate) fn bits_of(x: usize, n: usize) -> Vec<E> {
    (0..n).map(|j| if x >> j & 1 == 1 { E::ONE } else { E::ZERO }).collect()
}
/// The word x in E.
pub(crate) fn k64(x: u64) -> E {
    let mut e = E::ZERO;
    e.0[0] = x;
    e
}
/// Poly_d's next claim from c = (c0, c2, ..., cd) with c1 = claim + c2 + ... + cd (aggregate-inner-proof.md,
/// section 1); d = 2 is Plain.
pub(crate) fn next_claim(claim: E, c: &[E], r: E) -> E {
    let c1 = claim + c[1..].iter().copied().sum::<E>();
    let mut co = vec![c[0], c1];
    co.extend_from_slice(&c[1..]);
    co.iter().rev().fold(E::ZERO, |a, x| a * r + *x)
}
/// R0's challenges.
#[derive(Clone, Debug)]
pub struct Chal {
    /// The nine bases eta_i.
    pub eta: [E; DF],
    /// chi.
    pub(crate) chi: E,
    /// chi'.
    pub(crate) chip: E,
    /// eta'.
    pub(crate) etap: E,
    /// R8's point, with the half last.
    pub(crate) zeta: Vec<E>,
    /// R1's point, with the half last.
    pub xi: Vec<E>,
}
/// R0: eta_0 to eta_8, chi, chi', eta', u0 and u1, with zeta = (u0, u0^2, u0^4, ...) and xi = (u1, u1^2,
/// ...).
pub fn draw(tr: &mut impl Challenger, tab: &XTab) -> Chal {
    let eta: [E; DF] = core::array::from_fn(|_| tr.challenge());
    let (chi, chip, etap) = (tr.challenge(), tr.challenge(), tr.challenge());
    let mut point = |n: usize| -> Vec<E> {
        (0..n)
            .scan(tr.challenge(), |a, _| {
                let v = *a;
                *a = v.sqr();
                Some(v)
            })
            .collect()
    };
    let (zeta, xi) = (point(lclear(tab) + 1), point(tab.lr + 1));
    Chal { eta, chi, chip, etap, zeta, xi }
}
/// What R1 leaves: xi' and the five values read.
#[derive(Clone, Debug, PartialEq)]
pub struct RowClaims {
    /// xi'.
    pub(crate) pt: Vec<E>,
    /// LT.
    pub lt: E,
    /// LL0.
    pub(crate) ll: E,
    /// NL0.
    pub(crate) nl: E,
    /// Rt.
    pub(crate) rt: E,
    /// Rk.
    pub(crate) rk: E,
}
/// R1's last check, LT + LL + 1 + eq(xi', ONE) (eta_0 + 1) + Rt Rk NL, at a point whose first lr coordinates
/// name the row.
pub(crate) fn row_value(o: &RowClaims, lr: usize, lk: usize, one: usize, eta0: E) -> E {
    let el: E = o.pt[lk..lr].iter().map(|r| E::ONE + *r).product();
    let (ll, nn) = (el * o.ll + E::ONE + el, el * o.nl + E::ONE + el);
    o.lt + ll + E::ONE + eq_at(&o.pt[..lr], one) * (eta0 + E::ONE) + o.rt * o.rk * nn
}
/// R2's W1 = blk(WE, wec) + [WK outside MC] blk(WK, wkc) + blk(WA, wac), at xi = xi' and pt = pc.
pub(crate) fn w1_value(sh: &XTab, xi: &[E], pt: &[E]) -> E {
    let blk = |first_row: usize, l: usize, first_cell: usize| -> E {
        eq_at(&xi[l..], first_row >> l) * eq_at(&pt[l..], first_cell >> l) * eq_pts(&xi[..l], &pt[..l])
    };
    let mut v = blk(sh.we.0, sh.we.1, sh.wec);
    if wk_closed(sh) {
        v += blk(sh.wk.0, sh.wk.1, sh.wkc)
    }
    if sh.wa != (0, 0) {
        v += blk(sh.wa.0, sh.wa.1, sh.wac)
    }
    v
}
/// R2's start claim LT + 1 + e_mc (LM + 1) + lambda (value + 1), with e_mc = eq(xi'[len(MC)..], MC >>
/// len(MC)) and value the dense tree's.
pub(crate) fn gamma_claim(lt: E, e_mc: E, lm: E, leaf: E, lam: E) -> E {
    lt + E::ONE + e_mc * (lm + E::ONE) + lam * (leaf + E::ONE)
}
/// What R3 leaves for R5: v = sum over slots x of eq(xp, x) (V1[beta(x)] + 1).
#[derive(Clone, Debug, PartialEq)]
pub struct TermClaim {
    /// The point over the slots.
    pub(crate) xp: Vec<E>,
    /// The value.
    pub v: E,
}
/// The link's claims on the bases of the closed blocks.
#[derive(Clone, Debug, PartialEq)]
pub struct GClaims {
    /// (gp, Gv) on WE's bases.
    pub g: (Vec<E>, E),
    /// (kp, Kv) on WK's bases.
    pub(crate) gk: (Vec<E>, E),
    /// The claim on WA's bases, with unregistered keys.
    pub ga: Option<(Vec<E>, E)>,
}
/// R5's start claim v + sum_i lambda^i val_i.
pub(crate) fn merged_claim(t: &TermClaim, row_claims: &RowClaims, g: &GClaims, lam: E) -> E {
    let vals = [row_claims.rt + E::ONE, row_claims.rk + E::ONE, g.g.1 + E::ONE, g.gk.1 + E::ONE, E::ZERO];
    let (mut c, mut l) = (t.v, lam);
    for v in vals {
        c += l * v;
        l *= lam
    }
    if let Some(a) = &g.ga {
        c += l * (a.1 + E::ONE)
    }
    c
}
/// R6's (e1, word point, group point) from the bit claim.
pub(crate) fn split_points(lr: usize, lm: usize, bc: &BitClaim) -> (Vec<E>, &[E], &[E]) {
    let (wpt, pg) = (&bc.word[..LTW], &bc.word[LTW..]);
    ([&bc.row[..], &pg[..lr - lm]].concat(), wpt, pg)
}
/// R7's coefficients. The first list goes by key offset x: chi^(SPARE + rank) for a signer, chi'^(x + 1) for
/// an unset bit. The second goes by slot x: chi^x for SPARE <= x < s, after the SPARE slots of the digest.
pub(crate) fn rank_coefs(n: usize, bitmap: &[u64], s: usize, c: &Chal) -> (Vec<E>, Vec<E>) {
    let (mut cl, mut cr) = (vec![E::ZERO; n], vec![E::ZERO; n]);
    let (mut p, mut cp, mut cx) = (c.chi.pow(SPARE as u64), c.chip, E::ONE);
    for x in 0..n {
        let b = bitmap.get(x / 64).is_some_and(|w| w >> (x % 64) & 1 == 1);
        cl[x] = if b { p } else { cp };
        if b {
            p *= c.chi
        }
        cp *= c.chip;
        if SPARE <= x && x < s {
            cr[x] = cx
        }
        cx *= c.chi;
    }
    (cl, cr)
}
/// R7's claims on O3 at pt: on EH with value bv, and on WE's TAU entries with value dv.
pub(crate) fn rank_claims(
    we: (usize, usize),
    lj: usize,
    pt: &[E],
    etap: E,
    bv: E,
    dv: E,
    lay: &TableLayout,
) -> [TableColumns; 2] {
    let ww: Vec<E> = (0..TW).map(|w| if w < FW { etap.pow(w as u64) } else { E::ZERO }).collect();
    let kb = k64_bits();
    let (wc, pr) = lay.weights(R_EHAT, &pad_entry(pt, lay.le), &ww);
    let ehat = TableColumns { wcol: wc, wbit: kb.clone(), prow: pr, value: bv };
    let row: Vec<E> =
        [&[E::ZERO, E::ZERO][..], &pt[..lj], &bits_of(we.0 >> we.1, lay.le - we.1)[..]].concat();
    let (wc, pr) = lay.weights(R_TAU, &row, &ww);
    let e = TableColumns { wcol: wc, wbit: kb, prow: pr, value: dv };
    [ehat, e]
}
