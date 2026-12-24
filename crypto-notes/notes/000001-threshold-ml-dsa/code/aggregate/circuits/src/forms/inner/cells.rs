//! R3 and R4 of the arithmetic table (aggregate-inner-proof.md, section 6), the verifier's side, generic over
//! the context: the cells' product tree, the twist that checks the exponents in one claim, and the limbs that
//! alpha reads from O3. Rounds bind the highest coordinate first, the order in which the prover sends them.

use crate::outer::bit_claim::sqrt_fast;
use crate::outer::context::Ctx;
use crate::outer::exponent::cell::ARITY;
use crate::outer::exponent::cell::CLS;
use crate::outer::exponent::cell::CellOut;
use crate::outer::exponent::cell::KB;
use crate::outer::exponent::cell::Wire;
use crate::outer::transcript::Verifier;

/// Rounds of degree deg with eq(p, .) factored out, the highest coordinate first. It returns the challenges,
/// lowest first.
pub(crate) fn eq_rounds<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    claim: &mut C::V,
    p: &[C::V],
    deg: usize,
) -> Vec<C::V> {
    let n = p.len();
    let mut out = c.each("cells eq round", n, |c, i| {
        let q = &p[n - 1 - i];
        let m = tr.read_es(c, deg);
        let r = tr.chal(c);
        let s = c.sum(&m);
        let a = c.mul(q, &s);
        let mut t = c.zero();
        for x in m.iter().rev() {
            let y = c.add(&t, x);
            t = c.mul(&r, &y)
        }
        *claim = c.add(&c.add(claim, &a), &t);
        r
    });
    out.reverse();
    out
}
/// Rounds of degree 2 with no eq factor, over n coordinates. It returns the challenges, lowest first.
pub fn plain<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V, n: usize) -> Vec<C::V> {
    let mut out = c.each("cells plain round", n, |c, _| {
        let m = tr.read_es(c, 2);
        let r = tr.chal(c);
        let a = c.mul(&r, &m[1]);
        let x = c.add(&c.add(&a, &m[1]), claim);
        let a = c.mul(&r, &x);
        *claim = c.add(&a, &m[0]);
        r
    });
    out.reverse();
    out
}
/// Product layers of the given arities, the top first: EqR_a over the column point, then over the row point,
/// then the layer's product. It returns the claim on the leaves with its row and column points.
pub(crate) fn cell_tree<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    mut claim: C::V,
    mut pr: Vec<C::V>,
    mut pc: Vec<C::V>,
    arity: &[usize],
) -> (C::V, Vec<C::V>, Vec<C::V>) {
    for &a in arity {
        pc = eq_rounds(c, tr, &mut claim, &pc, a);
        pr = eq_rounds(c, tr, &mut claim, &pr, a);
        let mut m = tr.read_es(c, a);
        let (l, r) = (c.prod(&m[..a / 2]), c.prod(&m[a / 2..]));
        c.assert_mul(&l, &r, &claim, "cells: layer");
        for s in tr.chals(c, a / 2) {
            m = m.chunks(2).map(|x| c.lerp(&x[0], &x[1], &s)).collect();
            pc.push(s);
        }
        claim = m.pop().unwrap();
    }
    (claim, pr, pc)
}
/// Hor_g(x_0, ..., x_k) = x_0 + g (x_1 + g (x_2 + ...)), squaring the inner sum at each step if frob.
pub(crate) fn horner<C: Ctx>(c: &mut C, g: &C::V, x: &[C::V], frob: bool) -> C::V {
    let (last, rest) = x.split_last().unwrap();
    let mut a = last.clone();
    let n = rest.len();
    c.each(if frob { "horner frob" } else { "horner" }, n, |c, i| {
        let x = &rest[n - 1 - i];
        let s = if frob { c.sq(&a) } else { a.clone() };
        let m = c.mul(g, &s);
        a = c.add(&m, x)
    });
    a
}
/// The square root of v, a hint checked by one squaring.
fn sqrt_hint<C: Ctx>(c: &mut C, v: &C::V) -> C::V {
    let r = c.hint_e(sqrt_fast(c.val(v)));
    c.assert_mul(&r, &r, v, "cells: square root");
    r
}

/// R3 and R4 over both halves: lc and lh count the half's coordinate too, the last cell coordinate and the
/// last word coordinate. The halves share alpha, so the prover sends the value of one half's wiring, and the
/// check of the limbs gains the factor eq of those two coordinates. Each point that leaves (xp, the point on
/// O3 and alpha's row and column) keeps its own half coordinate.
pub fn verify<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    claim: C::V,
    pc: Vec<C::V>,
    lc: usize,
    lh: usize,
) -> CellOut<C::V> {
    let (cl, pr, pcol) = cell_tree(c, tr, claim, pc, vec![], &ARITY);
    assert_eq!((pr.len(), pcol.len()), (lc, CLS + 5));
    let mut claim = c.add(&cl, &c.one());
    let rs = eq_rounds(c, tr, &mut claim, &pcol[..CLS], 2);
    let rr = eq_rounds(c, tr, &mut claim, &pr, 2);
    let rho: Vec<C::V> = [rr, rs].concat();
    let (b, u) = (tr.read_es(c, KB), tr.read_es(c, KB));
    let ek = c.eq_wires(&pcol[CLS..]);
    let x = c.each("cells leaf weights", KB, |c, k| c.mul(&ek[k], &b[k]));
    let s = c.dot(&x, &u);
    c.assert_eq(&s, &claim, "cells: leaves");
    // The twist over the 23 powers u_k of the exponents' bits, each with its Frobenius square.
    let g = tr.chal(c);
    let ur: Vec<C::V> = u.iter().rev().cloned().collect();
    let mut claim = horner(c, &g, &ur, true);
    let pt = plain(c, tr, &mut claim, lc + CLS);
    let v = tr.read_e(c);
    let mut z = v.clone();
    c.each("cells power", KB - 1, |c, _| z = c.sq(&z));
    let one = c.one();
    let mut q: Vec<C::V> = pt.iter().map(|p| c.add(p, &one)).collect();
    let twist = |c: &mut C, q: &[C::V]| -> C::V {
        let f: Vec<C::V> = q.iter().zip(&rho).map(|(a, b)| c.add(a, b)).collect();
        c.prod(&f)
    };
    let mut tw = vec![twist(c, &q)];
    tw.extend(c.each("cells twist", KB - 1, |c, _| {
        q = c.each("cells square root", q.len(), |c, j| sqrt_hint(c, &q[j]));
        twist(c, &q)
    }));
    let om = horner(c, &g, &tw, true);
    c.assert_mul(&om, &z, &claim, "cells: twist");
    let xp: Vec<C::V> = q.iter().map(|x| c.add(x, &one)).collect();
    // The limbs through alpha to the half-words of O3.
    let m1 = tr.chal(c);
    let mut claim = horner(c, &m1, &b, false);
    let lp = plain(c, tr, &mut claim, lh);
    let va = tr.read_e(c);
    let bits = tr.read_es(c, 64);
    let t: Vec<C::V> = c.each("cells limb bits", KB, |c, k| c.lerp(&bits[k], &bits[k + 32], &lp[0]));
    let f1 = horner(c, &m1, &t, false);
    let same = c.eq1(&rho[lc - 1], &lp[lh - 1]);
    let f1 = c.mul(&f1, &same);
    c.assert_mul(&va, &f1, &claim, "cells: limbs");
    CellOut {
        v,
        xp,
        alpha: Wire { row: rho, col: lp.clone(), val: va },
        c3_pt: lp[1..].to_vec(),
        c3_bits: bits,
    }
}
