//! The four links of a wide slot on O1 (unregistered-keys.md, section 5): link 0 on the plane block, link 1
//! on the digest words, link 2 on the planes of A and t1 in lane 31, and link 3, which ties the records to
//! their addresses and the copies to their sources. This module pushes the links and gives their weights in
//! closed form.

use super::digest;
use super::rounds::BitClaim;
use crate::boolean::wide::*;
use crate::forms::boolean_half::Link;
use crate::forms::boolean_half::Session;
use crate::outer::context::Ctx;
use crate::outer::field::E;

/// The claim that link 3 leaves: value = RT(slot, at), the record table at the point. The coordinates of at,
/// then those of slot, are the repeated squares of one challenge.
#[derive(Clone, Debug)]
pub struct PublicClaim<V> {
    /// The slot point cs'.
    pub slot: Vec<V>,
    /// The address point cw'.
    pub at: Vec<V>,
    /// The value Pv.
    pub value: V,
}
/// What the links' weights read.
pub struct Links<V> {
    /// Link 0's point: the bit point, then the word point with the plane block's coordinates set.
    block_l: Vec<V>,
    /// Link 1's point.
    digest: digest::Point<V>,
    /// Link 2's point: the bit point, then the word point.
    planes: Vec<V>,
    /// Link 3's address point.
    cw: Vec<V>,
}
/// Pushes links 0 to 3 and draws the points of links 1 and 3. l and a are the link's claims on the plane
/// block and on lane 31, words are the digest words, and pv gives Pv = RT(cs', cw') as a hint, which link 3's
/// absorption binds.
pub(crate) fn push_links<C: Ctx>(
    c: &mut C,
    ses: &mut Session<C>,
    [l, a]: [&BitClaim<C::V>; 2],
    words: &[C::V],
    n: usize,
    pv: impl FnOnce(&[E], &[E]) -> E,
) -> (Links<C::V>, PublicClaim<C::V>) {
    let u = ses.tr.chal(c);
    let digest = digest::point(c, &u, n);
    let digested = digest::value(c, words, &digest);
    let mut cw = vec![ses.tr.chal(c)];
    c.each("public point", ADDR + n - 1, |c, i| cw.push(c.sq(&cw[i])));
    let cs = cw.split_off(ADDR);
    let values = |x: &[C::V]| x.iter().map(|y| c.val(y)).collect::<Vec<_>>();
    let value = pv(&values(&cs), &values(&cw));
    let value = c.hint_e_as(value, "public words' value");
    let all = [(&l.row, &l.value), (&digest.pl, &digested), (&a.row, &a.value), (&cs, &value)];
    for ((tau, value), (base, log_len)) in all.into_iter().zip(LINKS) {
        ses.links.push(Link { tau: tau.clone(), base, log_len, value: value.clone() })
    }
    let block_l = [&l.bit[..], &on_block_l(&l.word, &c.one())].concat();
    let planes = [&a.bit[..], &a.word[..]].concat();
    (Links { block_l, digest, planes, cw: cw.clone() }, PublicClaim { slot: cs, at: cw, value })
}
impl<V: Clone> Links<V> {
    /// The weight of link q at the linear check's point, for the rounds after the lattice half.
    pub fn eval<C: Ctx<V = V>>(&self, c: &mut C, q: usize, ps: &[V], pj: &[V]) -> V {
        match q {
            0 => c.eq_eval(&self.block_l, &[ps, pj].concat()),
            1 => digest_weight(c, &self.digest, ps, pj),
            2 => c.eq_eval(&self.planes, &[ps, pj].concat()),
            _ => weight(c, &self.cw, ps, pj),
        }
    }
}
/// Link 1's weight: F times the digest words' weight at the word point's own coordinates, since the digest
/// words lie in the signature circuit's blocks.
pub(crate) fn digest_weight<C: Ctx>(c: &mut C, p: &digest::Point<C::V>, ps: &[C::V], pj: &[C::V]) -> C::V {
    let w = digest::weight(c, p, ps, &own_point(pj, SL));
    c.prod(&[&pj[SL..TL], &[w]].concat())
}
/// The extension of link 3's weights, om[a] X^b, at (ps, pj): 6 bit coordinates and 13 address coordinates.
/// An address has the step in bits 0 to 6, k in bits 7 to 9, y in bits 10 and 11, and the lane in bit 12.
pub fn weight<C: Ctx>(c: &mut C, cw: &[C::V], ps: &[C::V], pj: &[C::V]) -> C::V {
    assert!(ps.len() == 6 && pj.len() == ADDR && cw.len() == ADDR);
    // For two coordinates: both bits one, both zero, and the two equal.
    let ones = |c: &mut C, a: &[C::V], b: &[C::V]| c.each("both one", a.len(), |c, i| c.mul(&a[i], &b[i]));
    let zero = |c: &C, a: &C::V, b: &C::V, ab: &C::V| c.sum(&[c.one(), a.clone(), b.clone(), ab.clone()]);
    let of = |x: &[C::V], at: &[usize]| at.iter().map(|i| x[*i].clone()).collect::<Vec<_>>();
    // The sum of eq eq over k < 6 for three coordinates: all eight values, less the two with both upper bits
    // set.
    let six = |c: &mut C, a: &[C::V], b: &[C::V], one: &[C::V]| {
        let (all, top) = (c.eq_eval(&a[1..], &b[1..]), c.mul(&one[0], &one[1]));
        c.mul(&c.eq1(&a[0], &b[0]), &c.add(&all, &top))
    };
    let one = ones(c, cw, pj);
    let e2 = c.eq_eval(&cw[..2], &pj[..2]);
    let e3 = c.mul(&e2, &c.eq1(&cw[2], &pj[2]));
    let (o78, o11) = (c.prod(&one[8..10]), c.prod(&one[10..12]));
    let top = c.mul(&o78, &o11);
    let o46 = c.prod(&one[4..7]);
    // Lane 30: steps 120 to 127 of the blocks below 30.
    let rho = {
        let all = c.eq_eval(&cw[8..12], &pj[8..12]);
        let blocks = c.mul(&c.eq1(&cw[7], &pj[7]), &c.add(&all, &top));
        c.prod(&[e3.clone(), one[3].clone(), o46.clone(), blocks, zero(c, &cw[12], &pj[12], &one[12])])
    };
    // Lane 31, k < 6: the steps from 96 on, and 92 to 95.
    let own = {
        let e5 = c.prod(&[e3.clone(), c.eq1(&cw[3], &pj[3]), c.eq1(&cw[4], &pj[4]), one[5].clone()]);
        let low =
            c.prod(&[e2, one[2].clone(), one[3].clone(), one[4].clone(), zero(c, &cw[5], &pj[5], &one[5])]);
        let (k, y) = (six(c, &cw[7..10], &pj[7..10], &one[8..10]), c.eq_eval(&cw[10..12], &pj[10..12]));
        c.prod(&[c.add(&e5, &low), one[6].clone(), k, y])
    };
    // The sources of the copies: e < 23 is all 32 less 24 to 31, and less 23.
    let src = {
        let (a, b) = (&cw[..5], &pj[2..7]);
        let o = ones(c, a, b);
        let l3 = c.eq_eval(&a[..3], &b[..3]);
        let h2 = c.eq_eval(&a[3..], &b[3..]);
        let from24 = c.mul(&o[3], &o[4]);
        let most = c.mul(&l3, &c.add(&h2, &from24));
        let at23 =
            c.prod(&[o[0].clone(), o[1].clone(), o[2].clone(), zero(c, &a[3], &b[3], &o[3]), o[4].clone()]);
        let (ka, kb) = (&cw[7..10], of(pj, &[7, 10, 11]));
        let ko = ones(c, &ka[1..], &kb[1..]);
        let (k, y) = (six(c, ka, &kb, &ko), c.eq_eval(&cw[10..12], &pj[..2]));
        c.prod(&[&of(cw, &[5, 6])[..], &of(pj, &[8, 9]), &[c.add(&most, &at23), k, y]].concat())
    };
    // mu: steps 112 to 119 of block 31.
    let mu = c.prod(&[e3, zero(c, &cw[3], &pj[3], &one[3]), o46, one[7].clone(), top]);
    let lane31 = c.mul(&one[12], &c.sum(&[own, src, mu]));
    // The extension of b -> X^b, one factor for each bit of b.
    let mut f: Vec<_> =
        (0..6).map(|k| c.add(&c.one(), &c.scale(&ps[k], E::from_k(1 ^ 1 << (1 << k))))).collect();
    f.push(c.add(&rho, &lane31));
    c.prod(&f)
}
