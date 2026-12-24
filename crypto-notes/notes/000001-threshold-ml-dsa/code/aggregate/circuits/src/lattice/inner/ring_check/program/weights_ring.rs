//! The weights of the digest's elements in the ring form (two-layer-variants.md, section 1).

use super::*;
use crate::lattice::inner::digest::ELEMENTS;

/// The weight o_k = wr^(7 + k) of each element k.
pub(super) struct Weights(Vec<Fv>);
impl Weights {
    /// The powers of wr that the weights use: wr_0 to wr_6, then one for each element.
    pub(super) const POWERS: usize = K + 1 + ELEMENTS;
    /// The weights, from wp, the first POWERS powers of wr.
    pub(super) fn new(_: &mut Rec, wp: &[Fv]) -> Self {
        Self(wp[K + 1..].to_vec())
    }
    /// wc of the pair rows: wc[37 + t] = sum_i phi_i oa(t + i) and wc[53 + t] = sum_i phi_i ob(t + i).
    pub(super) fn wc(&self, c: &mut Rec, phi: &[Fv], r: Fv) -> Vec<Fv> {
        let o = &self.0;
        let wraps = DIGITS - 1;
        // oa(k) and ob(k) for k >= 16: a part that wraps past 16 takes the factor Y, which is r here.
        let ro: Vec<Fv> =
            c.each("r o", 2 * wraps, |c, i| c.mul(r, o[if i < wraps { i } else { SPARE + i - wraps }]));
        let oa = |k: usize| if k < SPARE { o[k] } else { ro[k - SPARE] };
        let ob = |k: usize| {
            if k < SPARE { (k < DIGITS).then(|| o[SPARE + k]) } else { Some(ro[wraps + k - SPARE]) }
        };
        let wa: Vec<Fv> = c.each("wc a", SPARE, |c, x| {
            let terms: Vec<Term> = (0..DIGITS).map(|i| pr(phi[i], oa(x + i))).collect();
            c.row(&terms)
        });
        let wb: Vec<Fv> = c.each("wc b", SPARE, |c, x| {
            let terms: Vec<Term> = (0..DIGITS).filter_map(|i| ob(x + i).map(|y| pr(phi[i], y))).collect();
            c.row(&terms)
        });
        [wa, wb].concat()
    }
    /// sw1 = sum_(k<16) o_k e[k][0] and sw2 = sum_(k<11) o_(16+k) e[k][0].
    pub(super) fn sw(&self, c: &mut Rec, e0: &[Fv]) -> [Fv; 2] {
        let o = &self.0;
        let terms: Vec<Term> = (0..SPARE).map(|k| pr(o[k], e0[k])).collect();
        let al = c.row(&terms);
        let terms: Vec<Term> = (0..DIGITS).map(|k| pr(o[SPARE + k], e0[k])).collect();
        [al, c.row(&terms)]
    }
}
