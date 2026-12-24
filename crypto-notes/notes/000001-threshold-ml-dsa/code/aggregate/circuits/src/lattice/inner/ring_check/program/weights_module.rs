//! The weights of the digest's elements in the module form (aggregate-inner-proof.md, section 5). A row for
//! each weight would not fit a half, so the sums take the common factors out.

use super::*;
use crate::lattice::inner::digest::ELEMENTS;
use crate::lattice::inner::digest::home;
use crate::lattice::inner::module_digest;

/// The weight wr^(7 + e) of each element e as two factors (module_digest::step).
pub(super) struct Weights {
    /// The factor of each step, (wr^RANK)^h.
    high: Vec<Fv>,
    /// The factor of each element, wr^(7 + l).
    low: Vec<Fv>,
}
impl Weights {
    /// The powers of wr that the weights use.
    pub(super) const POWERS: usize = K + 1 + module_digest::LOWS;
    /// The factors, from wp, the first POWERS powers of wr.
    pub(super) fn new(c: &mut Rec, wp: &[Fv]) -> Self {
        Self {
            high: powers(c, "rho^(rank h)", wp[module_digest::RANK], module_digest::GROUPS + 1),
            low: (0..ELEMENTS).map(|e| wp[K + 1 + module_digest::low(e)]).collect(),
        }
    }
    /// wc of the pair rows: for entry (t, col), the sum of phi_i o_e over the groups with a digit i in the
    /// column and an element e in the row.
    pub(super) fn wc(&self, c: &mut Rec, phi: &[Fv], _r: Fv) -> Vec<Fv> {
        use module_digest::{GROUPS, RANK, WIDTH, digit, element};
        let by_column: Vec<Fv> = c.each("wc column", WIDTH, |c, col| {
            let terms: Vec<Term> =
                (0..GROUPS).filter_map(|g| Some(pr(phi[digit(g, col)?], self.high[g]))).collect();
            c.row(&terms)
        });
        let mut wc =
            c.each("wc upper", RANK * WIDTH, |c, x| c.mul(self.low[x / WIDTH], by_column[x % WIDTH]));
        wc.extend(c.each("wc lower", WIDTH * WIDTH, |c, x| {
            let term =
                |g: usize| Some(pr(phi[digit(g, x % WIDTH)?], self.low[element(g, RANK + x / WIDTH)?]));
            let sum = c.row(&(0..GROUPS).filter_map(term).collect::<Vec<_>>());
            c.mul(self.high[GROUPS], sum)
        }));
        wc
    }
    /// sw1 and sw2: the sums of o_e e[j][0] over the elements in first sums and over those in second sums, j
    /// being each element's spare slot.
    pub(super) fn sw(&self, c: &mut Rec, e0: &[Fv]) -> [Fv; 2] {
        [0, 1].map(|sum| {
            let parts: Vec<Fv> = c.each("sw step", self.high.len(), |c, h| {
                let term = |e: usize| (home(e).1 == sum).then(|| pr(self.low[e], e0[home(e).0]));
                c.row(&module_digest::step(h).filter_map(term).collect::<Vec<_>>())
            });
            let terms: Vec<Term> = self.high.iter().zip(parts).map(|(h, x)| pr(*h, x)).collect();
            c.row(&terms)
        })
    }
}
