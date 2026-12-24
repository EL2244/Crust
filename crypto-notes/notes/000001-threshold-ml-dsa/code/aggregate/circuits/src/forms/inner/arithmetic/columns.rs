//! The columns of O3 on the verifier's side, and the column weights and row point of a claim on them
//! (aggregate-inner-proof.md, section 6).

use super::*;

/// The columns of O3 in each half: column (region, word, h) holds at row k word w of entry h 2^hc + k of the
/// region.
pub struct Lay {
    /// log2 of the rows of a column.
    pub hc: usize,
    /// log2 of the entries of a region.
    pub le: usize,
    /// The columns (region, word, high part of the entry), in order.
    pub cols: Vec<(usize, usize, usize)>,
}
impl Lay {
    /// The columns of the prover's layout for regions of 2^le entries in columns of at most 2^hc rows.
    pub fn new(le: usize, hc: usize) -> Self {
        let t = crate::lattice::inner::arithmetic::TableLayout::new(le, hc);
        Self { hc: t.hc, le: t.le, cols: t.cols }
    }
    /// The column weights and row point of Region(rg, p, ww): p has le coordinates, and ww weighs the eight
    /// words of an entry.
    pub fn weights<C: Ctx>(&self, c: &mut C, rg: usize, p: &[C::V], ww: &[C::V]) -> (Vec<C::V>, Vec<C::V>) {
        let hi: Vec<C::V> = (0..1usize << (self.le - self.hc)).map(|h| eq_at(c, &p[self.hc..], h)).collect();
        let wcol = self
            .cols
            .iter()
            .map(|&(r, w, h)| if r != rg { c.zero() } else { c.mul(&ww[w], &hi[h]) })
            .collect();
        (wcol, p[..self.hc].to_vec())
    }
    /// The column weights and row point of the claim at an address point of O3: three word coordinates, le
    /// entry coordinates and two region coordinates.
    pub fn at_point<C: Ctx>(&self, c: &mut C, pt: &[C::V]) -> (Vec<C::V>, Vec<C::V>) {
        let (ww, pe, pr) =
            (eq_tab(c, &pt[..LTW]), pt[LTW..LTW + self.le].to_vec(), pt[LTW + self.le..].to_vec());
        let hi: Vec<C::V> = (0..1usize << (self.le - self.hc)).map(|h| eq_at(c, &pe[self.hc..], h)).collect();
        let rg: Vec<C::V> = (0..4).map(|r| eq_at(c, &pr, r)).collect();
        let wcol = self
            .cols
            .iter()
            .map(|&(r, w, h)| {
                let a = c.mul(&ww[w], &hi[h]);
                c.mul(&a, &rg[r])
            })
            .collect();
        (wcol, pe[..self.hc].to_vec())
    }
}
