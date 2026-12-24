//! The arithmetic table's layout and the facts about it that the verifier and the class builders share
//! (aggregate-inner-proof.md, section 6): the two primes, the columns of O3 and their regions, and the closed
//! blocks.

use super::link;
use crate::boolean::field::E;
use crate::boolean::field::eq_table;
use crate::outer::exponent::Class;
use crate::outer::exponent::DF;
use crate::outer::exponent::DFP;
use crate::outer::exponent::FW;
use crate::outer::exponent::LG;
use crate::outer::exponent::LIMB;
use crate::outer::exponent::LTW;
use crate::outer::exponent::NONE;
use crate::outer::exponent::Q;
use crate::outer::exponent::TW;
use crate::outer::exponent::XTab;

/// The check of a class's table against the structure that the verifier assumes.
mod template;
pub(crate) use template::*;

/// Each half's prime as (q, e) with q = 2^23 - 2^e + 1. This form lets the verifier check the hint eta^q by
/// eta^q eta^(2^e) = eta^(2^23) eta.
pub const PRIMES: [(u64, usize); 2] = [(Q, 13), (8_257_537, 17)];
const _: () = assert!(
    PRIMES[0].0 == (1 << LIMB) - (1 << PRIMES[0].1) + 1
        && PRIMES[1].0 == (1 << LIMB) - (1 << PRIMES[1].1) + 1
);
pub use super::digest::SPARE_LOG;
/// p without its coordinate i.
pub fn without<T: Clone>(p: &[T], i: usize) -> Vec<T> {
    [&p[..i], &p[i + 1..]].concat()
}

/// eq(p, x) for the integer x, whose bit i meets coordinate i.
pub fn eq_at(p: &[E], x: usize) -> E {
    p.iter().enumerate().map(|(i, r)| if x >> i & 1 == 1 { *r } else { E::ONE + *r }).product()
}

/// The columns of O3 in each half. Column (g, w, h), region g outermost, holds at row k word w of entry h
/// 2^hc + k of region g, with w below five in TAU and EH and below eight in KP and CLEAR.
#[derive(Clone, Debug)]
pub struct TableLayout {
    /// log2 of the rows of a column.
    pub hc: usize,
    /// log2 of the entries of a region.
    pub le: usize,
    /// The columns (region, word, high part of the entry), in order.
    pub cols: Vec<(usize, usize, usize)>,
}
pub use crate::outer::exponent::R_CLEAR;
pub use crate::outer::exponent::R_EHAT;
pub use crate::outer::exponent::R_TAU;
impl TableLayout {
    /// The layout for regions of 2^le entries in columns of 2^hc rows, or fewer where le is smaller.
    pub fn new(le: usize, hc: usize) -> Self {
        let hc = hc.min(le);
        let mut cols = vec![];
        for r in 0..4 {
            let nw = if r == R_TAU || r == R_EHAT { FW } else { TW };
            for w in 0..nw {
                for h in 0..1usize << (le - hc) {
                    cols.push((r, w, h))
                }
            }
        }
        Self { hc, le, cols }
    }
    /// The column weights and row point of Region(rg, p, ww) of section 6: weight ww[w] eq(p[hc..], h) on the
    /// columns of region rg, zero on the others; p has le coordinates.
    pub fn weights(&self, rg: usize, p: &[E], ww: &[E]) -> (Vec<E>, Vec<E>) {
        assert_eq!(p.len(), self.le);
        let wcol = self
            .cols
            .iter()
            .map(|&(r, w, h)| if r != rg { E::ZERO } else { ww[w] * eq_at(&p[self.hc..], h) })
            .collect();
        (wcol, p[..self.hc].to_vec())
    }
    /// The column weights and row point of the claim at an address point pt of O3: three word coordinates, le
    /// entry coordinates and two region coordinates.
    pub fn at_point(&self, pt: &[E]) -> (Vec<E>, Vec<E>) {
        assert_eq!(pt.len(), LTW + self.le + 2);
        let (ww, pe, pr) = (eq_table(&pt[..LTW]), &pt[LTW..LTW + self.le], &pt[LTW + self.le..]);
        let wcol =
            self.cols.iter().map(|&(r, w, h)| ww[w] * eq_at(&pe[self.hc..], h) * eq_at(pr, r)).collect();
        (wcol, pe[..self.hc].to_vec())
    }
}

/// Whether WK lies outside MC, so that R2 takes its cells in closed form. It lies in MC for registered keys
/// at nu = 10 and 12.
pub fn wk_closed(sh: &XTab) -> bool {
    !(sh.wk.0 >= sh.mc.0 && sh.wk.0 < sh.mc.0 + (1 << sh.mc.1))
}

/// log2 of the words of CLEAR that R8 covers, at least those of one entry.
pub fn lclear(tab: &XTab) -> usize {
    (tab.nclear.max(1).next_power_of_two().trailing_zeros() as usize).max(LTW)
}
