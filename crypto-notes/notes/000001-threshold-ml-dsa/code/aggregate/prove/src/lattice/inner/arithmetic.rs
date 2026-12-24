//! The arithmetic table's prover (aggregate-inner-proof.md, section 6): the input of the cells' check in the
//! exponent, the table's values and passes (tables), and the steps R1 to R8 (steps). The items of the trusted
//! side are re-exported here.

pub use circuits::lattice::inner::arithmetic::*;

use crate::boolean::field::E;
use crate::boolean::field::eq_table;
use crate::outer::exponent::cell::fast::Built;
use crate::outer::exponent::*;
use rayon::prelude::*;

/// The steps' formulas on values.
mod formulas;
/// The steps R1 to R8.
mod steps;
/// The table's values and passes.
mod tables;
pub use formulas::*;
pub use steps::*;
pub use tables::*;

/// An element of E in the outer proof's form.
fn re(e: E) -> crate::outer::field::E {
    crate::outer::field::E(e.0)
}

/// An element of E from the outer proof's form.
fn be(e: crate::outer::field::E) -> E {
    E(e.0)
}

/// The cells' tree, (base + 1, limb, alpha) by slot, built once before R1, and the cell products C(c) for c
/// below 2^lc. Cell c + 2^lc hf is cell c of half hf, on that half's V1 and words.
fn terms_input(tab: &XTab, v1: &[E]) -> (Box<Built>, Vec<E>) {
    let (one, lv1) = (DFP << tab.lc, tab.lv1());
    // Slot i is slot within(i) of half half(i).
    let (within, half) = (|i: usize| i & (one - 1), |i: usize| (i >= one) as usize);
    let wired = |i: usize| tab.beta[within(i)] != NONE;
    let alpha =
        |i: usize| if wired(i) { tab.alpha[within(i)] + ((half(i) as u32) << (tab.l3 + 1)) } else { NONE };
    let u = |i: usize| {
        re(if wired(i) { v1[tab.beta[within(i)] as usize + (half(i) << lv1)] + E::ONE } else { E::ZERO })
    };
    let limb = |i: usize| if wired(i) { tab.limb(alpha(i)) as u32 } else { 0 };
    let built = Built::of(tab.lc + 1, tab.words.len(), u, limb, alpha);
    let p = built.products();
    (Box::new(built), p.into_iter().map(be).collect())
}

/// LT of every row, half by half: the product of its cells.
fn lt_of(tab: &XTab, cells: &[E]) -> Vec<E> {
    (0..2 * tab.rows())
        .into_par_iter()
        .with_min_len(256)
        .map(|x| {
            let (r, cells) = (x % tab.rows(), &cells[(x >> tab.lr) << tab.lc..]);
            let mut a = E::ONE;
            for s in 0..1 << LG {
                let g = tab.gamma[(r << LG) + s];
                if g == NONE {
                    if s > 0 { break } else { continue }
                }
                a *= cells[g as usize]
            }
            a
        })
        .collect()
}
