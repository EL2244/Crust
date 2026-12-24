//! The claims that leave, section 10, as points on the stack of tables.
use super::arithmetic::Wiring;
use super::boolean::Boolean;
use super::rounds::{Checked, bits, filled, require};
use crate::field::{E4, Field};
use crate::tables::TermList;

/// A claim on the stack: column part, row part, selector, table coordinates and value.
pub struct Leaving {
    /// The column part.
    pub col: Vec<E4>,
    /// The row part.
    pub row: Vec<E4>,
    /// The selector.
    pub sel: Vec<E4>,
    /// The four table coordinates.
    pub tab: Vec<E4>,
    /// The value.
    pub value: E4,
}

/// The first claim, whose table coordinates (lb, 0, 0, 1) weigh T and Kc, tables 8 and 9.
pub fn on_circuit(b: &Boolean) -> Leaving {
    Leaving {
        col: [&b.p[13..], &b.p[..13]].concat(),
        row: [&b.zc[..4], &b.zc[6..]].concat(),
        sel: b.zc[4..6].to_vec(),
        tab: vec![b.lb, E4::ZERO, E4::ZERO, E4::ONE],
        value: b.value,
    }
}

/// A claim on a wiring or on omega: column part C, row part R[0..4] || 0 || R[6..], selector R[4..6].
pub fn on_wiring(table: u64, (r, c, value): &Wiring) -> Leaving {
    let row = [&r[..4], &[E4::ZERO], &r[6..]].concat();
    Leaving { col: c.clone(), row, sel: r[4..6].to_vec(), tab: bits(table, 0, 4), value: *value }
}

/// Evaluates a claim on a term list of the class, with both parts filled with zeros.
pub fn holds(terms: &TermList, c: &Leaving) -> Checked<()> {
    let point =
        [filled(&c.col, terms.big_mu), filled(&c.row, terms.big_mr), c.sel.clone(), c.tab.clone()].concat();
    require(terms.tab(&point) == c.value, "a claim on a table")
}
