//! The alias tables of the nonce and of the coin, and the circuits that draw from them.
mod data;

use nunatak_cores::circuit::Builder;
use nunatak_cores::circuit::Gates;
use seed_engine::program::Wire;

pub use data::DIGITS;
pub use data::NONCE;
pub use data::TOP;

/// A cell: its threshold and its alias.
pub type Cell = (u64, u8);

/// A product and a linear part.
pub type Term<B> = (B, B, Option<B>);

/// Gates with sums of many terms.
pub trait Sums: Gates {
    /// The sum of one or more vectors and a constant.
    fn sum(&mut self, parts: &[Self::Bits], one: bool) -> Self::Bits;
}

impl Sums for Builder {
    fn sum(&mut self, parts: &[Wire], one: bool) -> Wire {
        self.program.sum_of(parts, one)
    }
}

/// The number of the tables of a scale.
pub fn row(scale: usize) -> usize {
    (scale > 320) as usize + (scale > 384) as usize
}

/// The normal form of a function of up to six bits: bit a of the result says whether the product of the bits that a
/// names is a term. Bit j of table is the value at j, and n counts the arguments.
pub fn normal(table: u64, n: usize) -> u64 {
    let mut out = table;
    for i in 0..n {
        for j in 0..1usize << n {
            if (j >> i) & 1 == 1 {
                out ^= ((out >> (j ^ 1 << i)) & 1) << j;
            }
        }
    }
    out
}

/// All products of the bits, at the number whose bits name the factors. Entry 0 repeats the first bit and is not read.
/// A product of d bits takes its lowest 1, 2 or 4 factors, the most that lie under d, times the others.
pub fn products<C: Gates>(c: &mut C, bits: &[C::Bits]) -> Vec<C::Bits> {
    let mut out = vec![bits[0]];
    for a in 1..1usize << bits.len() {
        let (d, mut high) = ((a as u32).count_ones() as usize, a);
        for _ in 0..d.next_power_of_two() / 2 {
            high &= high - 1;
        }
        let next = if d == 1 {
            bits[a.trailing_zeros() as usize]
        } else {
            c.keep(vec![(out[a ^ high], out[high])], None)
        };
        out.push(next);
    }
    out
}

/// The sum that a normal form names, with further terms. None if only the constant is left.
fn terms<C: Sums>(c: &mut C, all: &[C::Bits], form: u64, further: &[C::Bits]) -> Option<C::Bits> {
    let mut parts = further.to_vec();
    for a in 1..all.len() {
        if (form >> a) & 1 == 1 {
            parts.push(all[a]);
        }
    }
    if parts.is_empty() { None } else { Some(c.sum(&parts, form & 1 == 1)) }
}

/// The normal form of bit k of the thresholds (side 0) or of the aliases (side 1).
fn column(cells: &[Cell], side: usize, k: usize) -> u64 {
    let mut table = 0;
    for j in 0..cells.len() {
        table |= ((if side == 0 { cells[j].0 } else { cells[j].1 as u64 } >> k) & 1) << j;
    }
    normal(table, cells.len().trailing_zeros() as usize)
}

/// Whether the number whose digits are the complements of fair lies under the threshold of the cell, from the products
/// of the index bits. A table of one cell has no index bits, and all is then empty.
pub fn below<C: Sums>(c: &mut C, cells: &[Cell], all: &[C::Bits], fair: &[C::Bits]) -> C::Bits {
    let mut carry = None;
    for k in 0..fair.len() {
        let form = column(cells, 0, k);
        carry = match carry {
            Some(x) => {
                let (left, right) = (c.xor(fair[k], x), terms(c, all, form, &[x]).unwrap_or(x));
                Some(c.keep(vec![(left, right)], Some(x)))
            }
            None => match terms(c, all, form, &[]) {
                Some(t) => Some(c.keep(vec![(fair[k], t)], None)),
                None if form == 1 => Some(fair[k]),
                None => None,
            },
        };
    }
    carry.expect("a threshold above 0")
}

/// For each bit of the value, plus the further terms, a product and a linear part: the bit of the index if keep is set,
/// and else that of the alias.
pub fn choice<C: Sums>(
    c: &mut C,
    cells: &[Cell],
    all: &[C::Bits],
    keep: C::Bits,
    further: &[C::Bits],
) -> Vec<Term<C::Bits>> {
    let mut out = Vec::new();
    for i in 0..cells.len().trailing_zeros() as usize {
        let form = column(cells, 1, i);
        let both = terms(c, all, form ^ 1 << (1 << i), &[]).expect("an alias that differs from its index");
        out.push((keep, both, terms(c, all, form, further)));
    }
    out
}

#[cfg(test)]
pub(crate) mod tests;
