//! The deeper tables, shared deep coins and adders on pieces.
use super::Gates;
use super::Table;
use super::Terms;
use super::Value;
use super::bit_of;
use super::changes;
use super::deeper;
use super::ends;
use super::forms_of;
use super::function;
use super::prefixes;
use super::products;
use super::rows;
use super::total;
use crate::profile::Row;

/// The fair bits of a place, t_s.
pub const OWN: usize = 17;
/// The places of a group.
pub const GROUP: usize = 64;
/// The deep coins of a group.
pub const COINS: usize = 5;

/// The table of a part.
pub struct Deeper {
    /// Rows 1 to 17, on the shorter index.
    pub own: Vec<u8>,
    /// For each of them the other half of cell 0.
    pub halves: Vec<u8>,
    /// The rows below, on the full index.
    pub deep: Vec<u8>,
    /// The alias table with the same masses.
    pub cells: Table,
}

/// The tables of a row, on whole or on half integers.
pub fn tables(row: Row, half: bool) -> [Deeper; 2] {
    match (row == Row::Small, half) {
        (false, false) => deeper::whole(),
        (false, true) => deeper::half(),
        (true, false) => deeper::small_whole(),
        (true, true) => deeper::small_half(),
    }
}

impl Deeper {
    /// The bits w of a magnitude.
    pub fn width(&self) -> usize {
        self.cells.index()
    }

    /// Whether a cell 0 holds two magnitudes.
    pub fn split(&self) -> bool {
        let mut out = false;
        for g in 0..OWN {
            out |= self.own[g << (self.width() - 2)] != self.halves[g];
        }
        out
    }

    /// The bits of a place: its index, its fair bits and the bit that picks a half.
    pub fn own_bits(&self) -> usize {
        self.width() - 2 + OWN + self.split() as usize
    }

    /// The bits of a coin: its index and its fair bits.
    pub fn coin_bits(&self) -> usize {
        self.width() + self.cells.bits - OWN
    }

    /// For each row whether the halves differ in bit i, and 0 for the rows below.
    fn gaps(&self, i: usize) -> Vec<u128> {
        let mut out = vec![0; OWN + 1];
        for g in 0..OWN {
            out[g] = (((self.own[g << (self.width() - 2)] ^ self.halves[g]) >> i) & 1) as u128;
        }
        out
    }
}

/// What these circuits ask beside gates.
pub trait Lanes: Gates {
    /// A public vector of bits.
    type Shown: Copy;
    /// Runs of lanes (vector, first lane, count), one after another.
    fn join(&mut self, parts: &[(Self::Bits, usize, usize)]) -> Self::Bits;
    /// An open place on a vector.
    fn open(&mut self, x: Self::Bits) -> Self::Shown;
    /// A vector times a public one.
    fn times(&mut self, x: Self::Bits, by: Self::Shown) -> Self::Bits;
}

/// The counts n_(i + 1) from n_i and d_i, in runs of g lanes, where i is counted from 0.
fn counted<C: Lanes>(c: &mut C, (n, d, zero): (C::Bits, C::Bits, C::Bits), i: usize, g: usize) -> C::Bits {
    let stay = c.sum(&[n, d], false);
    if i + 1 < COINS {
        let (low, high) = (c.join(&[(stay, 0, g * (i + 1)), (zero, 0, g)]), (d, 0, g * (i + 1)));
        let high = c.join(&[(zero, 0, g), high]);
        c.sum(&[low, high], false)
    } else {
        let high = c.join(&[(zero, 0, g), (d, 0, g * (COINS - 1))]);
        c.sum(&[stay, high], false)
    }
}

/// For each place i of g groups the runs d_(i, 1) and on, and a run of zeros.
fn counter<C: Lanes>(c: &mut C, deep: C::Bits, g: usize) -> (Vec<C::Bits>, C::Bits) {
    let first = c.join(&[(deep, 0, g)]);
    let (zero, one, mut out) = (c.sum(&[first, first], false), c.sum(&[first, first], true), vec![first]);
    let mut n = counted(c, (one, first, zero), 0, g);
    for i in 1..GROUP {
        let here = c.join(&vec![(deep, g * i, g); if i < COINS { i + 1 } else { COINS }]);
        out.push(c.keep(vec![(here, n)], None));
        n = counted(c, (n, out[i], zero), i, g);
    }
    (out, zero)
}

/// Whether a place takes coin j, on all lanes.
fn takes<C: Lanes>(c: &mut C, (d, zero): (&[C::Bits], C::Bits), j: usize, g: usize) -> C::Bits {
    let mut runs = Vec::with_capacity(GROUP);
    for i in 0..GROUP {
        runs.push(if i < j { (zero, 0, g) } else { (d[i], g * j, g) });
    }
    c.join(&runs)
}

/// A bit of coin j, at all places of its group.
fn lent<C: Lanes>(c: &mut C, bit: Value<C::Bits>, j: usize, g: usize) -> Value<C::Bits> {
    if let Value::Bits(x) = bit { Value::Bits(c.join(&[(x, g * j, g); GROUP])) } else { bit }
}

/// Whether cell 0 gives its other half, if a cell is split.
fn picked<C: Gates>(c: &mut C, all: &[C::Bits], pick: &[C::Bits]) -> Value<C::Bits> {
    let mut terms = Terms::new();
    for i in 0..pick.len() {
        let first = function(c, all, 1);
        terms.add(Value::Bits(pick[i]), first);
    }
    terms.end(c)
}

/// The terms of bit i on rows 1 to 17.
fn own_bit<C: Lanes>(
    c: &mut C,
    (table, i): (&Deeper, usize),
    all: &[C::Bits],
    zeros: &[C::Bits],
    other: Value<C::Bits>,
) -> Terms<C::Bits> {
    let (mut forms, gaps) = (forms_of(&table.own, OWN, table.width() - 2, i), table.gaps(i));
    forms.push(0);
    let mut terms = bit_of(c, all, zeros, &forms);
    let sum = total(c, &changes(&gaps, zeros, 0), gaps[0] == 1);
    terms.add(other, sum);
    terms
}

/// The terms of the bits of a magnitude for g groups. Place i of group k lies in lane g i + k of own, and coin j in
/// lane g j + k of coins.
pub fn shared<C: Lanes>(
    c: &mut C,
    table: &Deeper,
    (own, coins): (&[C::Bits], &[C::Bits]),
    g: usize,
) -> Vec<Terms<C::Bits>> {
    let w = table.width();
    let terms = rows(c, &table.deep, &coins[..w - 1], &coins[w - 1..]);
    let coins = ends(c, terms);
    let (all, zeros) = (products(c, &own[..w - 2]), prefixes(c, &own[w - 2..w - 2 + OWN]));
    let other = picked(c, &all, &own[w - 2 + OWN..]);
    let ((d, zero), mut taken, mut out) = (counter(c, zeros[OWN - 1], g), Vec::new(), Vec::new());
    for j in 0..COINS {
        taken.push(takes(c, (&d, zero), j, g));
    }
    for i in 0..w {
        let mut terms = own_bit(c, (table, i), &all, &zeros, other);
        for j in 0..COINS {
            let bit = lent(c, coins[i], j, g);
            terms.add(Value::Bits(taken[j]), bit);
        }
        out.push(terms);
    }
    out
}

/// The carry of a full adder.
fn carry<C: Gates>(c: &mut C, [x, y, z]: [C::Bits; 3]) -> Terms<C::Bits> {
    let product = (c.sum(&[x, z], false), c.sum(&[y, z], false));
    Terms { products: vec![product], linear: vec![z], one: false }
}

/// Adds a column. The first adder takes three bits, each later one the sum and two more, and a last one may take one
/// more. It gives the sum and the terms of the carries.
fn column<C: Gates>(c: &mut C, bits: &[C::Bits]) -> (C::Bits, Vec<Terms<C::Bits>>) {
    let (mut sum, mut out) = (bits[0], Vec::new());
    for k in 0..(bits.len() - 1) / 2 {
        let three = [sum, bits[2 * k + 1], bits[2 * k + 2]];
        out.push(carry(c, three));
        sum = c.sum(&three, false);
    }
    if bits.len().is_multiple_of(2) {
        let two = [sum, bits[bits.len() - 1]];
        out.push(Terms { products: vec![(two[0], two[1])], linear: Vec::new(), one: false });
        sum = c.sum(&two, false);
    }
    (sum, out)
}

/// The kept places of these terms.
pub fn kept<C: Gates>(c: &mut C, mut terms: Vec<Terms<C::Bits>>) -> Vec<C::Bits> {
    let mut out = Vec::with_capacity(terms.len() + 1);
    for i in 0..terms.len() {
        let (products, linear) = core::mem::replace(&mut terms[i], Terms::new()).form(c, None);
        out.push(c.keep(products, linear));
    }
    out
}

/// Adds bit x to a column, opens the sum bit and gives the carries.
fn add<C: Lanes>(c: &mut C, mut bits: Vec<C::Bits>, x: C::Bits, shown: &mut Vec<C::Shown>) -> Vec<C::Bits> {
    let last = bits.len() % 2 == 1;
    if !last {
        bits.push(x);
    }
    let (sum, carries) = column(c, &bits);
    let mut out = kept(c, carries);
    let sum = if last { c.sum(&[sum, x], false) } else { sum };
    let reply = c.open(sum);
    if last {
        let met = c.times(x, reply);
        out.push(c.sum(&[x, met], false));
    }
    shown.push(reply);
    out
}

/// Adds the number with the bits x, the pieces, which lie column by column, and the bits of up in column 0. It gives
/// the opened bits, and the terms of the sum and the carries of the step above them.
pub fn adders<C: Lanes>(
    c: &mut C,
    x: &[C::Bits],
    pieces: &[C::Bits],
    mut up: Vec<C::Bits>,
) -> (Vec<C::Shown>, Vec<Terms<C::Bits>>) {
    let (sets, mut shown) = (pieces.len() / x.len(), Vec::with_capacity(x.len()));
    for i in 0..x.len() {
        let mut bits = pieces[sets * i..sets * (i + 1)].to_vec();
        bits.extend_from_slice(&up);
        up = add(c, bits, x[i], &mut shown);
    }
    let (sum, mut carries) = column(c, &up);
    let mut out = vec![Terms { products: Vec::new(), linear: vec![sum], one: false }];
    out.append(&mut carries);
    (shown, out)
}

#[cfg(test)]
mod tests;
