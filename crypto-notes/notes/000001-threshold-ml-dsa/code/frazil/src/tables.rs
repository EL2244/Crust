//! The tables of the nonce and of the coin, and the circuits that draw from them.
//! The calls take 1 to 7 index bits, as many fair bits, rows and cells as their table names, and functions that are not
//! constant. No call tests this. Other shapes, which only a caller can give, may panic or give wrong masses.
mod data;
#[cfg(feature = "levers")]
mod deeper;
#[cfg(feature = "levers")]
pub mod levers;

use crate::profile::Row;

/// An alias table. Cell j keeps its own value with the chance threshold over 2^bits, and else takes its alias.
pub struct Table {
    /// The compared bits.
    pub bits: usize,
    /// Threshold and alias of each cell.
    pub cells: Vec<(u64, u8)>,
}

/// The tables of a row.
pub struct Constants {
    /// For each part the rows at the first 1, with 8 or 16 magnitudes each.
    pub rows: [Vec<u8>; 2],
    /// For each part the alias table with the same masses.
    pub cells: [Table; 2],
    /// The digits of the low part of the coin, above its one fair bit.
    pub digits: Vec<Table>,
    /// The high part of the coin.
    pub top: Table,
}

/// The tables of a row.
pub fn constants(row: Row) -> Constants {
    match row {
        Row::Three => data::three(),
        Row::Two => data::two(),
        Row::Small => data::small(),
    }
}

impl Table {
    /// The bits that number its cells.
    pub fn index(&self) -> usize {
        self.cells.len().trailing_zeros() as usize
    }
}

/// What the circuits ask of a program. Tests run them on bits in the clear.
pub trait Gates {
    /// A vector of bits.
    type Bits: Copy;
    /// The sum of one or more vectors and a constant.
    fn sum(&mut self, parts: &[Self::Bits], one: bool) -> Self::Bits;
    /// A kept place on a sum of products and a linear part.
    fn keep(&mut self, products: Vec<(Self::Bits, Self::Bits)>, linear: Option<Self::Bits>) -> Self::Bits;
    /// The place of a verdict bit.
    fn last(&mut self, products: Vec<(Self::Bits, Self::Bits)>, linear: Option<Self::Bits>) -> Self::Bits {
        self.keep(products, linear)
    }
}

/// A constant or a vector.
#[derive(Clone, Copy)]
pub enum Value<B> {
    /// A constant.
    Fixed(bool),
    /// A vector.
    Bits(B),
}

/// Products and terms of a place. A product with a constant joins the terms.
pub struct Terms<B> {
    products: Vec<(B, B)>,
    linear: Vec<B>,
    one: bool,
}

impl<B: Copy> Terms<B> {
    fn new() -> Terms<B> {
        Terms { products: Vec::new(), linear: Vec::new(), one: false }
    }

    fn add(&mut self, a: Value<B>, b: Value<B>) {
        match (a, b) {
            (Value::Bits(x), Value::Bits(y)) => self.products.push((x, y)),
            (Value::Fixed(true), Value::Bits(x)) | (Value::Bits(x), Value::Fixed(true)) => {
                self.linear.push(x)
            }
            (Value::Fixed(x), Value::Fixed(y)) => self.one ^= x & y,
            _ => {}
        }
    }

    /// The products and the linear part, with a further term. A lone constant is the sum of a factor with itself and one.
    pub fn form<C: Gates<Bits = B>>(mut self, c: &mut C, further: Option<B>) -> (Vec<(B, B)>, Option<B>) {
        if let Some(x) = further {
            self.linear.push(x);
        }
        if self.linear.is_empty() && self.one {
            self.linear = vec![self.products[0].0, self.products[0].0];
        }
        let linear = if self.linear.is_empty() { None } else { Some(c.sum(&self.linear, self.one)) };
        (self.products, linear)
    }

    /// A kept place, or a sum if there is no product.
    fn end<C: Gates<Bits = B>>(self, c: &mut C) -> Value<B> {
        if self.products.is_empty() {
            return total(c, &self.linear, self.one);
        }
        let (products, linear) = self.form(c, None);
        Value::Bits(c.keep(products, linear))
    }
}

fn total<C: Gates>(c: &mut C, parts: &[C::Bits], one: bool) -> Value<C::Bits> {
    if parts.is_empty() { Value::Fixed(one) } else { Value::Bits(c.sum(parts, one)) }
}

/// The normal form of a function of n bits, up to seven: bit a of the result says whether the product of the bits that a
/// names is a term. Bit j of table is the value at j.
fn normal(table: u128, n: usize) -> u128 {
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

/// The number a without its lowest 1, 2 or 4 bits that are set, the most that lie under the count of all.
fn upper(a: usize) -> usize {
    let mut high = a;
    for _ in 0..((a as u32).count_ones() as usize).next_power_of_two() / 2 {
        high &= high - 1;
    }
    high
}

/// Product number a, from the bits and the products before it.
fn product<C: Gates>(c: &mut C, bits: &[C::Bits], before: &[C::Bits], a: usize) -> C::Bits {
    let high = upper(a);
    if high == a {
        bits[a.trailing_zeros() as usize]
    } else {
        c.keep(vec![(before[a ^ high], before[high])], None)
    }
}

/// All products of the bits, at the number whose bits name the factors. Entry 0 repeats the first bit and is not read.
/// A product of d bits takes its lowest 1, 2 or 4 factors, the most that lie under d, times the others.
pub fn products<C: Gates>(c: &mut C, bits: &[C::Bits]) -> Vec<C::Bits> {
    let mut out = vec![bits[0]];
    for a in 1..1usize << bits.len() {
        let next = product(c, bits, &out, a);
        out.push(next);
    }
    out
}

/// The entries from number 1 on whose numbers are set in form.
fn named<B: Copy>(all: &[B], form: u128) -> Vec<B> {
    let mut out = Vec::new();
    for a in 1..all.len() {
        if (form >> a) & 1 == 1 {
            out.push(all[a]);
        }
    }
    out
}

/// The function of the index bits with this table of values, as a sum of their products.
fn function<C: Gates>(c: &mut C, all: &[C::Bits], table: u128) -> Value<C::Bits> {
    let form = normal(table, all.len().trailing_zeros() as usize);
    total(c, &named(all, form), form & 1 == 1)
}

/// The products of the complements of the first 1, 2 and more of the bits.
fn prefixes<C: Gates>(c: &mut C, fair: &[C::Bits]) -> Vec<C::Bits> {
    let mut out = vec![c.sum(&fair[..1], true)];
    for i in 1..fair.len() {
        let next = c.sum(&fair[i..i + 1], true);
        out.push(c.keep(vec![(out[i - 1], next)], None));
    }
    out
}

/// The normal form of bit i of the magnitudes in a row with 2^n entries.
fn form_of(row: &[u8], n: usize, i: usize) -> u128 {
    let mut table = 0;
    for j in 0..row.len() {
        table |= (((row[j] >> i) & 1) as u128) << j;
    }
    normal(table, n)
}

/// The same for count rows.
fn forms_of(rows: &[u8], count: usize, n: usize, i: usize) -> Vec<u128> {
    let mut out = Vec::with_capacity(count);
    for g in 0..count {
        out.push(form_of(&rows[g << n..(g + 1) << n], n, i));
    }
    out
}

/// The prefixes after which the coefficient of product a changes.
fn changes<B: Copy>(forms: &[u128], zeros: &[B], a: usize) -> Vec<B> {
    let mut out = Vec::new();
    for g in 0..zeros.len() {
        if ((forms[g] ^ forms[g + 1]) >> a) & 1 == 1 {
            out.push(zeros[g]);
        }
    }
    out
}

/// Product number a, where the empty product is one.
fn monomial<B: Copy>(all: &[B], a: usize) -> Value<B> {
    if a == 0 { Value::Fixed(true) } else { Value::Bits(all[a]) }
}

/// The terms of one bit, from its normal form in each row.
fn bit_of<C: Gates>(c: &mut C, all: &[C::Bits], zeros: &[C::Bits], forms: &[u128]) -> Terms<C::Bits> {
    let mut terms = Terms::new();
    for a in 0..all.len() {
        let sum = total(c, &changes(forms, zeros, a), (forms[0] >> a) & 1 == 1);
        terms.add(monomial(all, a), sum);
    }
    terms
}

/// The terms of the bits of a magnitude from rows at the first 1.
pub fn rows<C: Gates>(c: &mut C, rows: &[u8], index: &[C::Bits], fair: &[C::Bits]) -> Vec<Terms<C::Bits>> {
    let (all, zeros, mut out) = (products(c, index), prefixes(c, fair), Vec::new());
    for i in 0..index.len() + 1 {
        let forms = forms_of(rows, fair.len() + 1, index.len(), i);
        out.push(bit_of(c, &all, &zeros, &forms));
    }
    out
}

/// The sizes of the groups of a comparison, from the last one up. Each is one bit longer than the one below it, and the
/// first group takes what is left.
fn groups(table: &Table) -> Vec<usize> {
    let (mut out, mut left) = (Vec::new(), table.bits);
    let mut size = table.index().next_power_of_two().trailing_zeros() as usize + 1;
    while left > 0 {
        let next = if left < size { left } else { size };
        out.push(next);
        (left, size) = (left - next, size + 1);
    }
    out
}

/// Bit i of the threshold, cell by cell.
fn thresholds(table: &Table, i: usize) -> u128 {
    let mut out = 0;
    for j in 0..table.cells.len() {
        out |= (((table.cells[j].0 >> i) & 1) as u128) << j;
    }
    out
}

/// Whether the first 1 of a group stands at its place i.
fn first<C: Gates>(c: &mut C, fair: &[C::Bits], zeros: &[C::Bits], i: usize) -> C::Bits {
    if i == 0 { fair[0] } else { c.sum(&zeros[i - 1..i + 1], false) }
}

/// The group on these fair bits, whose first one meets bit top of the threshold, above the value of the groups below.
fn group<C: Gates>(
    c: &mut C,
    (table, top): (&Table, usize),
    all: &[C::Bits],
    fair: &[C::Bits],
    below: Value<C::Bits>,
) -> Value<C::Bits> {
    let (zeros, mut terms) = (prefixes(c, fair), Terms::new());
    for i in 0..fair.len() {
        let here = first(c, fair, &zeros, i);
        let digit = function(c, all, thresholds(table, top - i));
        terms.add(Value::Bits(here), digit);
    }
    terms.add(Value::Bits(zeros[fair.len() - 1]), below);
    terms.end(c)
}

/// The digit of the threshold of the cell at the place of the first 1 among the fair bits, or 0 if there is none.
fn keeps<C: Gates>(c: &mut C, table: &Table, all: &[C::Bits], fair: &[C::Bits]) -> Value<C::Bits> {
    let (sizes, mut below, mut end) = (groups(table), Value::Fixed(false), table.bits);
    for m in 0..sizes.len() {
        let from = end - sizes[m];
        below = group(c, (table, table.bits - 1 - from), all, &fair[from..end], below);
        end = from;
    }
    below
}

/// The function at the alias, cell by cell.
fn aliased(table: &Table, function: u128) -> u128 {
    let mut out = 0;
    for j in 0..table.cells.len() {
        out |= ((function >> table.cells[j].1) & 1) << j;
    }
    out
}

/// The terms of some functions of the value that an alias table draws. Bit x of a function is its value at x.
pub fn alias<C: Gates>(
    c: &mut C,
    table: &Table,
    functions: &[u128],
    index: &[C::Bits],
    fair: &[C::Bits],
) -> Vec<Terms<C::Bits>> {
    let all = products(c, index);
    let (keep, mut out) = (keeps(c, table, &all, fair), Vec::new());
    for i in 0..functions.len() {
        let (other, mut terms) = (aliased(table, functions[i]), Terms::new());
        let (gap, other) = (function(c, &all, functions[i] ^ other), function(c, &all, other));
        terms.add(keep, gap);
        terms.add(Value::Fixed(true), other);
        out.push(terms);
    }
    out
}

/// The functions that give the binary digits of a number of n bits.
pub fn digits(n: usize) -> Vec<u128> {
    let mut out = vec![0; n];
    for i in 0..n {
        for x in 0..1usize << n {
            out[i] |= (((x >> i) & 1) as u128) << x;
        }
    }
    out
}

/// The functions x >= i on g values, for i from 1 to before end.
fn least(g: usize, end: usize) -> Vec<u128> {
    let mut out = Vec::new();
    for i in 1..end {
        out.push((u128::MAX >> (128 - g)) >> i << i);
    }
    out
}

/// The places or sums of all terms, in order.
fn ends<C: Gates>(c: &mut C, mut terms: Vec<Terms<C::Bits>>) -> Vec<Value<C::Bits>> {
    let mut out = Vec::with_capacity(terms.len());
    for i in 0..terms.len() {
        out.push(core::mem::replace(&mut terms[i], Terms::new()).end(c));
    }
    out
}

/// The functions that are 1 at one cell alone.
fn cells<C: Gates>(c: &mut C, all: &[C::Bits]) -> Vec<Value<C::Bits>> {
    let mut out = Vec::with_capacity(all.len());
    for x in 0..all.len() {
        out.push(function(c, all, 1 << x));
    }
    out
}

/// The terms of b_j.
fn verdict<B: Copy>(hot: &[Value<B>], steps: &[Value<B>], ahead: usize, j: usize) -> Terms<B> {
    let (g, mut terms) = (hot.len(), Terms::new());
    for i in 1..g - ahead {
        terms.add(hot[(j + g - i) % g], steps[i - 1]);
    }
    for i in 0..ahead + 1 {
        terms.add(hot[(j + i) % g], Value::Fixed(true));
    }
    terms
}

/// The factors of the verdict bits alone: whether the cell is x, for each x, and whether the high part of the coin
/// reaches 1, 2 and more, to before cells - ahead.
pub fn factors<C: Gates>(
    c: &mut C,
    top: &Table,
    ahead: usize,
    cell: &[C::Bits],
    (index, fair): (&[C::Bits], &[C::Bits]),
) -> [Vec<Value<C::Bits>>; 2] {
    let g = top.cells.len();
    let terms = alias(c, top, &least(g, g - ahead), index, fair);
    let steps = ends(c, terms);
    let all = products(c, cell);
    [cells(c, &all), steps]
}

/// The verdict bits b_j, from the bits of the cell and the bits that draw the high part of the coin.
pub fn verdicts<C: Gates>(
    c: &mut C,
    top: &Table,
    ahead: usize,
    cell: &[C::Bits],
    (index, fair): (&[C::Bits], &[C::Bits]),
) -> Vec<C::Bits> {
    let g = top.cells.len();
    let terms = alias(c, top, &least(g, g - ahead), index, fair);
    let steps = ends(c, terms);
    let all = products(c, cell);
    let (hot, mut out) = (cells(c, &all), Vec::new());
    for j in 0..g {
        let (products, linear) = verdict(&hot, &steps, ahead, j).form(c, None);
        out.push(c.last(products, linear));
    }
    out
}

#[cfg(test)]
mod tests;
