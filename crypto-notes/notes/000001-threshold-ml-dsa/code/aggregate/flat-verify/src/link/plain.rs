//! The link's roots and leaves, one element at a time, with a table of powers for each byte of an exponent.
use super::HIGH_BITS;
use super::ROW_WORDS;
use super::Share;
use super::Side;
use crate::Res;
use crate::e::Acc;
use crate::e::E;
use crate::e::eq_table;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::planes::Part;
use crate::run::Runner;
use alloc::vec::Vec;

/// The bytes of an exponent that a table serves: eight of a word, and three above it.
const WINDOWS: usize = 11;
const _: () = assert!(64 + HIGH_BITS <= 8 * WINDOWS);

/// The generators eta of both fields, with their powers ready for use.
#[derive(Clone, Debug)]
pub struct Generators {
    /// One generator for each word of a row.
    pub eta: [E; ROW_WORDS],
    /// Entry 256 w + v of table t is eta_t to the power v 256^w. With no digest, only the generators over F have one.
    tables: Vec<Vec<E>>,
}
/// Appends the powers of g below 256, and returns g^256.
fn window(table: &mut Vec<E>, g: E) -> E {
    let mut power = E::ONE;
    for _ in 0..256usize {
        table.push(power);
        power *= g
    }
    power
}
/// The table of one generator.
fn table(eta: E) -> Vec<E> {
    let mut table = Vec::with_capacity(256 * WINDOWS);
    let mut g = eta;
    for _ in 0..WINDOWS {
        g = window(&mut table, g)
    }
    table
}
/// Multiplies x by the table's generator to the power e 256^first, where e counts with its low `bytes` bytes.
fn times_power(mut x: E, table: &[E], first: usize, e: u64, bytes: usize) -> E {
    for w in 0..bytes {
        x *= table[256 * (first + w) + (e >> (8 * w) & 255) as usize]
    }
    x
}
impl Generators {
    /// The generators with their powers. With no digest, only those over F are read.
    pub fn of(eta: &[E; ROW_WORDS], digested: bool, run: &impl Runner) -> Self {
        let count = if digested { ROW_WORDS } else { fq::DEGREE };
        Self { eta: *eta, tables: spread!(run, count, |t| table(eta[t])) }
    }
    /// The product of the generators to the powers of a row's words.
    fn low(&self, row: &[u64; ROW_WORDS]) -> E {
        let mut x = E::ONE;
        for t in 0..self.tables.len() {
            x = times_power(x, &self.tables[t], 0, row[t], 8)
        }
        x
    }
    /// Multiplies x by the generators over F' to the powers 2^64 `above[t]`.
    fn high(&self, mut x: E, above: &[u64; fp::DEGREE]) -> E {
        for t in fq::DEGREE..self.tables.len() {
            x = times_power(x, &self.tables[t], 8, above[t - fq::DEGREE], WINDOWS - 8)
        }
        x
    }
    fn root(&self, rows: &[[u64; ROW_WORDS]], above: &[[u64; fp::DEGREE]], y: usize) -> E {
        let low = self.low(&rows[y]);
        if y < above.len() { self.high(low, &above[y]) } else { low }
    }
    /// The root of each row: the product of the generators to the powers of its words.
    /// Row y's sums over F' take the bits `above[y]` from bit 64 on, and rows past the end of `above` take none.
    /// A value of `above` has at most `HIGH_BITS` bits, which the registered form checks on its parameters.
    pub fn roots(&self, rows: &[[u64; ROW_WORDS]], above: &[[u64; fp::DEGREE]], run: &impl Runner) -> Vec<E> {
        spread!(run, rows.len(), |y| self.root(rows, above, y))
    }
    /// The product of the generators over F to the powers of f's coordinates, which have 23 bits.
    fn ring_base(&self, f: F) -> E {
        let mut x = E::ONE;
        for t in 0..fq::DEGREE {
            x = times_power(x, &self.tables[t], 0, u64::from(f.0[t]), 3)
        }
        x
    }
    /// The product of the generators over F' to the powers of f's coordinates, which have 41 bits.
    fn digest_base(&self, f: Fp) -> E {
        let mut x = E::ONE;
        for t in 0..fp::DEGREE {
            x = times_power(x, &self.tables[fq::DEGREE + t], 0, f.0[t], 6)
        }
        x
    }
    /// The bases G_m(x) of a segment of this weight, for the first `count` entries.
    fn ring_bases(&self, weight: F, entries: &[F], count: usize) -> Vec<E> {
        let mut bases = Vec::with_capacity(count);
        for x in 0..count {
            bases.push(self.ring_base(weight * entries[x]))
        }
        bases
    }
    /// The bases G'_g(x) of a digit of this weight, for the first `count` entries.
    fn digest_bases(&self, weight: Fp, entries: &[Fp], count: usize) -> Vec<E> {
        let mut bases = Vec::with_capacity(count);
        for x in 0..count {
            bases.push(self.digest_base(weight * entries[x]))
        }
        bases
    }
}
/// The parts that serve segment m.
fn parts_of(parts: &[Part], m: usize) -> Vec<Part> {
    let mut own = Vec::new();
    for i in 0..parts.len() {
        if parts[i].segment == m {
            own.push(parts[i])
        }
    }
    own
}
/// The bits that are set in the weight of some part.
fn weight_bits(parts: &[Part]) -> u32 {
    let mut bits = 0;
    for i in 0..parts.len() {
        bits |= parts[i].weight
    }
    bits
}
/// Entry b is base^(2^b), up to the highest set bit of `bits`.
fn squares(base: E, bits: u32) -> [E; 32] {
    let mut squares = [E::ONE; 32];
    let mut x = base;
    for b in 0..32 {
        if bits >> b != 0 {
            squares[b] = x;
            x = x.sq()
        }
    }
    squares
}
/// The base to the power `weight`, from its squares.
fn power(squares: &[E; 32], weight: u32) -> E {
    let (mut x, mut first) = (E::ONE, true);
    for b in 0..32 {
        if weight >> b & 1 == 1 {
            x = if first { squares[b] } else { x * squares[b] };
            first = false
        }
    }
    x
}
/// The sum over the parts of the plane's weight times 1 + leaf, at one entry.
fn leaves(squares: &[E; 32], parts: &[Part], planes: &[E]) -> E {
    let mut sum = Acc::default();
    for i in 0..parts.len() {
        sum.add_prod(planes[parts[i].plane], power(squares, parts[i].weight).plus_one())
    }
    sum.reduce()
}
/// The sum over one segment's leaves of their weights times 1 + leaf.
fn segment(bases: &[E], parts: &[Part], planes: &[E], entries: &[E]) -> E {
    let bits = weight_bits(parts);
    let mut sum = Acc::default();
    for x in 0..bases.len() {
        sum.add_prod(entries[x], leaves(&squares(bases[x], bits), parts, planes))
    }
    sum.reduce()
}
/// The tables of eq at the point of the leaves, and the count of entries in use.
struct Weights {
    planes: Vec<E>,
    entries: Vec<E>,
    count: usize,
}
fn ring_segment(g: &Generators, share: &Share<F>, entries: &[F], w: &Weights, m: usize) -> E {
    let parts = parts_of(&share.parts, m);
    if parts.is_empty() {
        return E::ZERO;
    }
    segment(&g.ring_bases(share.weights[m], entries, w.count), &parts, &w.planes, &w.entries)
}
fn digest_segment(g: &Generators, share: &Share<Fp>, entries: &[Fp], w: &Weights, m: usize) -> E {
    let parts = parts_of(&share.parts, m);
    if parts.is_empty() {
        return E::ZERO;
    }
    segment(&g.digest_bases(share.weights[m], entries, w.count), &parts, &w.planes, &w.entries)
}
fn total(values: &[E]) -> E {
    let mut sum = E::ZERO;
    for i in 0..values.len() {
        sum += values[i]
    }
    sum
}
fn ring_sum(run: &impl Runner, g: &Generators, share: &Share<F>, w: &Weights) -> E {
    let entries = fq::eq_table(&share.entry);
    total(&spread!(run, share.weights.len(), |m| ring_segment(g, share, &entries, w, m)))
}
fn digest_sum(run: &impl Runner, g: &Generators, share: &Share<Fp>, w: &Weights) -> E {
    let entries = fp::eq_table(&share.entry);
    total(&spread!(run, share.weights.len(), |m| digest_segment(g, share, &entries, w, m)))
}
/// For each field, the sum over its leaves of their weights times 1 + leaf. Each part's segment has a weight.
pub fn sums(side: &Side, run: &impl Runner, generators: &Generators) -> Res<[E; 2]> {
    let w =
        Weights { planes: eq_table(&side.plane), entries: eq_table(&side.entry), count: 8 * side.vectors };
    Ok([ring_sum(run, generators, &side.ring, &w), digest_sum(run, generators, &side.digest, &w)])
}
