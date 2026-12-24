//! The link between the plane block's bits and the prime fields: rows, roots, generators, product trees and table rounds.
//!
//! It follows moraine-flat.md, section 5, steps 6 to 9, and section 7, steps 5 to 9.
//! Slot j and coefficient u split into a row and an entry. The prover sends each row's sums over entries as integers.
//! A product tree over the bits shows these sums in the exponents of random elements of E.
//! The registered form builds a wider tree from the same parts (moraine-flat-registered.md, section 3, steps 9 to 12).
use crate::Check;
use crate::Refusal;
use crate::Res;
use crate::e::E;
use crate::e::inverses;
use crate::e::mle;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::joined;
use crate::need;
use crate::pins::Pin;
use crate::planes;
use crate::planes::Part;
use crate::run::Runner;
use crate::transcript::Map;
use crate::transcript::Reader;
use alloc::vec::Vec;
use tree::eq_rounds;

#[cfg(feature = "vector")]
pub mod bases;
#[cfg(not(feature = "gf192"))]
mod held;
#[cfg(not(feature = "gf192"))]
pub use held::*;
#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
pub mod tree;

#[cfg(not(feature = "vector"))]
use plain as kernels;
#[cfg(feature = "vector")]
use quick as kernels;

pub use kernels::Generators;

/// Words of a row: the coordinates of its sum over F, then those over F'.
pub const ROW_WORDS: usize = fq::DEGREE + fp::DEGREE;
/// The most bits from 64 on that a row's sum over F' may have.
pub const HIGH_BITS: usize = 18;
/// Bits that number the 16-word blocks of the plane block.
pub const LOG_BLOCKS: usize = planes::LOG_WORDS - 4;

/// The link's sizes: 2^n slots, 2^r rows, and the slots in use, signers first and then error slots.
/// The link needs 4 <= r <= n + 4 and 1 <= slots <= 2^n.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// Bits of a slot's number.
    pub n: usize,
    /// Bits of a row's number.
    pub r: usize,
    /// The slots in use.
    pub slots: usize,
}
impl Shape {
    /// The shape of a parameter set with the given slots in use.
    pub fn new(pin: &Pin, slots: usize) -> Self {
        Self { n: pin.n, r: pin.row_bits, slots }
    }
    /// Slot bits in the row, jr in the specification.
    pub const fn low(&self) -> usize {
        self.r - 4
    }
    /// Slot bits in the entry, hb in the specification.
    pub const fn high(&self) -> usize {
        self.n - self.low()
    }
    /// Groups that hold a slot in use. Each has 16 entries, and the entries of other groups have no weight.
    pub const fn groups(&self) -> usize {
        self.slots.div_ceil(1 << self.low())
    }
    /// Bits of a word's place in a row's tree: the group, then the block.
    pub const fn log_words(&self) -> usize {
        self.high() + LOG_BLOCKS
    }
}
/// A point over a prime field: n slot coordinates and eight coefficient coordinates, lowest bit first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point<T> {
    /// The slot coordinates.
    pub slot: Vec<T>,
    /// The coefficient coordinates.
    pub coefficient: Vec<T>,
}
impl<T: Copy> Point<T> {
    /// The entry's point: the four low coefficient bits, then the slot bits above those of the row.
    fn entry(&self, shape: Shape) -> Vec<T> {
        joined(&self.coefficient[..4], &self.slot[shape.low()..])
    }
}
/// A claim on bits: value is the sum over slot j, word w and bit b of eq(slot, j) eq(word, w) eq(bit, b) times that bit.
/// Link 0 is this claim on the plane block. The registered form also makes two on C2, with its entries as slots.
/// One covers all words of an entry, and one the last word, which carries the records.
#[derive(Clone, Debug)]
pub struct BitClaim {
    /// The slot point.
    pub slot: Vec<E>,
    /// The word point.
    pub word: Vec<E>,
    /// The bit point.
    pub bit: Vec<E>,
    /// The claimed value.
    pub value: E,
}
impl BitClaim {
    /// Link 0, from Bottom's points over the tree's rows and the plane block's words.
    pub fn new(shape: Shape, row: &[E], word: &[E], bit: Vec<E>, value: E) -> Self {
        let high = shape.high();
        Self { slot: joined(&row[4..], &word[..high]), word: joined(&row[..4], &word[high..]), bit, value }
    }
}
/// What the table rounds leave: value is the product of the two leaf tables' extensions at the point.
/// Its coordinates are the plane within a block (2), the entry, the block and, in the registered form, the node and side.
/// The coordinates below the node read otherwise on the sides of C2. On side 1 they are the bit in a word (6),
/// the entry in the node (4), the word of an entry (3) and one more.
/// On side 2 they are the bit in a word (6), the word of the record (4) and four more.
#[derive(Clone, Debug)]
pub struct LeafClaim {
    /// The generators that the leaves raise.
    pub generators: Generators,
    /// The point of the claim.
    pub point: Vec<E>,
    /// The claimed value.
    pub value: E,
    /// The map under which the value is claimed.
    pub map: Option<Map>,
}
/// The element of F whose coordinates are a row's first words, reduced.
fn ring_of(row: &[u64; ROW_WORDS]) -> F {
    let mut x = [0; fq::DEGREE];
    for t in 0..fq::DEGREE {
        x[t] = (row[t] % u64::from(fq::Q)) as u32
    }
    F(x)
}
/// The element of F' whose coordinates are a row's last words, reduced.
fn digest_of(row: &[u64; ROW_WORDS]) -> Fp {
    let mut x = [0; fp::DEGREE];
    for t in 0..fp::DEGREE {
        x[t] = row[fq::DEGREE + t] % fp::P
    }
    Fp(x)
}
/// The sum of the rows over F, each weighted by eq at the row point, which has a coordinate for each bit of a row.
pub fn ring_rows(rows: &[[u64; ROW_WORDS]], point: &[F]) -> F {
    let weights = fq::eq_table(point);
    let mut sum = F::ZERO;
    for y in 0..rows.len() {
        sum = sum + weights[y] * ring_of(&rows[y])
    }
    sum
}
/// The same sum over F'.
pub fn digest_rows(rows: &[[u64; ROW_WORDS]], point: &[Fp]) -> Fp {
    let weights = fp::eq_table(point);
    let mut sum = Fp::ZERO;
    for y in 0..rows.len() {
        sum = sum + weights[y] * digest_of(&rows[y])
    }
    sum
}
/// The row of `width` words from `at` on, filled with zeros.
fn row_at(words: &[u64], at: usize, width: usize) -> [u64; ROW_WORDS] {
    let mut row = [0; ROW_WORDS];
    for t in 0..width {
        row[t] = words[at + t]
    }
    row
}
/// Cuts the words into `count` rows of `width` words.
fn rows_of(words: &[u64], count: usize, width: usize) -> Vec<[u64; ROW_WORDS]> {
    let mut rows = Vec::with_capacity(count);
    for y in 0..count {
        rows.push(row_at(words, width * y, width))
    }
    rows
}
/// Reads the first `width` words of each of 2^r rows. The other words are zero.
fn read_short_rows(tr: &mut Reader, r: usize, width: usize) -> Res<Vec<[u64; ROW_WORDS]>> {
    let words = tr.words(width << r)?;
    Ok(rows_of(words, 1 << r, width))
}
/// Reads a word for each coordinate of each of 2^r rows.
pub fn read_rows(tr: &mut Reader, r: usize) -> Res<Vec<[u64; ROW_WORDS]>> {
    read_short_rows(tr, r, ROW_WORDS)
}
/// The factors 1 + a + b of two points of one length.
fn factors(first: &[E], second: &[E]) -> Vec<E> {
    let mut factors = Vec::with_capacity(first.len());
    for k in 0..first.len() {
        factors.push((first[k] + second[k]).plus_one())
    }
    factors
}
/// The point of the coordinates a b / (1 + a + b), from the inverses of the factors.
fn merged(first: &[E], second: &[E], inverses: &[E]) -> Vec<E> {
    let mut point = Vec::with_capacity(inverses.len());
    for k in 0..inverses.len() {
        point.push(inverses[k] * first[k] * second[k])
    }
    point
}
/// On the cube, eq(a, x) eq(b, x) = (1 + a + b) eq(c, x) in each coordinate, with c = a b / (1 + a + b).
/// Returns the point c and the value divided by the product of the factors 1 + a + b. A zero factor is refused.
/// The points have one length.
pub fn merge(first: &[E], second: &[E], value: E) -> Res<(Vec<E>, E)> {
    match inverses(&factors(first, second)) {
        Some(inverses) => Ok((merged(first, second, &inverses), value * tree::product(&inverses))),
        None => Err(Refusal(Check::Pole)),
    }
}
/// The table rounds of step 9. The first take Bottom's claim to one value of the leaves.
/// With a digest, the second split that value into the two tables H1 and H2.
pub(crate) fn table(tr: &mut Reader, c: tree::Leaves, digested: bool) -> Res<(Vec<E>, E, Option<Map>)> {
    let (mut point, claim) = leaf_rounds(tr, c)?;
    // With one factor the claim is already on its extension.
    if !digested {
        return Ok((point, claim, None));
    }
    let map = tr.draw_map();
    let mut claim = map.of(claim);
    eq_rounds::<2>(tr, &mut point, &mut claim)?;
    Ok((point, claim, Some(map)))
}
/// The first table rounds, which take Bottom's claim to one value of the leaves.
/// That value is the extension, at the returned point, of the table that holds the two tables' products.
pub(crate) fn leaf_rounds(tr: &mut Reader, c: tree::Leaves) -> Res<(Vec<E>, E)> {
    let (mut point, claim) = merge(&c.first, &c.second, c.value)?;
    let map = tr.draw_map();
    let mut claim = map.of(claim);
    eq_rounds::<4>(tr, &mut point, &mut claim)?;
    let x: [E; 4] = tr.read_whole()?;
    let w = c.weight;
    let low = (w[0] * x[0]).plus_one() * (w[1] * x[1]).plus_one();
    let high = (w[2] * x[2]).plus_one() * (w[3] * x[3]).plus_one();
    need(map.of(low * high) == claim, Check::FourLeaves)?;
    let join = tr.draw_es(2);
    let claim = mle(&x, &join);
    Ok((joined(&join, &point), claim))
}
/// Draws the first `count` generators. Nothing reads the others, and 1 stands in their places.
fn draw_generators(tr: &mut Reader, count: usize) -> [E; ROW_WORDS] {
    let mut eta = [E::ONE; ROW_WORDS];
    for t in 0..count {
        eta[t] = tr.draw_whole()
    }
    eta
}
/// Grinds, then draws the generators and the row point tau. With no digest only the generators over F are drawn.
pub(crate) fn draw_roots(
    tr: &mut Reader,
    r: usize,
    grind: u32,
    digested: bool,
    run: &impl Runner,
) -> Res<(Generators, Vec<E>)> {
    tr.grind(grind)?;
    let eta = draw_generators(tr, if digested { ROW_WORDS } else { fq::DEGREE });
    let row = tr.draw_es(r);
    Ok((Generators::of(&eta, digested, run), row))
}
/// Dense and Bottom, from a claim on the level `height` above the nibbles.
pub(crate) fn trees(tr: &mut Reader, height: usize, roots: tree::Level) -> Res<(tree::Bits, tree::Leaves)> {
    let nibbles = tree::dense(tr, height, roots)?;
    tree::bot(tr, nibbles)
}
/// One field's share of a side's leaves: its parts, each segment's weight, and the point that weighs the entries.
pub struct Share<T> {
    /// The planes with a part in this field.
    pub parts: Vec<Part>,
    /// Each segment's weight ws_m.
    pub weights: Vec<T>,
    /// The point that weighs the entries.
    pub entry: Vec<T>,
}
impl<T: Copy> Share<T> {
    /// The share of the plane block's planes.
    pub fn of_planes(parts: Vec<Part>, shape: Shape, point: &Point<T>, weights: &[T]) -> Self {
        Self { parts, weights: weights.to_vec(), entry: point.entry(shape) }
    }
}
/// One side's leaves at a point: the coordinates for a plane and for an entry, and the entries in use, eight at a time.
pub struct Side {
    /// The coordinates that name a plane.
    pub plane: Vec<E>,
    /// The coordinates that name an entry.
    pub entry: Vec<E>,
    /// The entries in use, counted in eights.
    pub vectors: usize,
    /// The share over F.
    pub ring: Share<F>,
    /// The share over F'.
    pub digest: Share<Fp>,
}
/// Tells whether each part's segment is among the first `weights`.
fn weighed(parts: &[Part], weights: usize) -> bool {
    let mut all = true;
    for i in 0..parts.len() {
        if parts[i].segment >= weights {
            all = false
        }
    }
    all
}
impl Side {
    /// The plane block's side at the point of a claim on the leaves.
    pub fn of_block(shape: Shape, point: &[E], ring: Share<F>, digest: Share<Fp>) -> Self {
        let block = 6 + shape.high();
        Self {
            plane: joined(&point[..2], &point[block..block + LOG_BLOCKS]),
            entry: point[2..block].to_vec(),
            vectors: 2 * shape.groups(),
            ring,
            digest,
        }
    }
    /// For each field, the sum over its leaves of their weights times 1 + leaf.
    pub fn sums(&self, run: &impl Runner, generators: &Generators) -> Res<[E; 2]> {
        // A part without a weight would count as a leaf of 1.
        let ring = weighed(&self.ring.parts, self.ring.weights.len());
        need(ring && weighed(&self.digest.parts, self.digest.weights.len()), Check::Unweighed)?;
        kernels::sums(self, run, generators)
    }
}

#[cfg(all(test, feature = "vector"))]
mod tests;
