//! The link of the registered form: moraine-flat-registered.md, section 3, steps 9 to 12.
//!
//! Node xh of row y serves row y0 = xh + 2^hx y of the plane block. Side 0 holds that row's words, side 1 the 16
//! entries of C2 from 16 y0 on, and side 2 the record of y0. Side 3 is empty. Sides 0 and 2 share one value,
//! which ties each record to its row of the plane block. The tree of powers in the module powers proves side 1's bases.
use super::DIGEST_BITS;
use super::LOG_ENTRY_WORDS;
use super::LOG_PLACES;
use super::RING_BITS;
use super::powers;
use super::powers::DIGEST_AT;
use super::powers::DIGIT_BITS;
use super::powers::DIGITS;
use super::records;
use super::rounds::Weights;
use crate::Check;
use crate::Res;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_at;
use crate::e::eq_table;
use crate::e::mle;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::joined;
use crate::link;
use crate::link::BitClaim;
use crate::link::Generators;
use crate::link::LeafClaim;
use crate::link::Point;
use crate::link::ROW_WORDS;
use crate::link::Shape;
use crate::link::Share;
use crate::link::Side;
use crate::link::digest_rows;
use crate::link::ring_rows;
use crate::link::tree;
use crate::need_equal;
use crate::pins::Form;
use crate::pins::REGISTERED;
use crate::pins::RegisteredPin;
use crate::planes;
use crate::run::Runner;
use crate::transcript::Reader;
use alloc::vec;
use alloc::vec::Vec;

/// Bits of a word's place in a node, which holds 256 words.
pub const LOG_NODE_WORDS: usize = 8;
/// Bits of an entry's place in a node: a node holds 16 entries of C2, as many as a record has words.
pub const LOG_NODE_ENTRIES: usize = 4;
const _: () = assert!(1 << LOG_NODE_ENTRIES == records::WORDS);
/// Bits of a side's number; a row has four sides.
pub const LOG_SIDES: usize = 2;
/// The first bit after an entry's fields, bit 412. A record's remainders end at the same bit.
pub const USED_BITS: usize = DIGEST_AT + fp::DEGREE * DIGEST_BITS;
const _: () = assert!(records::remainder(fq::DEGREE).at == DIGEST_AT);

/// The tree's sizes, from the class and the parameter set.
#[derive(Clone, Copy, Debug)]
pub struct Tree {
    /// The class has 2^n slots.
    pub n: usize,
    /// The tree has 2^r rows.
    pub r: usize,
    /// The bits of a row's sum over F'.
    pub top: usize,
    /// The slots in use, s'.
    pub slots: usize,
}
impl Tree {
    /// Takes the sizes of a registered parameter set and the count of slots in use.
    pub const fn new(pin: &RegisteredPin, slots: usize) -> Self {
        Self { n: pin.base.n, r: pin.base.row_bits, top: pin.top, slots }
    }
    /// Returns e, the bits of an entry's place in its row.
    pub const fn log_places(&self) -> usize {
        self.n + LOG_PLACES - self.r
    }
    /// Returns hx, the bits of a node's number.
    pub const fn log_nodes(&self) -> usize {
        self.log_places() - LOG_NODE_ENTRIES
    }
    /// Returns the bits of a word's place in a row: its place in the node, the node and the side.
    pub const fn log_words(&self) -> usize {
        LOG_NODE_WORDS + self.log_nodes() + LOG_SIDES
    }
    /// Returns the shape of the plane block, with one node for each of its rows y0.
    pub const fn block(&self) -> Shape {
        Shape { n: self.n, r: self.r + self.log_nodes(), slots: self.slots }
    }
    /// Returns the bits of a sum over F' from bit 64 on.
    pub const fn high_bits(&self) -> usize {
        self.top - 64
    }
    /// Returns the words that carry the high bits of all rows' sums over F'.
    pub const fn high_words(&self) -> usize {
        ((fp::DEGREE * self.high_bits()) << self.r).div_ceil(64)
    }
    /// Tells whether the kernels serve these sizes and the rows hold their sums whatever C2's bits are.
    pub const fn fits(&self) -> bool {
        if self.n < 2 || self.r < 3 || self.r > self.n + 1 || self.n > 16 {
            return false;
        }
        let high = link::HIGH_BITS;
        // A node adds the fields of 16 entries and of one record. Coordinate t of a row takes each field's exponent once
        // if the field is at most t, and twice past the wrap, so coordinate 0 takes 2 D - 1 of them.
        let fields = ((records::WORDS + 1) << self.log_nodes()) as u128;
        let digits = (DIGITS - 1) * ((1 << DIGIT_BITS) - 1) + (1 << (DIGEST_BITS % DIGIT_BITS)) - 1;
        let ring = ((2 * fq::DEGREE - 1) * ((1 << RING_BITS) - 1)) as u128 * fq::Q as u128;
        let digest = ((2 * fp::DEGREE - 1) * digits) as u128 * fp::P as u128;
        self.top > 64 && self.top <= 64 + high && fields * ring < 1 << 64 && fields * digest < 1 << self.top
    }
}
// Every registered parameter set fits.
const _: () = {
    let mut i = 0;
    while i < REGISTERED.len() {
        assert!(Tree::new(&REGISTERED[i], 1).fits());
        i += 1
    }
};
/// Returns the weights of the words that sides 0, 1 and 2 fill, at a point on a word's place in a row.
pub fn side_weights(word: &[E]) -> [E; 3] {
    let side = eq_table(&word[word.len() - LOG_SIDES..]);
    let entries = eq_at(&word[LOG_NODE_ENTRIES + LOG_ENTRY_WORDS..LOG_NODE_WORDS], 0);
    let records = eq_at(&word[LOG_NODE_ENTRIES..LOG_NODE_WORDS], 0);
    [side[0], side[1] * entries, side[2] * records]
}
/// Splits Bottom's bit claim into three, from its points on the rows and words of the tree (step 11).
///
/// They are link 0 on the plane block, the claim on all words of C2's entries, and the claim on their word 7.
pub fn claims(
    tree: Tree,
    row: &[E],
    word: &[E],
    bit: &[E],
    values: [E; 3],
) -> (BitClaim, BitClaim, BitClaim) {
    let served = joined(&word[LOG_NODE_WORDS..LOG_NODE_WORDS + tree.log_nodes()], row);
    let slot = joined(&word[..LOG_NODE_ENTRIES], &served);
    let all = word[LOG_NODE_ENTRIES..LOG_NODE_ENTRIES + LOG_ENTRY_WORDS].to_vec();
    let last = vec![E::ONE; LOG_ENTRY_WORDS];
    (
        BitClaim::new(tree.block(), &served, &word[..LOG_NODE_WORDS], bit.to_vec(), values[0]),
        BitClaim { slot: slot.clone(), word: all, bit: bit.to_vec(), value: values[1] },
        BitClaim { slot, word: last, bit: bit.to_vec(), value: values[2] },
    )
}
/// Puts x^(2^a) at bit a of the field.
fn put_squares(leaves: &mut [E], field: records::Field, x: E) {
    let mut power = x;
    for a in 0..field.bits {
        leaves[field.at + a] = power;
        power = power.sq()
    }
}
/// Returns side 2's leaves, one for each bit of a record.
///
/// Bit a of rm_t gives eta_t^(2^a), and bit a of qt_t gives eta_t^(md_t 2^a). All other bits give 1.
pub fn record_leaves(generators: &Generators) -> Vec<E> {
    let mut leaves = vec![E::ONE; 64 * records::WORDS];
    for t in 0..ROW_WORDS {
        let eta = generators.eta[t];
        put_squares(&mut leaves, records::remainder(t), eta);
        put_squares(&mut leaves, records::quotient(t), eta.pow(records::modulus(t)))
    }
    leaves
}
/// The points and weights that fix the leaves of side 0.
#[derive(Clone, Copy)]
pub struct Block<'a> {
    /// The point over F.
    pub ring: &'a Point<F>,
    /// The weights ws_m of the segments over F.
    pub ring_weights: &'a [F],
    /// The point over F'.
    pub digest: &'a Point<Fp>,
    /// The weights of the digits over F'.
    pub digit_weights: &'a [Fp],
    /// Places in a digit.
    pub digit_bits: usize,
}
impl Block<'_> {
    /// Returns the shares of the plane block's leaves over F and over F'.
    pub fn shares(self, tree: Tree) -> (Share<F>, Share<Fp>) {
        let ring = planes::registered_over_f();
        let digest = planes::digits(Form::Whole, self.digit_bits);
        (
            Share::of_planes(ring, tree.block(), self.ring, self.ring_weights),
            Share::of_planes(digest, tree.block(), self.digest, self.digit_weights),
        )
    }
}

/// What the rounds of steps 9 to 12 leave.
#[derive(Clone, Debug)]
pub struct Link {
    /// The sums of step 9's rows over F and over F', each weighted by eq at the high part of its field's point.
    pub fold_rows: (F, Fp),
    /// Link 0, the claim on the plane block.
    pub bits: BitClaim,
    /// The claim V_K on all words of C2's entries, from side 1. Its slot point is on an entry's number.
    pub entries: BitClaim,
    /// The claim V_P on word 7 of C2's entries, from side 2.
    pub records: BitClaim,
    /// Bottom's table claim, with its generators.
    pub leaves: LeafClaim,
    /// The rounds of the tree of powers, which follow the table rounds.
    pub powers: powers::Rounds,
}
/// Returns field i of 1 to 63 bits of the integer with these words. The field's first bit lies in the words.
fn field_at(words: &[u64], bits: usize, i: usize) -> u64 {
    let (word, shift) = (bits * i / 64, bits * i % 64);
    let next = if word + 1 < words.len() { words[word + 1] } else { 0 };
    ((words[word] as u128 | (next as u128) << 64) >> shift) as u64 & ((1 << bits) - 1)
}
/// Returns the five fields of row y.
fn high_row(words: &[u64], bits: usize, y: usize) -> [u64; fp::DEGREE] {
    let mut row = [0; fp::DEGREE];
    for t in 0..fp::DEGREE {
        row[t] = field_at(words, bits, fp::DEGREE * y + t)
    }
    row
}
/// Reads the bits from 64 on of each row's sums over F', which stand side by side in one integer.
fn read_high_bits(tr: &mut Reader, tree: Tree) -> Res<Vec<[u64; fp::DEGREE]>> {
    let (words, bits) = (tr.words(tree.high_words())?, tree.high_bits());
    let mut rows = Vec::new();
    for y in 0..1 << tree.r {
        rows.push(high_row(words, bits, y))
    }
    Ok(rows)
}
/// The rows' high bits as elements of F', weighted by eq at the point.
fn high_sum(high: &[[u64; fp::DEGREE]], point: &[Fp]) -> Fp {
    let (weights, mut sum) = (fp::eq_table(point), Fp::ZERO);
    for y in 0..high.len() {
        sum = sum + weights[y] * Fp::from_words(&high[y])
    }
    sum
}
/// Joins the four sides to a claim on the nodes of side 1.
///
/// One value stands for sides 0 and 2. It is read before the draw that joins the sides.
fn join_sides(tr: &mut Reader, nodes: tree::Level) -> Res<tree::Level> {
    let tied = tr.read_e()?;
    let side = tr.draw_es(LOG_SIDES);
    let value = mle(&[tied, nodes.value, tied, E::ONE], &side);
    Ok(tree::Level { row: nodes.row, position: joined(&nodes.position, &side), value })
}
/// Reads V_L, V_K and V_P, and tests them against Bottom's bit claim.
fn split(tr: &mut Reader, bits: &tree::Bits) -> Res<[E; 3]> {
    let values: [E; 3] = tr.read_es()?;
    need_equal(dot(&side_weights(&bits.word), &values), bits.value, Check::ThreeSides)?;
    Ok(values)
}
/// Reads the transcript from step 9 to the end of the tree of powers in step 12.
///
/// ring and digest are the points xz and yz of step 8, and grind is the count of bits that step 9 grinds.
pub fn rounds(
    tr: &mut Reader,
    tree: Tree,
    grind: u32,
    ring: &[F],
    digest: &[Fp],
    run: &impl Runner,
) -> Res<Link> {
    let low = link::read_rows(tr, tree.r)?;
    let high = read_high_bits(tr, tree)?;
    let (generators, row) = link::draw_roots(tr, tree.r, grind, true, run)?;
    let value = mle(&generators.roots(&low, &high, run), &row);
    let nodes = tree::dense(tr, tree.log_nodes(), tree::Level { value, row, position: Vec::new() })?;
    let nodes = join_sides(tr, nodes)?;
    let (bits, leaves) = link::trees(tr, LOG_NODE_WORDS + 4, nodes)?;
    let values = split(tr, &bits)?;
    let (point, value, map) = link::table(tr, leaves, true)?;
    let powers = powers::read(tr, tree)?;
    let (ring, digest) = (&ring[tree.log_places()..], &digest[tree.log_places()..]);
    // The high bits of a sum over F' start at bit 64.
    let high = high_sum(&high, digest).scale(fp::reduce(1 << 64));
    let (bits, entries, records) = claims(tree, &bits.row, &bits.word, &bits.bit, values);
    Ok(Link {
        fold_rows: (ring_rows(&low, ring), digest_rows(&low, digest) + high),
        bits,
        entries,
        records,
        leaves: LeafClaim { generators, point, value, map },
        powers,
    })
}
/// Returns A1 + 1, A2 + 1 and Bv of step 12: side 0's sums over both fields, and side 2's sum.
///
/// The leaves of sides 0 and 2 are the same in every node, so the node's coordinates drop from their sums.
pub fn alike(run: &impl Runner, tree: Tree, claim: &LeafClaim, block: Block) -> Res<[E; 3]> {
    let (ring, digest) = block.shares(tree);
    let side = Side::of_block(tree.block(), &claim.point, ring, digest);
    let leaves = record_leaves(&claim.generators);
    let records = mle(&leaves, &claim.point[..6 + LOG_NODE_ENTRIES]).plus_one();
    let [first, second] = side.sums(run, &claim.generators)?;
    Ok([first, second, records])
}
/// Returns the extensions H1~ and H2~ of the two leaf tables at the table claim's point, from the values of `alike`
/// and side 1's term Bs. The second table is 1 outside side 0.
pub fn leaf_values(point: &[E], alike: [E; 3], side_one: E) -> (E, E) {
    let sides = side_weights(&point[6..]);
    (dot(&sides, &[alike[0], side_one, alike[2]]).plus_one(), (sides[0] * alike[1]).plus_one())
}
/// Checks the table claim on the leaves, with side 1's term from the tree of powers (step 12). It reads no transcript.
///
/// ring and digest are the points of step 8, and weights are those of step 9.
#[expect(
    clippy::too_many_arguments,
    reason = "each field brings a point, and the claims are checked beside them"
)]
pub fn check_leaves(
    run: &impl Runner,
    tree: Tree,
    claim: &LeafClaim,
    block: Block,
    powers: &powers::Rounds,
    ring: &[F],
    digest: &[Fp],
    weights: &Weights,
) -> Res<()> {
    let (eta, point) = (&claim.generators.eta, &claim.point);
    let (alike, side_one) = both!(
        run,
        alike(run, tree, claim, block),
        powers::side_one(run, tree, powers, point, eta, ring, digest, weights)
    )?;
    let (a, b) = leaf_values(point, alike, side_one);
    need_equal(a * b, claim.value, Check::Leaves)
}
