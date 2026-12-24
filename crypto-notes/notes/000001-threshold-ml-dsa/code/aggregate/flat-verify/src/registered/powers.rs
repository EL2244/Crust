//! The tree of powers of the registered form, which proves side 1's term `Bs` of the table's end.
//! The bases of C2's entries and records have public exponents, so the prover sends the values `ya`, a twist
//! sumcheck takes them to one base at one place, and a product tree over the exponents' bits proves that base.
//! The verifier forms the exponents from the points of step 8 and evaluates the leaves' table itself.
//! It follows moraine-flat-registered.md, section 3, step 12, with "Bases of a place", "The twist" and
//! "The tree of powers".
use super::DIGEST_BITS;
use super::RING_BITS;
use super::link::LOG_NODE_ENTRIES;
use super::link::Tree;
use super::rounds::Weights;
use crate::Check;
use crate::Res;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_at;
use crate::e::eq_eval;
use crate::e::eq_table;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::joined;
use crate::link;
use crate::link::ROW_WORDS;
use crate::link::tree;
use crate::need_equal;
use crate::rounds::plains;
use crate::run::Runner;
use crate::transcript::Reader;
use alloc::vec::Vec;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
#[cfg(not(feature = "vector"))]
use plain::part_sums;
#[cfg(feature = "vector")]
use quick::part_sums;

/// The count of values `ya`, one for each power `2^a` with `a` below 23.
pub const POWERS: usize = RING_BITS;
/// The bases at a place: one for each coordinate over F and one for each piece of a coordinate over F'.
pub const BASES: usize = fq::DEGREE + fp::DEGREE * DIGITS;
/// The bits of a base's number.
pub const LOG_BASES: usize = 5;
/// The blocks of exponents at a place: one over F and one for each piece over F'.
pub const BLOCKS: usize = 4;
/// The bits of a word's number within a block's integer.
pub const LOG_BLOCK_WORDS: usize = 2;
/// The height of Dense on the tree of powers: the binary levels from a base's node down to the nibbles.
pub const HEIGHT: usize = LOG_BLOCK_WORDS + 4;
/// The bits of a bit's number within a block's integer.
pub const LOG_BLOCK_BITS: usize = LOG_BLOCK_WORDS + 6;
/// The bits of a leaf's number: its bit within a block's integer, then its base.
pub const LOG_LEAVES: usize = LOG_BLOCK_BITS + LOG_BASES;
/// The bits of a piece of a coordinate over F'.
pub const DIGIT_BITS: usize = 14;
/// The pieces of a coordinate over F'.
pub const DIGITS: usize = DIGEST_BITS.div_ceil(DIGIT_BITS);
const _: () = assert!(fq::Q >> (RING_BITS - 1) == 1 && fp::P >> (DIGEST_BITS - 1) == 1);
/// The first bit of an entry's fields over F'.
pub const DIGEST_AT: usize = fq::DEGREE * RING_BITS;
// The text gives 24 bases, for F and F' of degrees 9 and 5, and each block must fit its four words.
const _: () = assert!(BASES == 24 && BASES <= 1 << LOG_BASES);
const _: () = assert!(
    fq::DEGREE * RING_BITS <= 64 << LOG_BLOCK_WORDS && fp::DEGREE * DIGEST_BITS <= 64 << LOG_BLOCK_WORDS
);

/// The shape of one base of a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Base {
    /// The block of exponents that the base reads.
    pub block: usize,
    /// The coordinate `v` that the base serves, counted within F or within F'.
    pub field: usize,
    /// The offset `og` of the field's first value `eta`.
    pub first: usize,
    /// The degree `dg` of the field.
    pub degree: usize,
    /// The width `wg` of a coordinate, in bits.
    pub width: usize,
    /// The first bit `k(g, 0)` of an entry or record that takes a power of this base.
    pub at: usize,
    /// How many bits of an entry or record take a power of this base.
    pub bits: usize,
}
/// The shape of base `g`, for `g` below 24.
pub const fn base(g: usize) -> Base {
    if g < fq::DEGREE {
        return Base {
            block: 0,
            field: g,
            first: 0,
            degree: fq::DEGREE,
            width: RING_BITS,
            at: RING_BITS * g,
            bits: RING_BITS,
        };
    }
    let (field, digit) = ((g - fq::DEGREE) / DIGITS, (g - fq::DEGREE) % DIGITS);
    let bits = DIGEST_BITS - DIGIT_BITS * digit;
    Base {
        block: 1 + digit,
        field,
        first: fq::DEGREE,
        degree: fp::DEGREE,
        width: DIGEST_BITS,
        at: DIGEST_AT + DIGEST_BITS * field + DIGIT_BITS * digit,
        bits: if bits < DIGIT_BITS { bits } else { DIGIT_BITS },
    }
}
/// Returns `k(g, a)`, the bit of an entry or record that takes base `g` to the power `2^a`, where it is defined.
pub const fn bit(g: usize, a: usize) -> Option<usize> {
    let b = base(g);
    if a < b.bits { Some(b.at + a) } else { None }
}
/// Returns the index of the value `eta` that coordinate `u` of base `g`'s block raises, and whether it is squared.
pub const fn generator(g: usize, u: usize) -> (usize, bool) {
    let b = base(g);
    if u + b.field < b.degree {
        (b.first + u + b.field, false)
    } else {
        (b.first + u + b.field - b.degree, true)
    }
}

/// What the rounds of the tree of powers leave; `side_one` checks them and reads no transcript.
#[derive(Clone, Debug)]
pub struct Rounds {
    /// The prover's values `ya_0` to `ya_22`.
    pub ya: [E; POWERS],
    /// The coin `lt` that combines the values `ya`.
    pub batch: E,
    /// The twist's point `tx` on a place, of `e + 1` coordinates.
    pub place: Vec<E>,
    /// The twist's point `tg` on a base.
    pub base: Vec<E>,
    /// The claim that the twist's rounds leave.
    pub twisted: E,
    /// The value `vb` of the bases' table at the twist's point.
    pub value: E,
    /// The bit claim of Bottom on the bits of the exponents.
    pub bits: tree::Bits,
    /// The point and claim on the leaves `Hp` after the table rounds.
    pub leaves: (Vec<E>, E),
}
/// Returns `sum_a lt^a ya_a`, by Horner's rule.
fn batched(ya: &[E; POWERS], batch: E) -> E {
    let mut sum = E::ZERO;
    for j in 0..POWERS {
        sum = sum * batch + ya[POWERS - 1 - j]
    }
    sum
}
/// Reads the values `ya`, the twist's rounds, Dense and Bottom on the tree of powers, and its table rounds.
pub fn read(tr: &mut Reader, tree: Tree) -> Res<Rounds> {
    let ya: [E; POWERS] = tr.read_es()?;
    let batch = tr.draw_e();
    let mut twisted = batched(&ya, batch);
    let places = tree.log_places() + 1;
    let point = plains(tr, places + LOG_BASES, &mut twisted)?;
    let (place, base) = (point[..places].to_vec(), point[places..].to_vec());
    let value = tr.read_e()?;
    let level = tree::Level { row: place.clone(), position: base.clone(), value };
    let nibbles = tree::dense(tr, HEIGHT, level)?;
    let (bits, leaves) = tree::bot(tr, nibbles)?;
    // The table rounds end at the draw of nu: the leaves carry no second factor, and the verifier evaluates Hp itself.
    let leaves = link::leaf_rounds(tr, leaves)?;
    Ok(Rounds { ya, batch, place, base, twisted, value, bits, leaves })
}

/// Checks the twist's end and both ends of the tree of powers, then returns side 1's term `Bs = sum_a frob^a(ya_a)`.
/// `point` is the main table's point, and `ring` and `digest` are the points `xz` and `yz` of step 8.
#[expect(
    clippy::too_many_arguments,
    reason = "each field brings a point, and the claims are checked beside them"
)]
pub fn side_one(
    run: &impl Runner,
    tree: Tree,
    rounds: &Rounds,
    point: &[E],
    eta: &[E; ROW_WORDS],
    ring: &[F],
    digest: &[Fp],
    weights: &Weights,
) -> Res<E> {
    let weight = twist_weight(tree, point, &rounds.place, &rounds.base, rounds.batch);
    need_equal(rounds.twisted, weight * rounds.value.plus_one(), Check::TwistEnd)?;
    let bits = bit_sum(run, tree, &rounds.bits, ring, digest, weights);
    need_equal(rounds.bits.value, bits, Check::ExponentBits)?;
    need_equal(rounds.leaves.1, leaf_table(eta, &rounds.leaves.0), Check::ExponentLeaves)?;
    Ok(frobenius_sum(&rounds.ya))
}
/// Returns `sum_a ya_a^(2^a)`, by Horner's rule with squarings.
pub fn frobenius_sum(ya: &[E; POWERS]) -> E {
    let mut sum = E::ZERO;
    for j in 0..POWERS {
        sum = sum.sq() + ya[POWERS - 1 - j]
    }
    sum
}
/// The points of step 12 that weigh side 1's terms.
pub struct Points {
    /// The point `pkf` on an entry's bits.
    pub entry_bits: Vec<E>,
    /// The point `pvf` on C2's entries.
    pub entries: Vec<E>,
    /// The point `pkr` on a record's bits.
    pub record_bits: Vec<E>,
    /// The point `pvr` on the records.
    pub records: Vec<E>,
    /// The weight `cR` of word 7 of an entry, which holds the records.
    pub last: E,
}
impl Points {
    /// Splits the main table's point: six coordinates of a bit, eight of a word within a node, `hx` of the node, two of
    /// the side. On side 1, word `c` of entry `i` lies at `i + 16 c`.
    pub fn new(tree: Tree, point: &[E]) -> Self {
        let node = &point[14..14 + tree.log_nodes()];
        Self {
            entry_bits: joined(&point[..6], &point[10..13]),
            entries: joined(&point[6..10], node),
            record_bits: point[..10].to_vec(),
            records: node.to_vec(),
            last: point[10] * point[11] * point[12],
        }
    }
}
/// Squares each coordinate.
fn square_each(point: &mut [E]) {
    for k in 0..point.len() {
        point[k] = point[k].sq()
    }
}
/// Returns `sum_g bases[g] bits[k(g, a)]`, over the bases that have a power `2^a`.
fn at_power(bases: &[E], bits: &[E], a: usize) -> E {
    let mut sum = E::ZERO;
    for g in 0..BASES {
        if let Some(k) = bit(g, a) {
            sum += bases[g] * bits[k]
        }
    }
    sum
}
/// The bracket of `Mw~` summed over the bases, at the power `2^a` and with no root taken.
/// `bits` holds the tables of eq at `pkf` and at `pkr`.
fn twist_term(tree: Tree, p: &Points, bits: &(Vec<E>, Vec<E>), x: &[E], at: &[E], a: usize) -> E {
    let (e, hx, bases) = (tree.log_places(), tree.log_nodes(), eq_table(at));
    let entries = x[e].plus_one() * at_power(&bases, &bits.0, a) * eq_eval(&p.entries, &x[..e]);
    let record = x[e] * eq_at(&x[hx..e], 0) * p.last;
    entries + record * at_power(&bases, &bits.1, a) * eq_eval(&p.records, &x[..hx])
}
/// Returns `Mw~(tx, tg)` of step 12 at the twist's point `place` and `base`, with `batch` as `lt`.
///
/// Each term `a` is `sqrt^a` of the same term with `lt`, `tx` and `tg` raised by `frob^a`, since `frob` fixes 1.
/// The sum of `sqrt^a(Z_a)` is `sqrt^22` of the sum of `frob^(22 - a)(Z_a)`, which Horner's rule gives by squarings.
pub fn twist_weight(tree: Tree, point: &[E], place: &[E], base: &[E], batch: E) -> E {
    let p = Points::new(tree, point);
    let bits = (eq_table(&p.entry_bits), eq_table(&p.record_bits));
    let (mut lt, mut x, mut at) = (batch, place.to_vec(), base.to_vec());
    let mut total = E::ZERO;
    for a in 0..POWERS {
        total = total.sq() + lt.pow(a as u64) * twist_term(tree, &p, &bits, &x, &at, a);
        lt = lt.sq();
        square_each(&mut x);
        square_each(&mut at)
    }
    total.frob(E::BITS - (POWERS - 1))
}
/// Returns `x^(2^a) + 1` for `a` from 0 to 41.
fn raised(x: E) -> Vec<E> {
    let (mut out, mut power) = (Vec::new(), x);
    for _ in 0..DIGEST_BITS + 1 {
        out.push(power.plus_one());
        power = power.sq()
    }
    out
}
/// The lists of `raised`, one for each value `eta`.
fn raised_each(eta: &[E; ROW_WORDS]) -> Vec<Vec<E>> {
    let mut out = Vec::new();
    for t in 0..ROW_WORDS {
        out.push(raised(eta[t]))
    }
    out
}
/// Returns `sum_i low[i] (Hp(256 g + i) + 1)` over the 256 leaves of base `g`.
fn base_leaves(g: usize, low: &[E], raised: &[Vec<E>]) -> E {
    let (b, mut sum) = (base(g), E::ZERO);
    for u in 0..b.degree {
        let (s, twice) = generator(g, u);
        let (at, from) = (b.width * u, twice as usize);
        sum += dot(&low[at..at + b.width], &raised[s][from..from + b.width])
    }
    sum
}
/// Returns `1 + sum_i eq(point, i) (Hp(i) + 1)`, the leaves' table at the table rounds' point.
/// At `256 g + wg u + a` the leaf `Hp` is `zb_g(u)^(2^a)`, and it is 1 elsewhere.
pub fn leaf_table(eta: &[E; ROW_WORDS], point: &[E]) -> E {
    let (low, high) = (eq_table(&point[..LOG_BLOCK_BITS]), eq_table(&point[LOG_BLOCK_BITS..]));
    let (raised, mut total) = (raised_each(eta), E::ONE);
    for g in 0..BASES {
        total += high[g] * base_leaves(g, &low, &raised)
    }
    total
}
/// The weight of each block, which is the sum of the weights of the bases that read it.
fn block_weights(bases: &[E]) -> [E; BLOCKS] {
    let mut blocks = [E::ZERO; BLOCKS];
    for g in 0..BASES {
        blocks[base(g).block] += bases[g]
    }
    blocks
}
/// Returns `sum_b blocks[b] sum_i bits[i] sums[b][i]`.
fn weighed(blocks: &[E; BLOCKS], bits: &[E], sums: &[Vec<E>]) -> E {
    let mut total = E::ZERO;
    for b in 0..BLOCKS {
        total += dot(bits, &sums[b]) * blocks[b]
    }
    total
}
/// Returns Bottom's bit claim computed from the exponents: `sum eq(row, x) eq(word, j) eq(bit, l) bit_l(dataP[j][x])`.
/// Word `cj + 4 g` is word `cj` of base `g`'s block, so the bases of one block add their weights.
/// The places below `2^e` are C2's entries, and the next `2^hx` are the records.
pub fn bit_sum(
    run: &impl Runner,
    tree: Tree,
    c: &tree::Bits,
    ring: &[F],
    digest: &[Fp],
    weights: &Weights,
) -> E {
    let (e, hx, low) = (tree.log_places(), tree.log_nodes(), LOG_NODE_ENTRIES);
    let blocks = block_weights(&eq_table(&c.word[LOG_BLOCK_WORDS..]));
    let bits = eq_table(&joined(&c.bit, &c.word[..LOG_BLOCK_WORDS]));
    let entries = part_sums(run, &c.row[..e], &ring[..e], &digest[..e], weights.entries);
    let records = part_sums(run, &c.row[..hx], &ring[low..e], &digest[low..e], weights.records);
    let record = c.row[e] * eq_at(&c.row[hx..e], 0);
    c.row[e].plus_one() * weighed(&blocks, &bits, &entries) + record * weighed(&blocks, &bits, &records)
}

#[cfg(test)]
mod tests;
