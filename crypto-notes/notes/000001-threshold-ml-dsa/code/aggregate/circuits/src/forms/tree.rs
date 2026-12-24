//! Tree aggregates (moraine-tree.md): a wrap turns one inner proof into a middle proof with two tuples, of
//! which it fills the first; a join adds two middle proofs tuple by tuple, over disjoint indices in each
//! tuple; and an outer proof takes one, two or four middle proofs, which may overlap. This module holds the
//! statements, the three circuits and the builders of the middle system and the outer systems.

pub use crate::forms::common::Class;
pub use crate::forms::common::ParamSet;
use crate::forms::common::*;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::systems;
use crate::forms::systems::OUTER_CODE;
use crate::forms::systems::SYS_OUTER;
use crate::lattice::inner::digest;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Shape;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::field::kmul;
use crate::outer::fold::AccProver;
use crate::outer::fold::no_proof;
use crate::outer::hash::SALT_WORDS;
use crate::outer::hash::Salt;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::layout::Stack;
use crate::outer::params::Params;
use crate::outer::place::Memo;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::List;
use crate::outer::system::Proof;
use crate::outer::system::System;
use crate::outer::system::Type;

pub mod rules;
#[cfg(test)]
mod tests;
use rules::*;

/// The version byte of the form.
pub const VERSION: u64 = 0x6f;
/// The table of the join in the middle system.
pub const JOIN_CODE: usize = 0;
/// The table of the wrap in the middle system.
pub const WRAP_CODE: usize = 1;
/// The field of a system's label that names the middle system.
const SYS_MIDDLE: u64 = 0;
/// The accumulator's words in a statement, element after element.
pub fn acc_words(f: &Format, stmt: &[u64]) -> Vec<u64> {
    (0..=f.acc_vars).flat_map(|i| stmt[Format::acc_word(i)..][..ED].to_vec()).collect()
}
/// Lays the accumulator's words out in a statement.
pub fn put_acc(f: &Format, stmt: &mut [u64], w: &[u64]) {
    for i in 0..=f.acc_vars {
        stmt[Format::acc_word(i)..][..ED].copy_from_slice(&w[ED * i..][..ED])
    }
}
/// The most inner proofs that a tuple counts. Up to this count and MOST_INDICES the digest sum still decodes
/// (moraine-tree.md).
pub const MOST_PROOFS: u64 = 64;
/// The most signers that a tuple counts.
pub const MOST_INDICES: u64 = 6_048;

/// The width of Y1. The widths of the three integers hold the sum of MOST_PROOFS inner proofs.
pub(crate) const Y1_BITS: usize = 18;
/// The width of Y2.
pub(crate) const Y2_BITS: usize = 26;
/// The width of Y4.
pub(crate) const Y4_BITS: usize = 26;
/// The columns of Y1 and of Y2, four for each part of c1. A word holds one bit of 64 coefficients, and a column
/// is the words of one integer, lowest bit first.
pub(crate) const C1_COLUMNS: usize = 4 * digest::SPARE;
/// The columns of Y4, four for each part of c2.
pub(crate) const C2_COLUMNS: usize = 4 * digest::DIGITS;
/// The words of a digest sum.
pub const SUM_WORDS: usize = (Y1_BITS + Y2_BITS) * C1_COLUMNS + Y4_BITS * C2_COLUMNS;
/// One of the three integers of a digest sum: its first word, its bits and its columns.
#[derive(Clone, Copy, Debug)]
pub struct Integer {
    /// The place of its first word in the digest sum.
    first: usize,
    /// The width in bits.
    pub bits: usize,
    /// The count of columns.
    pub columns: usize,
}
/// The integer Y1 of c1. The three integers stand in this order in a digest sum.
pub(crate) const Y1: Integer = Integer { first: 0, bits: Y1_BITS, columns: C1_COLUMNS };
/// The integer Y2 of c1.
pub(crate) const Y2: Integer = Integer { first: Y1_BITS * C1_COLUMNS, bits: Y2_BITS, columns: C1_COLUMNS };
/// The integer Y4 of c2.
pub(crate) const Y4: Integer =
    Integer { first: (Y1_BITS + Y2_BITS) * C1_COLUMNS, bits: Y4_BITS, columns: C2_COLUMNS };
impl Integer {
    /// The place in the digest sum of one bit of one column.
    pub const fn at(&self, bit: usize, column: usize) -> usize {
        self.first + bit * self.columns + column
    }
}
/// The weight of bit 19 of a shifted coefficient Z = z + 524,091.
const TOP_WEIGHT: u64 = crate::lattice::set::Z_TOP as u64;
/// Y1 drops the eight low bits of Z(1), so bit 19 weighs this much in it. The rest counts among the
/// remainders.
const TOP_WEIGHT_Y1: u64 = TOP_WEIGHT >> 8;

/// The two tuples of a middle proof.
pub const TUPLES: usize = 2;
/// The places of a tuple's words, from the payload's first word: its bitmap, the counts of inner proofs and
/// of indices, and its digest sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tuple {
    /// The bitmap over all indices.
    pub bitmap: usize,
    /// The count nl of inner proofs.
    pub proofs: usize,
    /// The count ns of signers.
    pub indices: usize,
    /// The first word of the digest sum.
    pub sum: usize,
}

/// The classes of the form (moraine-tree.md, section 1).
pub const CLASSES: [Class; 3] = [Class { lc: 8, ln: 8 }, Class { lc: 10, ln: 10 }, Class { lc: 14, ln: 10 }];
impl Class {
    /// The place in a middle payload of tuple 0's count of inner proofs.
    pub const fn proofs(&self) -> usize {
        self.bitmap() + LANES
    }
    /// The place of tuple 0's count of signers.
    pub const fn indices(&self) -> usize {
        self.proofs() + 1
    }
    /// The place of tuple 0's digest sum.
    pub const fn sum(&self) -> usize {
        self.proofs() + 2
    }
    /// The places of tuple r. Tuple 1 follows tuple 0's digest sum.
    pub const fn tuple(&self, r: usize) -> Tuple {
        let bitmap = if r == 0 { 0 } else { self.sum() + SUM_WORDS };
        let proofs = if r == 0 { self.proofs() } else { bitmap + self.bitmap() };
        Tuple { bitmap, proofs, indices: proofs + 1, sum: proofs + 2 }
    }
    /// The place in an outer payload of the middle system's key.
    pub(crate) const fn lower_key(&self) -> usize {
        self.bitmap() + LANES
    }
    /// The last word of an outer payload, which bounds its children's levels.
    pub const fn bound(&self) -> usize {
        self.lower_key() + HW
    }
    /// The format of a middle statement: the accumulator over the middle stack, then both tuples.
    pub fn middle_format(&self, st: &Stack) -> Format {
        Format { acc_vars: st.vars(), payload: self.tuple(TUPLES - 1).sum + SUM_WORDS }
    }
    /// The format of an outer statement: the accumulator, which is a point of the middle system's stack, then
    /// the bitmap, words(M'), the middle system's key and the bound.
    pub(crate) fn outer_format(&self, st: &Stack) -> Format {
        Format { acc_vars: st.vars(), payload: self.bound() + 1 }
    }
    /// The first word of the middle system's key.
    pub fn label(&self) -> u64 {
        VERSION | (self.lc as u64) << 8 | (self.ln as u64) << 16 | SYS_MIDDLE << 24
    }
}
const _: () = assert!(Format::MSG + SALT_WORDS == Format::ACC, "the salt fills the words before acc");
/// The bound 64 + 2 dp for a tree with dp middle proofs on its longest path.
pub const fn bound(depth: u8) -> u64 {
    64 + 2 * depth as u64
}

/// One outer system: a class, the count k of children and a parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// The class of the lists that the system serves.
    pub class: Class,
    /// The count of middle proofs, 1, 2 or 4.
    pub k: usize,
    /// The parameter set.
    pub param_set: ParamSet,
}
/// The counts of children of an outer proof.
pub const CHILDREN: [usize; 3] = [1, 2, 4];
/// The outer systems of a class, by rising k, with the two parameter sets of a circuit side by side.
pub fn forms(class: Class) -> impl Iterator<Item = Form> {
    CHILDREN
        .into_iter()
        .flat_map(move |k| [ParamSet::Small, ParamSet::Fast].map(|param_set| Form { class, k, param_set }))
}
impl Form {
    /// The system byte 8 lc + 93 + 4 log2 k + 2 f (moraine-tree.md, section 1): the aggregate's first byte,
    /// and the class of each call of the outer transcript.
    pub fn byte(&self) -> u8 {
        assert!((6..=14).contains(&self.class.lc) && CHILDREN.contains(&self.k));
        (8 * self.class.lc) as u8 + 93 + 4 * self.k.ilog2() as u8 + 2 * self.param_set as u8
    }
    /// The first word of the system's key.
    pub fn label(&self) -> u64 {
        self.class.label() | SYS_OUTER << 24 | u64::from(self.byte()) << 48
    }
}

/// A column of ripple adders, one AND a bit. The last output is the carry out.
fn ripple<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> Vec<C::V> {
    let mut carry = c.zero();
    let mut out = Vec::with_capacity(a.len() + 1);
    for (x, y) in a.iter().zip(b) {
        let [sum, _, both] = c.and_wires(&c.add(x, &carry), &c.add(y, &carry));
        out.push(c.add(&sum, y));
        carry = c.sum(&[both, sum, x.clone()]);
    }
    out.push(carry);
    out
}
/// The integer with these bits, where the last bit has this weight and the others are binary.
fn weighted<C: Ctx>(c: &mut C, bits: &[C::V], weight: u64) -> Vec<C::V> {
    let (top, low) = bits.split_last().expect("a bit");
    let term: Vec<C::V> =
        (0..low.len()).map(|e| if weight >> e & 1 == 1 { top.clone() } else { c.zero() }).collect();
    ripple(c, low, &term)
}
/// x + y as integers of 64 bits, which refuses a carry out, so that the sum is exact. The hint holds the
/// carry out of each bit, and with its top bit zero, twice it is a shift that gives the carry into each bit.
fn add<C: Ctx>(c: &mut C, x: &C::V, y: &C::V, rule: &'static str) -> C::V {
    let (xv, yv) = (c.valk(x), c.valk(y));
    let (sum, over) = xv.overflowing_add(yv);
    add_with(c, x, y, (xv ^ yv ^ sum) >> 1 | u64::from(over) << 63, rule)
}
/// add, with the carries as the prover gives them.
fn add_with<C: Ctx>(c: &mut C, x: &C::V, y: &C::V, carries: u64, rule: &'static str) -> C::V {
    let out = c.hint_k_as(carries, "carries");
    let into = c.scale(&out, E::from_k(2));
    assert_masked(c, &out, 1 << 63, 0, rule);
    let both = c.and(&c.add(x, &into), &c.add(y, &into));
    c.assert_eq_k(&both, &c.add(&out, &into), rule);
    c.sum(&[x.clone(), y.clone(), into])
}
/// Requires low <= high as integers, by a gap that adds up to high.
fn at_most<C: Ctx>(c: &mut C, low: &C::V, high: &C::V, rule: &'static str) {
    let honest = c.valk(high).wrapping_sub(c.valk(low));
    let gap = c.hint_k_as(honest, "gap");
    let sum = add(c, low, &gap, rule);
    c.assert_eq_k(&sum, high, rule)
}
/// The salt words that a middle statement holds. Missing words read as zero.
pub fn salt_in(stmt: &[u64]) -> Salt {
    core::array::from_fn(|i| stmt.get(Format::MSG + i).copied().unwrap_or(0))
}

/// The digest sum of one inner proof, from its digest words. Bit 4 i + p of word w of a block is plane p of
/// coefficient 16 w + i. A word of one plane takes it from four words by a mask each, and a power of X moves
/// the masked bits to 4 i + q for word q. The move is an exact shift, since no masked bit passes either end
/// of the word.
fn digest_of_inner<C: Ctx>(c: &mut C, digest_words: &[C::V]) -> Vec<(Integer, usize, Vec<C::V>)> {
    let power =
        |q: usize, p: usize| if q >= p { E::from_k(1 << (q - p)) } else { E::from_k(1 << (p - q)).inv() };
    let planes = |c: &mut C, start: usize, blocks: usize, column: usize| -> Vec<C::V> {
        (0..4 * blocks)
            .map(|plane| {
                let (at, p) = (start + 16 * (plane / 4) + 4 * column, plane % 4);
                let mask = c.ck(0x1111_1111_1111_1111 << p);
                let parts: Vec<C::V> = (0..4)
                    .map(|q| {
                        let kept = c.and(&digest_words[at + q], &mask);
                        c.scale(&kept, power(q, p))
                    })
                    .collect();
                c.sum(&parts)
            })
            .collect()
    };
    let (blocks_1, blocks_2) = (digest::BLOCKS_1.len(), digest::BLOCKS_2.len());
    assert_eq!((digest::BLOCKS_1, digest::BLOCKS_2, digest_words.len()), (7..15, 20..25, digest::WORDS));
    // A part of c1 shows bits 8 to 19 of Z(1), then Z(2), and a part of c2 shows Z(4).
    let c1 = c.par_each("tree digest c1", C1_COLUMNS, |c, j| {
        let x = planes(c, 16 * blocks_1 * (j / 4), blocks_1, j % 4);
        (weighted(c, &x[..12], TOP_WEIGHT_Y1), weighted(c, &x[12..], TOP_WEIGHT))
    });
    let c2 = c.par_each("tree digest c2", C2_COLUMNS, |c, j| {
        let x = planes(c, 16 * (blocks_1 * digest::SPARE + blocks_2 * (j / 4)), blocks_2, j % 4);
        weighted(c, &x, TOP_WEIGHT)
    });
    let c1 = c1.into_iter().enumerate().flat_map(|(j, (y1, y2))| [(Y1, j, y1), (Y2, j, y2)]);
    c1.chain(c2.into_iter().enumerate().map(|(j, y4)| (Y4, j, y4))).collect()
}

/// The wrap (moraine-tree.md): the shard's descriptor climbed to top along its digits, the inner
/// verifier on the statement's words(M') and salt, the bitmap at the shard's place, the digest sum and the
/// counts of tuple 0, a zero tuple 1, and one fold of the five claims.
#[allow(clippy::too_many_arguments)]
pub fn wrap<C: Ctx>(
    c: &mut C,
    class: Class,
    b: &StackedInner,
    key: &Digest,
    salt: &Salt,
    inner: &InnerWitness,
    acc: impl AccProver,
) {
    let at = class.middle_format(&b.st).payload_at();
    let (zero, one) = (c.zero(), c.one());
    let level = constant_level(c, WRAP_LEVEL);
    let key: Vec<C::V> = stated_key(c, key);
    let stated = stated_salt(c, salt);
    c.set_salt(stated);
    // The inner verifier reads the statement's own words(M').
    let lanes: Vec<C::V> =
        (0..LANES).map(|i| c.stmt_word(at + class.bitmap() + i, word(&inner.lanes, i))).collect();
    let (com, root) = hashed_descriptor(c, b, &inner.com);
    let shard: Vec<C::V> =
        (0..class.height()).map(|l| c.hint_k_as((inner.shard >> l & 1) as u64, "shard digit")).collect();
    // One bit of the shard's number names, at each level, the child that must be the digest from below.
    c.assert_bits(&shard);
    let sides: Vec<[C::V; 2]> = shard.iter().map(|s| [c.add(s, &one), s.clone()]).collect();
    let root = climbed(c, inner, &sides, root);
    for (i, x) in root.iter().enumerate() {
        claim_k(c, Format::ROOT + i, x)
    }
    let words = class.bitmap() >> class.height();
    let bits: Vec<C::V> = (0..words).map(|i| c.hint_k_as(word(&inner.bits, i), "bitmap word")).collect();
    let (claims, digest_words, count) = b.verify_one_message(c, &lanes, &com, &bits, &inner.proof);
    // The bitmap stands at the shard's place, and each other word is zero.
    c.each("wrap bitmap", 1 << class.height(), |c, u| {
        let own = sides
            .iter()
            .enumerate()
            .map(|(l, side)| side[u >> l & 1].clone())
            .reduce(|x, y| c.mul_kk(&x, &y));
        for (i, x) in bits.iter().enumerate() {
            let v = own.as_ref().map_or(x.clone(), |s| c.mul_kk(s, x));
            claim_k(c, at + u * words + i, &v)
        }
    });
    // The digest sum, with zeros above an inner proof's own bits.
    let columns = digest_of_inner(c, &digest_words);
    c.each("wrap digest sum", columns.len(), |c, j| {
        let (y, column, v) = &columns[j];
        for e in 0..y.bits {
            claim_k(c, at + class.sum() + y.at(e, *column), v.get(e).unwrap_or(&zero))
        }
    });
    // One inner proof, and its signers: the verifier's count less the spare slots, and at least one.
    claim_k(c, at + class.proofs(), &one);
    let set: u64 = inner.bits.iter().take(words).map(|x| u64::from(x.count_ones())).sum();
    let indices = c.stmt_word(at + class.indices(), set);
    let all = add(c, &indices, &c.ck(digest::SPARE as u64), "wrap signers");
    c.assert_eq_k(&all, &count, "statement");
    at_most(c, &one, &indices, "wrap not empty");
    // The second tuple is empty.
    let (from, to) = (at + class.tuple(1).bitmap, at + class.tuple(1).sum + SUM_WORDS);
    c.each("wrap empty tuple", (to - from).div_ceil(ED), |c, i| {
        for place in from + ED * i..to.min(from + ED * (i + 1)) {
            claim_k(c, place, &zero)
        }
    });
    fold_claims(&b.st, c, ToFold { level, key, claims }, acc);
}

/// The statements of all children of a join or an outer proof. The ties below take this value and no slice,
/// so that a call cannot leave a child out unseen.
struct Children<'a, V>(&'a [&'a [V]]);
/// The statement's n words from to on are the first child's from from on, and each other child holds the
/// same.
fn copied<C: Ctx>(
    c: &mut C,
    rules: [&'static str; 2],
    (from, to): (usize, usize),
    n: usize,
    all: &Children<C::V>,
) {
    let x = all.0;
    c.each(rules[0], n, |c, j| {
        claim_k(c, to + j, &x[0][from + j]);
        for kid in &x[1..] {
            c.assert_eq_k(&x[0][from + j], &kid[from + j], rules[1])
        }
    });
}
/// Each child's words from the place from on equal these wires.
fn held<C: Ctx>(c: &mut C, rule: &'static str, from: usize, want: &[C::V], all: &Children<C::V>) {
    let x = all.0;
    c.each(rule, x.len(), |c, j| {
        for (i, w) in want.iter().enumerate() {
            c.assert_eq_k(&x[j][from + i], w, rule)
        }
    });
}

/// The join's order: one word sw that is 0 or 1. The same word orders each pair of words of the second
/// child's two tuples, so a tuple moves whole.
struct Order<V> {
    sw: V,
}
impl<V: Clone> Order<V> {
    fn new<C: Ctx<V = V>>(c: &mut C, swap: bool) -> Self {
        let sw = c.hint_k_as(u64::from(swap), "order");
        c.assert_bits(core::slice::from_ref(&sw));
        Self { sw }
    }
    /// The words for output tuples 0 and 1 from the words y of the second child's two tuples at one place.
    /// With d = sw (y0 + y1) they are y0 + d and y1 + d, so one product serves both.
    fn of<C: Ctx<V = V>>(&self, c: &mut C, y: [&V; TUPLES]) -> [V; TUPLES] {
        let both = c.add(y[0], y[1]);
        let moved = c.hint_k_as(kmul(c.valk(&self.sw), c.valk(&both)), "moved word");
        c.assert_mul(&self.sw, &both, &moved, "join order");
        y.map(|w| c.add(w, &moved))
    }
}

/// The rules of a join on its children's statements. Output tuple r adds the first child's tuple r and the
/// second child's tuple r, or its other tuple if swap is set. It returns the output level, which the prover
/// chooses; an honest prover takes two above the higher child's.
pub(crate) fn join_rules<C: Ctx>(
    c: &mut C,
    class: Class,
    f: &Format,
    salt: &[C::V],
    x: [&[C::V]; 2],
    swap: bool,
) -> C::V {
    let honest = c.valk(&x[0][Format::LEVEL]).max(c.valk(&x[1][Format::LEVEL])).wrapping_add(2);
    let level = c.stmt_word(Format::LEVEL, honest);
    assert_masked(c, &level, MIDDLE_MASK, WRAP_LEVEL, "join level");
    for kid in x {
        assert_masked(c, &kid[Format::LEVEL], MIDDLE_MASK, WRAP_LEVEL, "join child level");
        assert_lt16(c, &kid[Format::LEVEL], &level);
    }
    // The key, top, the salt and words(M') are the children's.
    let (at, lanes) = (f.payload_at(), f.payload_at() + class.bitmap());
    let (header, all) = (["join header copy", "join header same"], &Children(&x));
    copied(c, header, (Format::KEY, Format::KEY), Format::MSG - Format::KEY, all);
    held(c, "join header salt", Format::MSG, salt, all);
    copied(c, ["join header message copy", "join header message same"], (lanes, lanes), LANES, all);
    let (order, tuples, words) = (Order::new(c, swap), [class.tuple(0), class.tuple(1)], class.bitmap());
    // The bitmaps that a tuple adds are disjoint, so their sum is their union.
    c.each("join bitmap", words, |c, j| {
        let places = tuples.map(|b| at + b.bitmap + j);
        for (place, b) in places.iter().zip(order.of(c, places.map(|p| &x[1][p]))) {
            let a = &x[0][*place];
            #[cfg(feature = "cheat")]
            if crate::cheat::left_out(crate::cheat::Rule::Disjoint) {
                let sum = c.add(a, &b);
                claim_k(c, *place, &sum);
                continue;
            }
            let both = c.and(a, &b);
            c.assert_eq_k(&both, &c.zero(), "join disjoint");
            let union = c.add(a, &b);
            claim_k(c, *place, &union);
        }
    });
    // The counts with their caps, then the digest sums, which carry out of no top bit.
    let proofs = [["join proofs", "join most proofs"], ["join proofs 1", "join most proofs 1"]];
    let indices = [["join indices", "join most indices"], ["join indices 1", "join most indices 1"]];
    for (places, most, rules) in [
        (tuples.map(|b| at + b.proofs), MOST_PROOFS, proofs),
        (tuples.map(|b| at + b.indices), MOST_INDICES, indices),
    ] {
        let second = order.of(c, places.map(|p| &x[1][p]));
        for ((place, y), [sum, cap]) in places.into_iter().zip(second).zip(rules) {
            let count = add(c, &x[0][place], &y, sum);
            at_most(c, &count, &c.ck(most), cap);
            claim_k(c, place, &count);
        }
    }
    let firsts = tuples.map(|b| at + b.sum);
    let columns: Vec<_> =
        [Y1, Y2, Y4].into_iter().flat_map(|y| (0..y.columns).map(move |j| (y, j))).collect();
    let sums = c.par_each("join digest sum", columns.len(), |c, j| {
        let (y, column) = columns[j];
        let places: Vec<usize> = (0..y.bits).map(|e| y.at(e, column)).collect();
        let second: Vec<_> = places.iter().map(|&p| order.of(c, firsts.map(|s| &x[1][s + p]))).collect();
        [0, 1].map(|r| {
            let a: Vec<_> = places.iter().map(|p| x[0][firsts[r] + p].clone()).collect();
            let b: Vec<_> = second.iter().map(|w| w[r].clone()).collect();
            let sum = ripple(c, &a, &b);
            c.assert_eq_k(&sum[y.bits], &c.zero(), "join digest sum carry");
            sum
        })
    });
    c.each("join digest sum out", columns.len(), |c, j| {
        let (y, column) = columns[j];
        for (first, sum) in firsts.iter().zip(&sums[j]) {
            for (e, v) in sum[..y.bits].iter().enumerate() {
                claim_k(c, first + y.at(e, column), v)
            }
        }
    });
    level
}
/// The join: two children of the middle format, each a join or a wrap by one free bit of its table, the
/// join's rules, and one fold of their four claims.
pub fn join<C: Ctx>(
    st: &Stack,
    m: &Kind,
    c: &mut C,
    class: Class,
    kids: [&Proof; 2],
    swap: bool,
    acc: impl AccProver,
) {
    let salt = stated_salt(c, &salt_in(&kids[0].stmt));
    c.set_salt(salt.clone());
    let checks = verify_children(st, m, 1, JOIN_CODE, c, &kids);
    let level = join_rules(c, class, &m.fmt, &salt, [&checks[0].stmt, &checks[1].stmt], swap);
    let (key, claims) =
        (checks[0].stmt[Format::KEY..Format::ROOT].to_vec(), child_claims(c, &m.fmt, &checks));
    fold_claims(st, c, ToFold { level, key, claims }, acc);
}

/// The rules of an outer proof on its children's statements, which have the format f: each child is a wrap or
/// a join with a level under the bound, holds the middle system's key and the statement's top, salt and
/// words(M'), and the statement's bitmap is the union of both tuples of all children.
pub(crate) fn outer_rules<C: Ctx>(
    c: &mut C,
    class: Class,
    f: &Format,
    salt: &[C::V],
    depth: u8,
    x: &[&[C::V]],
) {
    let at = f.payload_at();
    let bound = c.stmt_word(at + class.bound(), bound(depth));
    let above = c.add(&bound, &c.one());
    // The bound is even and a level is odd, so a level under the bound plus one is under the bound.
    c.each("outer levels", x.len(), |c, j| {
        assert_masked(c, &x[j][Format::LEVEL], MIDDLE_MASK, WRAP_LEVEL, "outer child level");
        assert_lt16(c, &x[j][Format::LEVEL], &above);
    });
    let (lanes, all) = (at + class.bitmap(), &Children(x));
    copied(
        c,
        ["outer child key copy", "outer child key same"],
        (Format::KEY, at + class.lower_key()),
        HW,
        all,
    );
    copied(c, ["outer child root copy", "outer child root same"], (Format::ROOT, Format::ROOT), HW, all);
    held(c, "outer child salt", Format::MSG, salt, all);
    copied(c, ["outer child message copy", "outer child message same"], (lanes, lanes), LANES, all);
    c.each("outer bitmap", class.bitmap(), |c, j| {
        let mut words = x.iter().flat_map(|kid| (0..TUPLES).map(|r| &kid[at + class.tuple(r).bitmap + j]));
        let first = words.next().expect("a child").clone();
        let union = words.fold(first, |v, w| or(c, &v, w));
        claim_k(c, at + j, &union);
    });
}
/// The outer circuit over children of the middle format on the middle stack st: the outer rules, then one
/// fold of all claims on that stack under the outer system's own key and the middle system's.
#[allow(clippy::too_many_arguments)]
pub fn circuit<C: Ctx>(
    st: &Stack,
    m: &Kind,
    c: &mut C,
    class: Class,
    key: &Digest,
    depth: u8,
    kids: &[&Proof],
    acc: impl AccProver,
) {
    let level = constant_level(c, OUTER_LEVEL);
    let mut key: Vec<C::V> = stated_key(c, key);
    let salt = stated_salt(c, &salt_in(&kids[0].stmt));
    c.set_salt(salt.clone());
    let checks = verify_children(st, m, 1, JOIN_CODE, c, kids);
    // The claims lie on the middle system's tables, which this key names.
    key.extend_from_slice(&checks[0].stmt[Format::KEY..Format::ROOT]);
    let x: Vec<&[C::V]> = checks.iter().map(|k| &k.stmt[..]).collect();
    outer_rules(c, class, &m.fmt, &salt, depth, &x);
    let claims = child_claims(c, &m.fmt, &checks);
    fold_claims(st, c, ToFold { level, key, claims }, acc);
}

/// The recording of the wrap from a blank witness.
pub fn record_wrap(class: Class, base: &StackedInner) -> Shape {
    let mut s = Shape::new();
    wrap(&mut s, class, base, &[0; HW], &Salt::default(), &InnerWitness::default(), no_proof);
    s
}
/// The recording of the join from blank children.
pub fn record_join(class: Class, st: &Stack, m: &Kind) -> Shape {
    let (mut s, none) = (Shape::new(), Proof::default());
    join(st, m, &mut s, class, [&none, &none], false, no_proof);
    s
}
/// The recording of the outer circuit over k blank children.
pub fn record_outer(class: Class, st: &Stack, m: &Kind, k: usize) -> Shape {
    let (mut s, none) = (Shape::new(), Proof::default());
    circuit(st, m, &mut s, class, &[0; HW], 0, &vec![&none; k], no_proof);
    s
}

/// The middle system of a class: the join at table 0 and the wrap at table 1 in one shape, and the inner
/// proof's tables.
pub struct Middle {
    /// The system.
    pub sys: System,
    /// The inner proof, with its tables on the middle stack.
    pub base: StackedInner,
    /// The class.
    pub class: Class,
}
impl Middle {
    /// The middle system of a listed class at these parameters, the join and the wrap placed in the shape m
    /// on the stack st. It refuses a shape whose least line of round errors misses the inner target, and
    /// checks the counts of claims and of children.
    pub fn new(class: Class, st: Stack, m: Params, list: List) -> Result<Self, String> {
        if !CLASSES.contains(&class) {
            return Err("the class is not listed".into());
        }
        let base = systems::base(InnerSystem::registered(class.ln).for_version(VERSION), st)?;
        let m = systems::shape(m, false, class.middle_format(&st), &st)?;
        // One memo, in this order, so that equal code in the join and the wrap gets equal templates.
        let mut memo = Memo::default();
        let j = systems::placed(record_join(class, &st, &m), &m, &mut memo)?;
        let l = systems::placed(record_wrap(class, &base), &m, &mut memo)?;
        let types = vec![Type::Circuit(j, 0), Type::Circuit(l, 0)];
        let sys = systems::system(vec![m], types, &base, class.label(), list)?;
        systems::counts(&sys, &[(JOIN_CODE, 4, 2), (WRAP_CODE, 5, 0)])?;
        Ok(Self { sys, base, class })
    }
    /// The middle shape, the one kind of both circuits.
    pub fn m(&self) -> &Kind {
        &self.sys.kinds[0]
    }
}

/// The system of an outer proof: its circuit alone, at table 0 in the outer format. Its children, its fold
/// and the accumulator lie on the middle system.
pub struct TreeOuter {
    /// The system, keyed under the form's own parameter set.
    pub sys: System,
    /// The form of the system's own parameter set.
    pub form: Form,
    /// The kind and the key of the other parameter set, once added. The matrices read neither.
    other: Option<(Kind, Digest)>,
}
/// Why no outer system of this form has these parameters: they must be in the outer format of the form's
/// system byte.
fn refusal(form: Form, r: &Params) -> Option<&'static str> {
    if r.frame().map(|f| f.class) != Some(form.byte()) {
        Some("not the outer format of the form's system byte")
    } else {
        None
    }
}
impl TreeOuter {
    /// The outer system of a form at these parameters over the middle system lower, its circuit placed on the
    /// stack st. It checks the fold's count of claims and of children.
    pub fn new(form: Form, lower: &Middle, st: Stack, r: Params, list: List) -> Result<Self, String> {
        if form.class != lower.class {
            return Err("the middle system is of another class".into());
        }
        if let Some(why) = refusal(form, &r) {
            return Err(why.into());
        }
        let (low, m) = (&lower.sys.st, lower.m());
        let k = systems::shape(r, true, form.class.outer_format(low), &st)?;
        let placed = systems::placed(record_outer(form.class, low, m, form.k), &k, &mut Memo::default())?;
        let sys = System::new_keyed_over(
            st,
            vec![k],
            vec![Type::Circuit(placed, 0)],
            form.label(),
            list,
            &lower.sys,
        )?;
        systems::counts(&sys, &[(OUTER_CODE, 2 * form.k, form.k)])?;
        Ok(Self { sys, form, other: None })
    }
    /// Adds the other parameter set, which new would build from these parameters.
    pub fn add_set(&mut self, param_set: ParamSet, r: Params) -> Result<(), String> {
        let form = Form { param_set, ..self.form };
        if let Some(why) = refusal(form, &r) {
            return Err(why.into());
        }
        let kind = systems::other_set(&self.sys, param_set == self.form.param_set, r)?;
        let key = self.sys.key_under(core::slice::from_ref(&kind), form.label());
        self.other = Some((kind, key));
        Ok(())
    }
    /// The form, kind and key of a parameter set, if the system holds it.
    pub fn at(&self, param_set: ParamSet) -> Option<(Form, &Kind, &Digest)> {
        if param_set == self.form.param_set {
            return Some((self.form, &self.sys.kinds[0], &self.sys.key));
        }
        self.other.as_ref().map(|(kind, key)| (Form { param_set, ..self.form }, kind, key))
    }
}
