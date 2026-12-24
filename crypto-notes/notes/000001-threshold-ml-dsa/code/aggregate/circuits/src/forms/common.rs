//! What the forms share: the header's salt and identifier, the parameter sets, a shard's descriptor and its
//! path in the tree of shards, the witness of one inner proof and its check outside a circuit, and the
//! statement words that every circuit names.

use crate::forms::inner;
use crate::forms::inner::wirings::StackedInner;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Native;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::fold;
use crate::outer::fold::AccProver;
use crate::outer::fold::Fixed;
use crate::outer::hash::In;
use crate::outer::hash::SALT_WORDS;
use crate::outer::hash::Salt;
use crate::outer::hash::dom;
use crate::outer::hash::hash_in;
use crate::outer::hash::hash_salted;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::layout::Stack;
use crate::outer::system::Claim;
use crate::outer::system::Format;

/// The count of words in words(M'), the message as the slot circuit reads it (moraine-two-layer.md, section
/// 4).
pub const LANES: usize = 27;
/// The count of the salt words sg_0 to sg_6 (moraine-two-layer.md, section 5).
pub(crate) const DRAWN_WORDS: usize = SALT_WORDS;
/// The salt words of a header, as drawn or hashed, before any bit is cleared.
pub type SaltWords = [u64; DRAWN_WORDS];
/// The salt of the inner hash from a header's salt words: the low five bits of word 5 are cleared, since a
/// transcript counts its buffers there (aggregate-proof-system.md, section 2).
pub fn salt_of(sigma: &SaltWords) -> Salt {
    crate::outer::hash::cleared(*sigma)
}
/// The count of words of a header's identifier id.
pub(crate) const ID_WORDS: usize = 8;
/// A header's identifier, which stands first in the first message of an outer proof.
pub type Id = [u64; ID_WORDS];
/// The two parameter sets of each outer circuit: one circuit, two lists of levels. The small set gives fewer
/// bytes, and the fast set proves in less time (moraine-two-layer.md, section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamSet {
    /// The set with the shorter proof.
    Small,
    /// The set with the faster prover.
    Fast,
}
/// The fixed coordinates of the accumulator (aggregate-proof-system.md, section 8): up to nu = 10 the inner
/// proof's tables have at most 19 column coordinates and 18 row coordinates, so each of their claims is
/// constant in the others, and the aggregate does not carry them. Forms with wider tables raise cols.
pub const ACCUMULATOR: Fixed = Fixed { cols: 19, rows: 18, types: 1 };
/// A shard's descriptor: Hash((nu, 3, par) || com, 0x1d, 0) under the salt, where nu is the log of the count
/// of slots and com the commitment to the shard's key table (moraine-two-layer.md, section 5, step 7). The
/// caller gives a com of com_words words.
pub fn descriptor(s: &InnerSystem, salt: &Salt, com: &[u64]) -> Digest {
    let words = [&[s.p.log_keys as u64][..], &s.prefix(), com].concat();
    hash_salted(&words, dom::SHARD, 0, salt)
}
/// The count of words of the commitment com to a key table: the count of keys, then the cap of its tree.
pub fn com_words(s: &InnerSystem) -> usize {
    1 + (HW << s.p.cap_log)
}
/// The count of words that the inner verifier reads from an inner proof. It reads the same count whatever the
/// words hold, so a run on zeros gives it.
pub fn inner_words(s: &InnerSystem) -> usize {
    let mut c = Native::new();
    let zeros = |n: usize| vec![E::ZERO; n];
    let (lanes, com) = (zeros(LANES), zeros(com_words(s)));
    let bits = zeros((1 << s.p.log_keys) / 64);
    crate::forms::inner::verify(s, &mut c, &lanes, &com, &bits, 0, &[]).0.used
}
/// The check of an inner proof on one message outside a circuit, on a commitment that the caller has tied to
/// the header: the inner verifier must accept with all its claims holding on their tables. lanes are the words
/// of the message. Inputs of a wrong length are refused.
pub fn check_inner(
    s: &InnerSystem,
    salt: &Salt,
    lanes: &[u64],
    inner: &InnerWitness,
) -> Result<(), &'static str> {
    if inner.com.len() != com_words(s) {
        return Err("statement length");
    }
    let spare = SPARE as u64;
    let count = spare + inner.bits.iter().map(|w| w.count_ones() as u64).sum::<u64>();
    inner::verify_native(s, salt, lanes, &inner.com, &inner.bits, count, &inner.proof)
}
/// The check of an inner proof with a message for each slot, outside a circuit, on a commitment that the
/// caller has tied to the header. digest is the message digest md. table gives the value of the message table
/// at a point (slot, row). It must evaluate the list that md hashes: a value that came with the proof would
/// make the check void (moraine-two-layer.md, section 7). The result is that value, for the next prover.
pub fn check_inner_each(
    s: &InnerSystem,
    salt: &Salt,
    digest: &[u64],
    inner: &InnerWitness,
    table: impl FnOnce(&[E], &[E]) -> E,
) -> Result<E, &'static str> {
    let count = SPARE as u64 + inner.bits.iter().map(|w| w.count_ones() as u64).sum::<u64>();
    inner::verify_native_each(s, salt, digest, &inner.com, &inner.bits, count, &inner.proof, table)
}
/// A class of lists: 2^lc indices, cut into shards of 2^ln slots. With several shards, the
/// two-layer forms give a shard fewer keys by the count of spare slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class {
    /// The log of the count of indices.
    pub lc: usize,
    /// The log of the count of slots in a shard, nu.
    pub ln: usize,
}
impl Class {
    /// The height of the tree of shards.
    pub const fn height(&self) -> usize {
        self.lc - self.ln
    }
    /// The count of words of a bitmap over all indices.
    pub const fn bitmap(&self) -> usize {
        (1 << self.lc) / 64
    }
}
/// The top of the tree of shards from a shard's descriptor and the siblings of its path, lowest first, with
/// nodes Hash(left || right, 0x1e, 0) under the salt (moraine-two-layer.md, section 5, step 8). shard gives
/// the side at each level. The result is None unless the path has one sibling for each level of the class and
/// the shard lies in its tree.
pub fn climb(salt: &Salt, class: Class, descriptor: Digest, shard: usize, path: &[Digest]) -> Option<Digest> {
    let node = |own, (l, &other): (usize, &Digest)| {
        let pair = if shard >> l & 1 == 1 { [other, own] } else { [own, other] };
        hash_salted(pair.as_flattened(), dom::INDEX, 0, salt)
    };
    let fits = path.len() == class.height() && shard >> class.height() == 0;
    fits.then(|| path.iter().enumerate().fold(descriptor, node))
}
/// Names the salt words sg_0 to sg_6 of the statement, at words 16 to 22.
pub(crate) fn stated_salt<C: Ctx>(c: &mut C, salt: &Salt) -> [C::V; SALT_WORDS] {
    core::array::from_fn(|i| c.stmt_word(Format::MSG + i, salt[i]))
}
/// Names the system's key in words 2 to 8 of the statement.
pub(crate) fn stated_key<C: Ctx>(c: &mut C, key: &Digest) -> Vec<C::V> {
    (0..HW).map(|i| c.stmt_word(Format::KEY + i, key[i])).collect()
}
/// The descriptor of a shard in a circuit: the prefix (nu, 3, par) is constant and the words of com are free.
/// It returns the wires of com, which the inner verifier reads, and the descriptor's digest.
pub(crate) fn hashed_descriptor<C: Ctx>(c: &mut C, b: &StackedInner, com: &[u64]) -> (Vec<C::V>, [C::V; HW]) {
    let (prefix, zero) = (b.prefix(), c.zero());
    let fixed = prefix.iter().map(|&x| In::Fix(c.ck(x))).collect::<Vec<_>>();
    let free = (0..b.com_words()).map(|i| In::Free(word(com, i)));
    let input: Vec<_> = fixed.into_iter().chain(free).collect();
    let (hashed, digest) = hash_in(c, &input, dom::SHARD, &zero);
    (hashed[prefix.len()..].to_vec(), digest)
}
/// The top of the tree of shards in a circuit, one node a level. Both children of a node are free words, and
/// sides[l] = (1 + b, b) for the digit b of the shard at level l makes the child on that side equal the
/// digest from below.
pub(crate) fn climbed<C: Ctx>(
    c: &mut C,
    inner: &InnerWitness,
    sides: &[[C::V; 2]],
    mut root: [C::V; HW],
) -> [C::V; HW] {
    let zero = c.zero();
    for (l, side) in sides.iter().enumerate() {
        let own: Digest = core::array::from_fn(|i| c.valk(&root[i]));
        let other = inner.path.get(l).copied().unwrap_or([0; HW]);
        let pair = if inner.shard >> l & 1 == 1 { [other, own] } else { [own, other] };
        let input: Vec<_> = pair.iter().flatten().map(|&x| In::Free(x)).collect();
        let (kids, node) = hash_in(c, &input, dom::INDEX, &zero);
        for i in 0..HW {
            c.assert_group(side, &[kids[i].clone(), kids[HW + i].clone()], &root[i], "index path");
        }
        root = node;
    }
    root
}
/// Word i of a witness, and zero past its end.
pub fn word(v: &[u64], i: usize) -> u64 {
    v.get(i).copied().unwrap_or(0)
}
/// The words of the accumulator that an aggregate carries: each coordinate that is not fixed, from the
/// highest down, then the value (aggregate-proof-system.md, section 8).
pub fn carried(st: &Stack, accumulator: Fixed, stmt: &[u64]) -> Vec<u64> {
    let a = st.vars();
    let kept = (0..=a).filter(|&i| i == a || accumulator.at(st, a - 1 - i).is_none());
    kept.flat_map(|i| stmt[Format::acc_word(i)..][..ED].to_vec()).collect()
}
/// An inner proof as a circuit reads it. Missing words read as zero and extra words are ignored, so the
/// default value serves to record a circuit.
#[derive(Clone, Debug, Default)]
pub struct InnerWitness {
    /// The words of the message, words(M'), or for an inner proof with a message for each slot, the message digest md and
    /// then the value of its message table at the point of its claim.
    pub lanes: Vec<u64>,
    /// The commitment to the shard's key table.
    pub com: Vec<u64>,
    /// The shard's number.
    pub shard: usize,
    /// The siblings on the shard's path in the tree of shards, lowest first, one a level.
    pub path: Vec<Digest>,
    /// The bitmap of the set offsets, 2^nu / 64 words.
    pub bits: Vec<u64>,
    /// The inner proof's words, which begin with the digest words.
    pub proof: Vec<u64>,
}
/// The level of an outer proof: word 1 of its statement, from which the tag of its fold follows.
pub(crate) const OUTER_LEVEL: u64 = crate::outer::hash::OUTER_LEVEL;

/// What a circuit hands to its fold: its own level, the key words that the fold absorbs, and the claims in
/// their order.
pub struct ToFold<V> {
    /// The level of the proof that the circuit makes.
    pub level: V,
    /// The words that the fold absorbs before its claims.
    pub key: Vec<V>,
    /// The claims that the fold takes into the accumulator.
    pub claims: Vec<Claim<V>>,
}

/// The fold of claims, with no round on the fixed coordinates of the accumulator (aggregate-proof-system.md,
/// section 8).
pub(crate) fn fold_claims_fixed<C: Ctx>(
    st: &Stack,
    c: &mut C,
    fixed: fold::Fixed,
    x: ToFold<C::V>,
    acc: impl AccProver,
) {
    #[cfg(feature = "cheat")]
    if crate::cheat::left_out(crate::cheat::Rule::FirstClaim) {
        return fold::fold_acc_fixed(st, c, &x.level, fixed, &x.key, &x.claims[1..], acc);
    }
    fold::fold_acc_fixed(st, c, &x.level, fixed, &x.key, &x.claims, acc);
}

/// Names the statement's level word and requires it to equal the constant v.
pub(crate) fn constant_level<C: Ctx>(c: &mut C, v: u64) -> C::V {
    let level = c.ck(v);
    let s = c.stmt_word(Format::LEVEL, v);
    c.assert_eq_k(&s, &level, "level");
    level
}

/// Names statement word i and requires it to equal the wire v.
pub(crate) fn claim_k<C: Ctx>(c: &mut C, i: usize, v: &C::V) {
    let s = c.stmt_word(i, c.valk(v));
    c.assert_eq_k(&s, v, "statement")
}
