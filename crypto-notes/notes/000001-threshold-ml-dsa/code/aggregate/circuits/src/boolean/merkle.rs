//! Leaf and node hashes of the Merkle trees that the opening commits, and the shapes of those trees.
//! Most trees hash under the inner hash p12 (specs/aggregate-proof-system.md, section 2).
//! A tree whose level word names one hashes under the outer hash SHA-512 instead (section 3).
//! A packed tag word holds the domain from bit 32 up and the level word below it.
//! Hashes under SHA-512 depend on their position, so only `node_at`, `leaves8` and `nodes8` take those trees.
use crate::boolean::keccak::RC;
use crate::boolean::keccak::keccak_p8;
use crate::boolean::keccak::round8;
use crate::boolean::simd::*;
use crate::outer::hash::MSG;
use crate::outer::hash::NO_SALT;
use crate::outer::hash::Salt;
use crate::outer::hash::iv_word;
use crate::outer::sha_lanes;
use crate::outer::sha_lanes::Tree;
use crate::outer::simd::K8;
use aggregate_simd::isa::*;

/// Words of a digest under the inner hash: 7 with the feature `wide`, else 4.
pub const DIG: usize = if cfg!(feature = "wide") { 7 } else { 4 };
/// Rounds of the permutation p12.
pub const ROUNDS: usize = 12;
/// A digest of `DIG` words.
pub type Digest = [u64; DIG];
/// The domain of leaf hashes.
pub const DOM_LEAF: u64 = crate::outer::hash::dom::LEAF;
/// The domain of node hashes.
pub const DOM_NODE: u64 = crate::outer::hash::dom::NODE;
/// The packed tag of a leaf hash at a level word.
pub const fn leaf_tag(level: u32) -> u64 {
    (DOM_LEAF << 32) | level as u64
}
/// The packed tag of a node hash at a level word.
pub const fn node_tag(level: u32) -> u64 {
    (DOM_NODE << 32) | level as u64
}
const _: () = assert!(DIG == crate::outer::keccak::HW);

/// What names the hashes of a tree: its level word, its salt under p12 and its start under SHA-512.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    /// The level word of every hash in the tree.
    pub level: u32,
    /// The salt that the initial states hold under p12.
    pub salt: Salt,
    /// Under SHA-512, the state after the block of the tree label and `st`, where the tree's calls start.
    pub start: Option<[u64; 8]>,
}
/// The state from which a tree's calls start under SHA-512. It panics if the tag holds none.
#[inline(always)]
fn started(_level: u32, start: &Option<[u64; 8]>) -> &[u64; 8] {
    start.as_ref().expect("a tree under SHA-512 takes its proof's key")
}
impl From<u32> for Tag {
    fn from(level: u32) -> Self {
        Self { level, salt: NO_SALT, start: None }
    }
}
/// Splits a packed tag into its level word and its domain.
#[inline]
fn split(tag: u64) -> (u64, u64) {
    (tag & 0xffff_ffff, tag >> 32)
}
/// Lane 23 of the initial state of a hash of `len` words under a packed tag.
#[inline]
pub fn iv23(tag: u64, len: usize) -> u64 {
    let (lv, dom) = split(tag);
    iv_word(lv, dom, len)
}
/// The inner hash of `w` under a packed tag, from an initial state that holds the salt.
fn sponge(tag: u64, salt: &Salt, w: &[u64]) -> Digest {
    let (lv, dom) = split(tag);
    crate::outer::hash::hash_salted(w, dom, lv, salt)
}
/// Eight inner hashes at once under a packed tag and a salt.
/// Lane i of `get(k)` is word k of input i, and `get` is called only with k below `words`.
#[inline(always)]
pub fn sponge8_salted(tag: u64, salt: &Salt, words: usize, get: impl Fn(usize) -> V) -> [V; DIG] {
    let mut s = [zero(); 25];
    for (i, x) in salt.iter().enumerate() {
        s[crate::outer::hash::salt_lane(i)] = splat(*x)
    }
    let mk = splat(0);
    s[23] = splat(iv23(tag, words));
    let calls = if words == 0 { 1 } else { words.div_ceil(MSG) };
    for c in 0..calls {
        let lo = MSG * c;
        for i in 0..MSG {
            s[i] = if lo + i < words { get(lo + i) } else { zero() };
        }
        s[MSG] = mk;
        if c + 1 == calls {
            // The last call runs its rounds one by one and keeps only the first `DIG` lanes of the last
            // round's output.
            for r in 24 - ROUNDS..23 {
                s = round8(&s, RC[r]);
            }
            let o = round8(&s, RC[23]);
            return crate::boolean::arr::from_fn(|i| o[i]);
        }
        keccak_p8(&mut s, ROUNDS);
    }
    unreachable!()
}

/// Words of a digest in a proof under the hash that a level word names.
pub fn digest_words(level: u32) -> usize {
    match sha_lanes::Hash::of_level(level.into()) {
        sha_lanes::Hash::Keccak12 => DIG,
        sha_lanes::Hash::Sha512(c) => c.digest_words.into(),
    }
}
/// The node at a height and an index, under either hash, from its children's digests of `DIG` words each.
/// Under SHA-512 a node has two children and an index below 2^32.
pub fn node_at(tag: impl Into<Tag>, height: usize, index: usize, children: &[u64]) -> Digest {
    let Tag { level, salt, start } = tag.into();
    let Some(t) = Tree::of_level(level) else {
        return sponge(node_tag(level), &salt, children);
    };
    assert!(children.len() == 2 * DIG, "trees under SHA-512 are binary");
    let index = u32::try_from(index).expect("a tree has at most 2^32 leaves");
    sha_lanes::nodes(&sha_lanes::Single, (started(level, &start), t), height, index.into(), |side, k| {
        children[side * DIG + k]
    })
}
/// Eight leaves at once, under either hash. Lane i of `index` is leaf i's index, below 2^32.
/// Lane i of `get(k)` is word k of leaf i's row, and `get` is called only with k below `words`.
#[inline(always)]
pub fn leaves8(tag: impl Into<Tag>, index: V, words: usize, get: impl Fn(usize) -> V) -> [V; DIG] {
    let Tag { level, salt, start } = tag.into();
    let Some(t) = Tree::of_level(level) else {
        return sponge8_salted(leaf_tag(level), &salt, words, get);
    };
    let d = sha_lanes::leaves_under(&sha_lanes::Wide, (started(level, &start), t), K8(index), words, |k| {
        K8(get(k))
    });
    crate::boolean::arr::from_fn(|i| d[i].0)
}
/// Eight nodes of two children at once, under either hash. `child(j, k)` is word k of child j of each node.
#[inline(always)]
pub fn nodes8(tag: impl Into<Tag>, height: usize, index: V, child: impl Fn(usize, usize) -> V) -> [V; DIG] {
    let Tag { level, salt, start } = tag.into();
    let Some(t) = Tree::of_level(level) else {
        return sponge8_salted(node_tag(level), &salt, 2 * DIG, |k| child(k / DIG, k % DIG));
    };
    let d = sha_lanes::nodes(&sha_lanes::Wide, (started(level, &start), t), height, K8(index), |j, k| {
        K8(child(j, k))
    });
    crate::boolean::arr::from_fn(|i| d[i].0)
}

/// The inner hash of each input under a packed tag and a salt, eight at a time where a chunk holds three or
/// more. The inputs of such a chunk must have one length, or it panics.
pub fn hash_many_salted(tag: u64, salt: &Salt, inputs: &[&[u64]]) -> Vec<Digest> {
    let mut out = Vec::with_capacity(inputs.len());
    for ch in inputs.chunks(8) {
        if ch.len() < 3 {
            out.extend(ch.iter().map(|x| sponge(tag, salt, x)));
            continue;
        }
        let n = ch[0].len();
        assert!(ch.iter().all(|x| x.len() == n));
        let base = ch[0].as_ptr();
        // Lanes past the chunk's end repeat its last input.
        let off: [i64; 8] = crate::boolean::arr::from_fn(|i| {
            (ch[i.min(ch.len() - 1)].as_ptr() as i64).wrapping_sub(base as i64)
        });
        // SAFETY: `sponge8_salted` asks only for k below `n`, the length of every input of the chunk, as
        // asserted above. So `base.add(k)` stays inside input 0. Lane i of the gather reads the 8 bytes at
        // `base.add(k)` plus `off[i]` bytes, which is word k of input `min(i, ch.len() - 1)`. So each read
        // stays inside its input. `load` reads the 64 bytes of `off`. The transmute turns `DIG` vectors of
        // eight u64 words into `[[u64; 8]; DIG]`, of the same size and valid for every bit pattern.
        let d: [[u64; 8]; DIG] = unsafe {
            let off = load(off.as_ptr() as *const u64);
            core::mem::transmute(sponge8_salted(tag, salt, n, |k| {
                _mm512_i64gather_epi64::<1>(off, base.add(k) as *const i64)
            }))
        };
        out.extend((0..ch.len()).map(|i| crate::boolean::arr::from_fn(|k| d[k][i])));
    }
    out
}
/// A binary tree over 2^`log_leaves` leaves whose hashes all carry one level word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The base-2 logarithm of the count of leaves.
    pub log_leaves: usize,
    /// The level word of every hash in the tree.
    pub level: u32,
}
impl Shape {
    /// The height at which at most 2^`cap_log` nodes are left.
    pub fn cap_height(&self, cap_log: usize) -> usize {
        self.log_leaves.saturating_sub(cap_log)
    }
    /// Words of the siblings on a path from a leaf to the cap.
    pub fn path_words(&self, cap_log: usize) -> usize {
        self.cap_height(cap_log) * DIG
    }
}
