//! SHA-512's compression on several states at once, for the outer hash (aggregate-proof-system.md, section 3).
//!
//! The framing is the hash crate's. This module gives it eight states in 512-bit registers, or two runs of four in
//! 256-bit registers, and builds on them the rows and nodes of the outer proof's trees. Every form gives the words of
//! the plain one. A digest shorter than HW words keeps HW words in memory, the unused ones zero.
use crate::outer::arr::from_fn;
use crate::outer::keccak::HW;
use crate::outer::simd::K8;
pub use aggregate_hash::Blocks;
pub use aggregate_hash::Class;
pub use aggregate_hash::Hash;
pub use aggregate_hash::One;
pub use aggregate_hash::Strings;
pub use aggregate_hash::Tree;
pub use aggregate_hash::Trial;
pub use aggregate_hash::calls::tree_blocks;
pub use aggregate_hash::frame;
use aggregate_hash::frame::Start;
use aggregate_hash::sha512::Words;
use aggregate_hash::sha512::compress;
use aggregate_hash::sha512::compress_paced;
pub use aggregate_hash::statement_key;
use aggregate_hash::tree_call_from;
use aggregate_simd::isa::*;

/// The transcript of the outer hash on one state.
pub type Chain = aggregate_hash::Chain<Single>;

pub use One as Single;

impl Words for K8 {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self::splat(x)
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(_mm512_add_epi64(self.0, b.0))
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Self(_mm512_ternarylogic_epi64::<0x96>(self.0, b.0, c.0))
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Self(_mm512_rol_epi64::<L>(self.0))
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(_mm512_srli_epi64::<6>(self.0))
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(_mm512_srli_epi64::<7>(self.0))
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(_mm512_ternarylogic_epi64::<0xca>(self.0, b.0, c.0))
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(_mm512_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0))
    }
}
// The operations of Blocks that the forms on K8 share.
macro_rules! on_eight {
    () => {
        type V = K8;
        #[inline(always)]
        fn all(&self, x: u64) -> K8 {
            K8::splat(x)
        }
        #[inline(always)]
        fn mix(&self, a: K8, b: K8) -> K8 {
            K8(_mm512_xor_si512(a.0, b.0))
        }
        #[inline(always)]
        fn turn(&self, a: K8) -> K8 {
            let (low, high) = (0x0001_0203_0405_0607, 0x0809_0a0b_0c0d_0e0f);
            K8(_mm512_shuffle_epi8(a.0, _mm512_set_epi64(high, low, high, low, high, low, high, low)))
        }
    };
}
/// Eight states at once, one word of each in a 512-bit register.
#[derive(Clone, Copy, Debug, Default)]
pub struct Eight;
impl Blocks for Eight {
    on_eight!();
    #[inline(always)]
    fn compress(&self, h: &mut [K8; 8], block: &[K8; 16]) {
        compress(h, block)
    }
}

/// One word of four states in a 256-bit register.
#[derive(Clone, Copy)]
struct K4(__m256i);
impl K4 {
    #[inline(always)]
    fn xor(self, b: Self) -> Self {
        Self(_mm256_xor_si256(self.0, b.0))
    }
}
impl Words for K4 {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self(_mm256_set1_epi64x(x as i64))
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self(_mm256_add_epi64(self.0, b.0))
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        self.xor(b.xor(c))
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        Self(_mm256_xor_si256(_mm256_slli_epi64::<L>(self.0), _mm256_srli_epi64::<R>(self.0)))
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        Self(_mm256_srli_epi64::<6>(self.0))
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        Self(_mm256_srli_epi64::<7>(self.0))
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        Self(_mm256_ternarylogic_epi64::<0xca>(self.0, b.0, c.0))
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        Self(_mm256_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0))
    }
}
/// Eight states as two runs of four, for processors without 512-bit registers.
#[derive(Clone, Copy, Debug, Default)]
pub struct TwoFours;
impl Blocks for TwoFours {
    on_eight!();
    fn compress(&self, h: &mut [K8; 8], block: &[K8; 16]) {
        #[inline(never)]
        fn four(h: &mut [K4; 8], block: &[K4; 16]) {
            compress(h, block)
        }
        let (low, high) =
            (|x: K8| K4(_mm512_castsi512_si256(x.0)), |x: K8| K4(_mm512_extracti64x4_epi64::<1>(x.0)));
        let (mut a, mut b): ([K4; 8], [K4; 8]) = (from_fn(|i| low(h[i])), from_fn(|i| high(h[i])));
        four(&mut a, &from_fn(|i| low(block[i])));
        four(&mut b, &from_fn(|i| high(block[i])));
        *h = from_fn(|i| K8(_mm512_inserti64x4::<1>(_mm512_castsi256_si512(a[i].0), b[i].0)))
    }
}
/// The form of eight states that the processor runs best.
#[cfg(target_feature = "avx512f")]
pub use Eight as Wide;
#[cfg(not(target_feature = "avx512f"))]
pub use TwoFours as Wide;

/// The rows (height 0) or nodes of a tree at one height, one in each state. Each index is below 2^32.
#[inline(always)]
fn placed<S: Blocks>(
    f: &S,
    (start, t): (&Start, Tree),
    height: usize,
    index: S::V,
    words: usize,
    get: impl Fn(usize) -> S::V,
) -> [S::V; HW] {
    assert!(t.digest_words <= HW && height <= 32);
    let tail = f.mix(f.all(frame::tree_tail(t.number, height as u8, 0)), index);
    let mut d: [S::V; HW] = tree_call_from(f, start, words, get, tail);
    for (i, x) in d.iter_mut().enumerate() {
        if i >= t.digest_words {
            *x = f.all(0)
        }
    }
    d
}
/// The rows of a tree, one in each state: get(k) is word k of each row.
#[inline(always)]
pub fn leaves_under<S: Blocks>(
    f: &S,
    t: (&Start, Tree),
    index: S::V,
    words: usize,
    get: impl Fn(usize) -> S::V,
) -> [S::V; HW] {
    placed(f, t, 0, index, words, get)
}
/// The nodes of a tree at a height of 1 or more: child(side, k) is word k of each node's left (0) or right (1) child,
/// called with k below the tree's digest words.
#[inline(always)]
pub fn nodes<S: Blocks>(
    f: &S,
    t: (&Start, Tree),
    height: usize,
    index: S::V,
    child: impl Fn(usize, usize) -> S::V,
) -> [S::V; HW] {
    assert!(height >= 1);
    let w = t.1.digest_words;
    placed(f, t, height, index, 2 * w, |k| if k < w { child(0, k) } else { child(1, k - w) })
}

/// A tree of an outer proof.
#[derive(Clone, Copy, Debug)]
pub struct KeyedTree {
    /// Its tree number: 1 for level 0, 15 + i for level i.
    pub number: u8,
    /// The words of its digests.
    pub digest_words: usize,
    /// The state from which its calls start, fixed by the proof's key.
    pub start: Start,
}
/// Eight rows (height 0) or nodes of a tree at the given indices, below 2^32: get(k) is word k of each input. The
/// digest's words from the tree's width on are zero.
#[inline(always)]
pub fn keyed_placed8(
    t: &KeyedTree,
    height: usize,
    index: K8,
    words: usize,
    get: impl Fn(usize) -> K8,
) -> [K8; HW] {
    keyed_placed_on(&Wide, t, height, index, words, get)
}
/// keyed_placed8 on a given form. Each width has its own call, since the last round computes only the words that a
/// digest keeps.
#[inline(always)]
fn keyed_placed_on<S: Blocks<V = K8>>(
    f: &S,
    t: &KeyedTree,
    height: usize,
    index: K8,
    words: usize,
    get: impl Fn(usize) -> K8,
) -> [K8; HW] {
    assert!(height <= 32 && t.digest_words <= HW);
    let tail = f.mix(K8::splat(frame::tree_tail(t.number, height as u8, 0)), index);
    let padded = |d: &[K8]| from_fn(|i| if i < d.len() { d[i] } else { K8::zero() });
    match t.digest_words {
        frame::OUTER_DIGEST => {
            padded(&tree_call_from::<_, { frame::OUTER_DIGEST }>(f, &t.start, words, get, tail))
        }
        frame::LEVEL3_DIGEST => {
            padded(&tree_call_from::<_, { frame::LEVEL3_DIGEST }>(f, &t.start, words, get, tail))
        }
        _ => panic!("no tree under a proof's key has digests of this width"),
    }
}

/// Eight states, with a call after every sixteen rounds.
struct Paced<F>(F);
impl<F: Fn()> Blocks for Paced<F> {
    on_eight!();
    #[inline(always)]
    fn compress(&self, h: &mut [K8; 8], block: &[K8; 16]) {
        compress_paced(h, block, &self.0)
    }
}
/// The rows of keyed_placed8, with a call of between after every sixteen rounds, five calls a compression, over which a
/// prover spreads its traffic to memory.
#[inline(always)]
pub fn keyed_rows8_paced(
    t: &KeyedTree,
    index: K8,
    words: usize,
    get: impl Fn(usize) -> K8,
    between: impl Fn(),
) -> [K8; HW] {
    keyed_placed_on(&Paced(between), t, 0, index, words, get)
}
