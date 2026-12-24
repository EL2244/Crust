//! The design's tagged hash, one call or sixteen at a time.
//!
//! `H_tag(words)` is BLAKE3 of a 64-byte tag block followed by the words. The state after the tag
//! block is a constant, so a call on k words takes k/2 compressions, rounded up.

use crate::Word;
use prime_rows::gadgets::{cv, lf};
use prover::hash::{bcast, compress, compress16, digests16};
use prover::simd::{transpose16, V};

/// Calls made at once.
pub const LANES: usize = 16;
/// Sixteen words side by side: vector i holds the i-th 32-bit part of each.
pub type Columns = [V; 8];

/// The hash under one tag.
#[derive(Clone, Copy)]
pub struct Tag(Word);

impl Tag {
    pub fn new(name: &str) -> Tag {
        Tag(cv(name))
    }

    /// One call.
    #[inline]
    pub fn hash(&self, words: &[Word]) -> Word {
        let mut state = self.0;
        for (i, pair) in words.chunks(2).enumerate() {
            let mut block = [0; 8];
            block[..4 * pair.len()].copy_from_slice(pair.as_flattened());
            state = compress(&state, &block, 0, lf(i, 4 * words.len()));
        }
        state
    }

    /// Sixteen calls on two words each.
    #[inline(always)]
    pub fn hash_pairs(&self, left: &Columns, right: &Columns) -> Columns {
        let block = std::array::from_fn(|i| if i < 8 { left[i] } else { right[i - 8] });
        step(&bcast(&self.0), &block, lf(0, 8))
    }

    /// One call for each run of `arity` words of `input`, appended to `out`.
    pub fn hash_rows(&self, arity: usize, input: &[Word], out: &mut Vec<Word>) {
        assert!(arity > 0 && input.len() % arity == 0);
        for batch in input.chunks(LANES * arity) {
            let rows = batch.len() / arity;
            if rows < 3 {
                out.extend(batch.chunks(arity).map(|row| self.hash(row)));
                continue;
            }
            let mut state = bcast(&self.0);
            for i in 0..arity.div_ceil(2) {
                let limbs = if 2 * i + 1 < arity { 8 } else { 4 };
                let mut block = std::array::from_fn(|lane| unsafe {
                    let at = batch.as_ptr().add(lane.min(rows - 1) * arity + 2 * i);
                    V::load_n(at.cast(), limbs)
                });
                transpose16(&mut block);
                state = step(&state, &block, lf(i, 4 * arity));
            }
            out.extend_from_slice(&digests16(&state)[..rows]);
        }
    }
}

#[inline(always)]
fn step(state: &Columns, block: &[V; 16], length_and_flags: u64) -> Columns {
    let out = compress16(state, block, V::zero(), V::zero(), length_and_flags);
    std::array::from_fn(|i| out[i])
}

/// The words at `first` and just after it, and likewise at each multiple of `stride` further on.
#[inline(always)]
pub fn load_pairs(from: &[Word], first: usize, stride: usize) -> (Columns, Columns) {
    assert!(first + (LANES - 1) * stride + 2 <= from.len());
    let mut rows = std::array::from_fn(|lane| unsafe { V::load(from.as_ptr().add(first + lane * stride).cast()) });
    transpose16(&mut rows);
    (std::array::from_fn(|i| rows[i]), std::array::from_fn(|i| rows[8 + i]))
}
