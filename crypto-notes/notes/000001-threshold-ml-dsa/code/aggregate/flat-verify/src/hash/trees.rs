//! Digests of the rows and nodes of a tree, hashed eight at a time across SIMD lanes.
//! The calls follow aggregate-proof-system.md, section 3 (rows and nodes), as moraine-flat.md, section 2 takes them.
use super::Eight;
use super::Wide;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use aggregate_hash::States;
use aggregate_hash::frame::tree_tail;
use aggregate_hash::tree_call_from;
use alloc::vec::Vec;
use core::array::from_fn;

/// Returns the eight words of a list from `at` on, and reads words past its end as zero.
#[inline(always)]
fn eight_words(words: &[u64], at: usize) -> [u64; 8] {
    let rest = words.get(at..).unwrap_or_default();
    match rest.first_chunk() {
        Some(full) => *full,
        None => from_fn(|i| rest.get(i).copied().unwrap_or(0)),
    }
}
/// Loads words `at` to `at + 8` of eight inputs at the given starts, so that entry k holds word `at + k` of each.
#[inline(always)]
fn columns<S: Eight>(words: &[u64], starts: &[usize; 8], at: usize) -> [S::W; 8] {
    let mut rows = [S::join([0; 8]); 8];
    for (row, start) in rows.iter_mut().zip(starts) {
        *row = S::join(eight_words(words, start + at))
    }
    S::transpose(rows)
}

/// The digests of rows or nodes of `width` words at one height of a tree: `at[j]` is the index of input j, and its
/// words follow those of input j - 1. The words hold all inputs, and `width` is below 2^16.
pub fn tree_calls(
    start: &[u64; 8],
    tree: u8,
    height: u8,
    at: &[u32],
    words: &[u64],
    width: usize,
) -> Vec<Digest> {
    type S = Wide;
    let (f, n) = (S::default(), at.len());
    assert!(n * width <= words.len());
    let tail = |i: usize| tree_tail(tree, height, at[i]);
    let mut digests = Vec::with_capacity(n);
    let mut input = Vec::new();
    for first in (0..n).step_by(8) {
        // A last batch of fewer than eight inputs repeats its last input, and the surplus digests are dropped.
        let index: [usize; 8] = from_fn(|i| (first + i).min(n - 1));
        let (starts, tails) = (index.map(|i| i * width), S::join(index.map(tail)));
        let d: [_; DIGEST] = if width == 2 * DIGEST {
            // A node holds two digests, so its words are loaded straight into the call without a buffer.
            let (a, b) = (columns::<S>(words, &starts, 0), columns::<S>(words, &starts, 8));
            tree_call_from(&f, start, 2 * DIGEST, |k| if k < 8 { a[k] } else { b[k - 8] }, tails)
        } else {
            input.resize(width.next_multiple_of(8), f.splat(0));
            for (k, eight) in input.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                *eight = columns::<S>(words, &starts, 8 * k)
            }
            tree_call_from(&f, start, width, |k| input[k], tails)
        };
        // The transpose takes eight entries; those past the digest repeat its last word and are not kept.
        let rows = S::transpose(from_fn(|k| d[k.min(DIGEST - 1)]));
        let rows = rows.into_iter().take(n - first).map(S::split);
        digests.extend(rows.map(|r| from_fn(|k| r[k])))
    }
    digests
}
