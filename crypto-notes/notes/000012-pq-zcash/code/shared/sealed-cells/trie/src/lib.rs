//! The nullifier trie of the sealed-cell design (A.5 and Appendix E of its page).
//!
//! `Holder` keeps every key and makes witnesses. `Check` verifies a block's nullifiers
//! against two roots from a witness alone, piece by piece.
mod check;
mod holder;
mod synthetic;
mod wire;

pub use check::{check, Check, Verdict};
pub use holder::Holder;
pub use prover::hash::Dg;
pub use synthetic::synthetic;
pub use wire::{Frame, Witness};

use std::cell::Cell;
use std::sync::OnceLock;

pub const Z: Dg = [0; 4];
/// A node over at most this many of a block's nullifiers is cut from the top of a witness.
pub const PART: usize = 64;
/// The most bits that a part can have, and that a top can have for each of the block's nullifiers.
pub const PART_BITS: usize = 32_896;
pub const TOP_BITS: usize = 12;

thread_local!(static HASHES: Cell<u64> = const { Cell::new(0) });

/// Runs `f` and counts the trie hashes that it makes on this thread.
pub fn count<T>(f: impl FnOnce() -> T) -> (T, u64) {
    let before = HASHES.get();
    let r = f();
    (r, HASHES.get() - before)
}

fn key() -> &'static Dg {
    static K: OnceLock<Dg> = OnceLock::new();
    K.get_or_init(|| base::kdom("nr"))
}

const FLAGS: u64 = 27 << 32; // CHUNK_START | CHUNK_END | ROOT | KEYED_HASH

/// KH_nr of 32 bytes.
pub fn leaf(k: &Dg) -> Dg {
    HASHES.set(HASHES.get() + 1);
    prover::hash::compress(key(), &[k[0], k[1], k[2], k[3], 0, 0, 0, 0], 0, 32 | FLAGS)
}

/// KH_nr of 64 bytes.
pub fn node(l: &Dg, r: &Dg) -> Dg {
    HASHES.set(HASHES.get() + 1);
    prover::hash::compress(key(), &[l[0], l[1], l[2], l[3], r[0], r[1], r[2], r[3]], 0, 64 | FLAGS)
}

/// Bit `d` of a key read as a little-endian integer, counted from the top.
pub fn bit(k: &Dg, d: usize) -> bool {
    k[3 - d / 64] >> (63 - d % 64) & 1 == 1
}

/// The order of keys as integers, which is the order of their paths.
pub fn order(a: &Dg, b: &Dg) -> std::cmp::Ordering {
    [a[3], a[2], a[1], a[0]].cmp(&[b[3], b[2], b[1], b[0]])
}

pub fn sorted(keys: &[Dg]) -> Vec<Dg> {
    let mut v = keys.to_vec();
    v.sort_unstable_by(order);
    v
}

/// Number of leading bits on which two keys agree.
pub fn common(a: &Dg, b: &Dg) -> usize {
    (0..4).find(|i| a[3 - i] != b[3 - i]).map_or(256, |i| 64 * i + (a[3 - i] ^ b[3 - i]).leading_zeros() as usize)
}

/// Splits sorted keys that agree above depth `d` by bit `d`.
pub(crate) fn split(keys: &[Dg], d: usize) -> (&[Dg], &[Dg]) {
    keys.split_at(keys.partition_point(|k| !bit(k, d)))
}

/// R_d of sorted, distinct keys that agree above depth `d`.
pub fn root_at(keys: &[Dg], d: usize) -> Dg {
    match keys {
        [] => Z,
        [k] => leaf(k),
        _ => {
            let (l, r) = split(keys, d);
            node(&root_at(l, d + 1), &root_at(r, d + 1))
        }
    }
}
