//! Correlated trees (Algorithms 21 to 23 and 30 to 34) and their compact table.
//!
//! The two children of a node sum to the node, so every level of every tree sums to `delta`, the
//! first half of the key. The table has, for each tree and each level, the sum of the left children,
//! and then `delta`. An opened node is the sum of its side of the level, minus nodes that descend
//! from nodes opened higher up.

use crate::Params;
use tf_core::{Gf128, aes::Aes128};

/// What an AES key is used for.
#[derive(Clone, Copy)]
pub enum Use {
    /// One half, 0 or 1, of a leaf's commitment.
    Commit(u8),
    /// The children of the nodes at this depth. Depth 0 is the master seed.
    Derive(usize),
    /// One of the three encryptions, 0 to 2, from which a leaf's stream is made.
    Expand(usize),
}

/// The AES key for one use in repetition `e`: 112 bits of the salt and a tweak.
pub fn key(salt: Gf128, e: usize, purpose: Use) -> Gf128 {
    let (selector, index) = match purpose {
        Use::Commit(half) => (usize::from(half), 0),
        Use::Derive(depth) => (2, depth),
        Use::Expand(block) => (3, block),
    };
    Gf128::new(salt.to_u128() << 16 >> 16 | ((selector + 4 * (e + 64 * index)) as u128) << 112)
}

/// The linear map that takes the halves `(l, r)` to `(l + r, l)`.
#[inline]
pub fn psi(seed: Gf128) -> Gf128 {
    let seed = seed.to_u128();
    Gf128::new(seed << 64 | (seed ^ seed >> 64) & u128::from(u64::MAX))
}

/// The encryptions of `blocks` under one key.
pub(crate) fn encrypt(key: Gf128, blocks: &[Gf128]) -> Vec<Gf128> {
    let (cipher, groups) = (Aes128::new(key), blocks.len() / 8);
    let mut out = Vec::with_capacity(blocks.len());
    for i in 0..groups {
        let mut group = [Gf128::ZERO; 8];
        group.copy_from_slice(&blocks[8 * i..8 * i + 8]);
        out.extend_from_slice(&cipher.encrypt(group));
    }
    for i in 8 * groups..blocks.len() {
        out.extend_from_slice(&cipher.encrypt([blocks[i]]));
    }
    out
}

/// The left node at depth 1 of each tree, as the specification derives it from one master seed.
pub fn roots(params: &Params, salt: Gf128, master: Gf128) -> Vec<Gf128> {
    let mut roots = Vec::with_capacity(params.tau);
    for e in 0..params.tau {
        roots.push(encrypt(key(salt, e, Use::Derive(0)), &[master])[0] ^ psi(master));
    }
    roots
}

/// The level below `parents`, which lie at `depth`.
fn children(salt: Gf128, e: usize, depth: usize, parents: &[Gf128]) -> Vec<Gf128> {
    let encrypted = encrypt(key(salt, e, Use::Derive(depth)), parents);
    let mut level = Vec::with_capacity(2 * parents.len());
    for i in 0..parents.len() {
        let left = encrypted[i] ^ psi(parents[i]);
        level.extend_from_slice(&[left, left ^ parents[i]]);
    }
    level
}

/// The sum of the left (0) or right (1) children in a level.
fn side_sum(level: &[Gf128], side: usize) -> Gf128 {
    let mut sum = Gf128::ZERO;
    for i in 0..level.len() / 2 {
        sum ^= level[2 * i + side];
    }
    sum
}

/// The leaves of tree `e` and its entries of the table.
pub fn expand(params: &Params, salt: Gf128, e: usize, root: Gf128, delta: Gf128) -> (Vec<Gf128>, Vec<Gf128>) {
    let (mut level, mut sums) = (vec![root; 2], vec![root; 1]);
    level[1] ^= delta;
    for depth in 1..params.depth {
        level = children(salt, e, depth, &level);
        sums.push(side_sum(&level, 0));
    }
    (level, sums)
}

/// The leaves of tree `e`, with zero in place of the leaf `hidden`.
///
/// `path` has one entry for each level, from the bottom: the opened node or, if `sums` is set, the sum
/// of its side of the level, which this function replaces by the opened node.
pub fn expand_except(
    params: &Params,
    salt: Gf128,
    e: usize,
    hidden: usize,
    path: &mut [Gf128],
    sums: bool,
) -> Vec<Gf128> {
    let mut level = vec![Gf128::ZERO; 2];
    for depth in 1..params.depth + 1 {
        if depth > 1 {
            level = children(salt, e, depth - 1, &level);
        }
        let height = params.depth - depth;
        let opened = hidden >> height ^ 1;
        level[opened] = Gf128::ZERO;
        level[opened ^ 1] = Gf128::ZERO;
        if sums {
            path[height] ^= side_sum(&level, opened & 1);
        }
        level[opened] = path[height];
    }
    level
}

/// The linear map that a challenge applies to a table: for each tree and each depth, from the top,
/// the sum of that side of the level on which the opened node lies.
pub fn select(params: &Params, hidden: &[usize], table: &[Gf128]) -> Vec<Gf128> {
    assert!(hidden.len() == params.tau && table.len() == params.table_rows());
    let rows = table.len() - 1;
    let mut selected = Vec::with_capacity(rows);
    for row in 0..rows {
        let opens_right = hidden[row / params.depth] >> (params.depth - 1 - row % params.depth) & 1 == 0;
        selected.push(if opens_right { table[row] ^ table[rows] } else { table[row] });
    }
    selected
}

/// The commitments of `leaves`, which belong to tree `e`.
pub fn commit(salt: Gf128, e: usize, leaves: &[Gf128]) -> Vec<[Gf128; 2]> {
    let first = encrypt(key(salt, e, Use::Commit(0)), leaves);
    let second = encrypt(key(salt, e, Use::Commit(1)), leaves);
    let mut commitments = Vec::with_capacity(leaves.len());
    for i in 0..leaves.len() {
        let mask = psi(leaves[i]);
        commitments.push([first[i] ^ mask, second[i] ^ mask]);
    }
    commitments
}

/// The streams of `leaves`: a share of the key in two blocks, then a share of the mask.
pub fn streams(salt: Gf128, e: usize, leaves: &[Gf128]) -> Vec<[Gf128; 3]> {
    let first = encrypt(key(salt, e, Use::Expand(0)), leaves);
    let second = encrypt(key(salt, e, Use::Expand(1)), leaves);
    let third = encrypt(key(salt, e, Use::Expand(2)), leaves);
    let mut streams = Vec::with_capacity(leaves.len());
    for i in 0..leaves.len() {
        streams.push([leaves[i], second[i] ^ first[i], third[i] ^ first[i]]);
    }
    streams
}
