//! The Merkle tree over the code, with 2^22 leaves.
use crate::code::{G0, G1, POINTS, Q0, Q1, coset, push_columns, push_powers};
use crate::hash::{Digest, Salt, hash};
use crate::rows::{KEY_BYTES, KEY_ROWS, MATRIX_ROWS, Rows, rows};
use alloc::vec;
use alloc::vec::Vec;

/// The columns at coset k, in the order of a leaf.
fn columns(rows: &Rows, log_size: usize, k: usize) -> Vec<Vec<u32>> {
    let blocks = (64 << log_size) / POINTS;
    let (first, second) = (coset::<Q0>(G0, k), coset::<Q1>(G1, k));
    let mut out = Vec::new();
    push_columns::<Q0>(&mut out, &first, &rows.first, MATRIX_ROWS, blocks);
    push_powers::<Q0>(&mut out, &first, log_size);
    push_columns::<Q0>(&mut out, &first, &rows.keys, KEY_ROWS, blocks);
    push_columns::<Q1>(&mut out, &second, &rows.second, MATRIX_ROWS, blocks);
    push_powers::<Q1>(&mut out, &second, log_size);
    out
}

/// The values at point y, two in a word.
fn leaf(columns: &[Vec<u32>], y: usize) -> Vec<u64> {
    let mut words = Vec::with_capacity(columns.len() / 2);
    for w in 0..columns.len() / 2 {
        words.push(u64::from(columns[2 * w][y]) + (u64::from(columns[2 * w + 1][y]) << 32));
    }
    words
}

fn leaves(columns: &[Vec<u32>], domain: u64, salt: &Salt) -> Vec<Digest> {
    let mut out = Vec::with_capacity(POINTS);
    for y in 0..POINTS {
        out.push(hash(&leaf(columns, y), domain, 1, salt));
    }
    out
}

fn joined(digests: &[Digest], from: usize, count: usize) -> Vec<u64> {
    let mut words = Vec::with_capacity(7 * count);
    for i in from..from + count {
        words.extend_from_slice(&digests[i]);
    }
    words
}

/// The digests of the nodes that have 'arity' children each.
fn above(below: &[Digest], arity: usize, domain: u64, salt: &Salt) -> Vec<Digest> {
    let mut out = Vec::with_capacity(below.len() / arity);
    for i in 0..below.len() / arity {
        out.push(hash(&joined(below, arity * i, arity), domain, 1, salt));
    }
    out
}

fn above_by_fours(mut level: Vec<Digest>, steps: usize, domain: u64, salt: &Salt) -> Vec<Digest> {
    for _ in 0..steps {
        level = above(&level, 4, domain, salt);
    }
    level
}

/// Puts the 128 nodes at height 6 over coset k in their places, in runs of 'run' nodes.
fn place(level: &mut [Digest], nodes: &[Digest], run: usize, k: usize) {
    for s in 0..128 {
        level[(s / run * 512 + k) * run + s % run] = nodes[s];
    }
}

/// The count of keys, then the 2^cap_log digests at the top of the tree. The sizes are (8, 4), (10, 5) or (12, 5).
/// The call refuses more than 2^log_size keys, and leaves Register's own rules to the caller: a shard holds 1 to 256,
/// 1,024 or 4,032 keys, no two of them equal, and the salt is cleared. An error names the first offset in the shard
/// whose key has no matrix or no A, or the count of keys if the sizes are refused.
pub fn commitment(
    log_size: usize,
    cap_log: usize,
    salt: &Salt,
    keys: &[[u8; KEY_BYTES]],
) -> Result<Vec<u64>, usize> {
    let known = (log_size == 8 && cap_log == 4) || ((log_size == 10 || log_size == 12) && cap_log == 5);
    if !known || keys.len() > 1 << log_size {
        return Err(keys.len());
    }
    let rows = rows(keys, 1 << log_size)?;
    let domain = 10 + ((log_size as u64) << 8) + (6 << 14) + (3 << 18);
    let mut level = vec![[0; 7]; 1 << 16];
    for k in 0..512 {
        let nodes = above_by_fours(leaves(&columns(&rows, log_size, k), domain, salt), 3, domain + 1, salt);
        place(&mut level, &nodes, 128 >> cap_log, k);
    }
    level = above_by_fours(level, (16 - cap_log) / 2, domain + 1, salt);
    if cap_log % 2 == 1 {
        level = above(&level, 2, domain + 1, salt);
    }
    let mut out = vec![keys.len() as u64];
    out.extend_from_slice(&joined(&level, 0, level.len()));
    Ok(out)
}
