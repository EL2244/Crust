//! Binary Merkle tree in heap order with deduplicated multi-openings.
//! Node 1 is the root, node i has children 2i and 2i + 1, leaf x of n is node n + x.
//! Node i is hashed under the tag `tag + i`.

use crate::keccak::X4;
use crate::params::HW;
use crate::wire::digest_at;
use crate::xof::{hash2, hash4, Digest};
use alloc::vec::Vec;

#[inline(always)]
fn at(tag: u64, i: usize) -> u64 {
    tag.wrapping_add(i as u64)
}

fn node(tag: u64, i: usize, a: &Digest, b: &Digest) -> Digest {
    hash2(at(tag, i), a, b)
}

#[inline(always)]
fn gather(t: &[Digest], c: usize, w: usize) -> X4 {
    [t[c][w], t[c + 2][w], t[c + 4][w], t[c + 6][w]]
}

/// Nodes `i..i + 4` from their children.
fn node4(tag: u64, t: &[Digest], i: usize) -> [Digest; 4] {
    let c = 2 * i;
    let mut m = [[0u64; 4]; 2 * HW];
    let mut w = 0;
    while w < HW {
        m[w] = gather(t, c, w);
        m[HW + w] = gather(t, c + 1, w);
        w += 1;
    }
    hash4([at(tag, i), at(tag, i + 1), at(tag, i + 2), at(tag, i + 3)], &m)
}

/// Computes nodes 1..n of `t`, which has 2n entries and holds the leaves from n on. 4 divides n.
pub fn build(tag: u64, t: &mut [Digest]) {
    let mut i = t.len() / 2;
    while i > 4 {
        i -= 4;
        let d = node4(tag, t, i);
        t[i] = d[0];
        t[i + 1] = d[1];
        t[i + 2] = d[2];
        t[i + 3] = d[3];
    }
    t[3] = node(tag, 3, &t[6], &t[7]);
    t[2] = node(tag, 2, &t[4], &t[5]);
    t[1] = node(tag, 1, &t[2], &t[3]);
}

/// Nodes `w..2 w` of the subtree `t`; `tag` is shifted to the level's place in the whole tree. 4 divides w.
fn build_level(tag: u64, w: usize, t: &mut [Digest]) {
    let mut i = w;
    while i < 2 * w {
        let d = node4(tag, t, i);
        t[i] = d[0];
        t[i + 1] = d[1];
        t[i + 2] = d[2];
        t[i + 3] = d[3];
        i += 4;
    }
}

/// As `build`, for nodes 4 and up of the subtree `t`, in heap order, whose root is node `top` of the whole tree.
pub fn build_part(tag: u64, top: usize, t: &mut [Digest]) {
    let mut w = t.len() / 4;
    while w >= 4 {
        build_level(at(tag, (top - 1) * w), w, t);
        w /= 2;
    }
}

/// Copies nodes 4 and up of such a subtree to their places in the whole tree.
pub fn put_part(tree: &mut [Digest], top: usize, t: &[Digest]) {
    let mut w = 4;
    while w < t.len() {
        tree[top * w..(top + 1) * w].copy_from_slice(&t[w..2 * w]);
        w *= 2;
    }
}

fn push_digest(out: &mut Vec<u64>, d: &Digest) {
    out.extend_from_slice(d);
}

fn sibling(i: usize) -> usize {
    if i % 2 == 0 { i + 1 } else { i - 1 }
}

/// Whether entries `k` and `k + 1` are the two children of one node.
fn paired_ids(cur: &Vec<usize>, k: usize) -> bool {
    cur[k] % 2 == 0 && k + 1 < cur.len() && cur[k + 1] == cur[k] + 1
}

/// Appends the siblings that the nodes `cur` lack; returns their parents.
fn open_level(t: &[Digest], cur: &Vec<usize>, out: &mut Vec<u64>) -> Vec<usize> {
    let mut next = Vec::new();
    let mut k = 0;
    while k < cur.len() {
        let i = cur[k];
        if paired_ids(cur, k) {
            k += 2;
        } else {
            push_digest(out, &t[sibling(i)]);
            k += 1;
        }
        next.push(i / 2);
    }
    next
}

fn heap_ids(logn: u32, pos: &[usize]) -> Vec<usize> {
    let n = 1usize << logn;
    let mut cur = Vec::new();
    let mut k = 0;
    while k < pos.len() {
        cur.push(n + pos[k]);
        k += 1;
    }
    cur
}

/// Appends to `out` the siblings that open the ascending leaf positions `pos`:
/// level by level from the leaves up, left to right, HW words each.
pub fn open(t: &[Digest], logn: u32, pos: &[usize], out: &mut Vec<u64>) {
    let mut cur = heap_ids(logn, pos);
    let mut j = 0;
    while j < logn {
        cur = open_level(t, &cur, out);
        j += 1;
    }
}

fn paired(cur: &Vec<(usize, Digest)>, k: usize) -> bool {
    cur[k].0 % 2 == 0 && k + 1 < cur.len() && cur[k + 1].0 == cur[k].0 + 1
}

/// The parent of node `i` with value `a`; the sibling's value is at word `p` of `sibs`.
fn parent(tag: u64, i: usize, a: &Digest, sibs: &[u64], p: usize) -> Digest {
    let s = digest_at(&sibs[p..p + HW]);
    if i % 2 == 0 { node(tag, i / 2, a, &s) } else { node(tag, i / 2, &s, a) }
}

/// One level up. `p` counts the words of `sibs` already used. `None` if they run out.
fn root_level(
    tag: u64,
    cur: &Vec<(usize, Digest)>,
    sibs: &[u64],
    mut p: usize,
) -> Option<(Vec<(usize, Digest)>, usize)> {
    let mut next = Vec::new();
    let mut ok = true;
    let mut k = 0;
    while k < cur.len() {
        let (i, a) = cur[k];
        if paired(cur, k) {
            next.push((i / 2, node(tag, i / 2, &a, &cur[k + 1].1)));
            k += 2;
        } else if sibs.len() - p >= HW {
            next.push((i / 2, parent(tag, i, &a, sibs, p)));
            p += HW;
            k += 1;
        } else {
            ok = false;
            k = cur.len();
        }
    }
    if ok { Some((next, p)) } else { None }
}

fn heap_leaves(logn: u32, pos: &[usize], leaves: &[Digest]) -> Vec<(usize, Digest)> {
    let n = 1usize << logn;
    let mut cur = Vec::new();
    let mut k = 0;
    while k < pos.len() {
        cur.push((n + pos[k], leaves[k]));
        k += 1;
    }
    cur
}

/// The root that the leaves at `pos` and the siblings give; `None` unless `sibs` is used up exactly.
pub fn root(tag: u64, logn: u32, pos: &[usize], leaves: &[Digest], sibs: &[u64]) -> Option<Digest> {
    let mut cur = heap_leaves(logn, pos, leaves);
    let mut p = 0;
    let mut ok = true;
    let mut j = 0;
    while j < logn {
        match root_level(tag, &cur, sibs, p) {
            Some((next, q)) => {
                cur = next;
                p = q;
                j += 1;
            }
            None => {
                ok = false;
                j = logn;
            }
        }
    }
    if ok && cur.len() == 1 && p == sibs.len() { Some(cur[0].1) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_siblings_give_no_root() {
        let leaf = [1; HW];
        assert_eq!(root(5, 1, &[0], &[leaf], &[]), None);
        assert_eq!(root(5, 1, &[0], &[leaf], &leaf), Some(node(5, 1, &leaf, &leaf)));
        // The first pair is complete. The third leaf is missing its sibling.
        assert_eq!(root_level(5, &alloc::vec![(4, leaf), (5, leaf), (6, leaf)], &[], 0), None);
    }

    #[test]
    fn entry_0_is_no_node() {
        for n in [4, 8, 12, 16] {
            let mut t = alloc::vec![[7; HW]; 2 * n];
            build(5, &mut t);
            assert_eq!(t[0], [7; HW]);
            (1..n).for_each(|i| assert_eq!(t[i], node(5, i, &t[2 * i], &t[2 * i + 1])));
        }
    }
}
