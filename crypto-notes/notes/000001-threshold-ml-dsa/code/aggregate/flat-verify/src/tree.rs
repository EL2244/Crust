//! The trees of the commitments: rows and nodes hashed in batches, and the walk from opened rows up to a root.
//! The calls are those of moraine-flat.md, section 2, and the order of siblings is that of section 6.
use crate::oracle::Start;
use crate::oracle::tree_calls;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use alloc::vec::Vec;

/// The `count` indices from `first` on.
fn numbered(first: usize, count: usize) -> Vec<u32> {
    let mut at = Vec::with_capacity(count);
    for i in 0..count {
        at.push((first + i) as u32)
    }
    at
}
/// Hashes the rows of `width` words at the indices from `first` on; words past the last whole row are ignored.
pub fn leaves_from(start: &Start, tree: u8, first: usize, words: &[u64], width: usize) -> Vec<Digest> {
    tree_calls(start, tree, 0, &numbered(first, words.len() / width), words, width)
}
/// Hashes the nodes of a height over consecutive pairs of digests, at the indices from `first` on.
/// A last digest without a partner is ignored.
pub fn parents_of(start: &Start, tree: u8, height: usize, first: usize, below: &[Digest]) -> Vec<Digest> {
    let at = numbered(first, below.len() / 2);
    tree_calls(start, tree, height as u8, &at, below.as_flattened(), 2 * DIGEST)
}
/// Whether the index at place i is even and its sibling stands next.
fn has_sibling(at: &[u32], i: usize) -> bool {
    at[i] & 1 == 0 && i + 1 < at.len() && at[i + 1] == at[i] + 1
}
/// The parents of rising indices, and the count of indices whose sibling is not among them.
fn parents(at: &[u32]) -> (Vec<u32>, usize) {
    let (mut above, mut alone, mut i) = (Vec::with_capacity(at.len()), 0, 0);
    while i < at.len() {
        let both = has_sibling(at, i);
        above.push(at[i] >> 1);
        alone += !both as usize;
        i += 1 + both as usize
    }
    (above, alone)
}
/// Counts the digests that a proof sends beside the rows at rising positions.
/// Each one is a child that the opened rows leave open.
pub fn siblings(depth: usize, positions: &[u32]) -> usize {
    let (mut at, mut count) = (positions.to_vec(), 0);
    for _ in 0..depth {
        let (above, alone) = parents(&at);
        at = above;
        count += alone
    }
    count
}
/// Bounds the digests that up to `queries` positions can need, if they are at most half of the rows.
/// Positions spread out keep their paths apart longest, so they need the most siblings.
pub const fn most_siblings(depth: usize, queries: usize) -> usize {
    let (mut count, mut height) = (2, 1);
    while height < depth {
        let wide = 1 << (depth - height);
        count += if wide < queries { wide } else { queries };
        height += 1
    }
    count - queries
}
/// Whether the positions strictly rise.
fn rising(positions: &[u32]) -> bool {
    let mut ok = true;
    for i in 1..positions.len() {
        ok &= positions[i - 1] < positions[i]
    }
    ok
}
/// The siblings that the walk has not yet taken.
struct Sent<'a> {
    rest: &'a [u64],
}
impl<'a> Sent<'a> {
    /// The next digest, or None if the words have run out.
    fn hint(&mut self) -> Option<&'a [u64]> {
        let (w, rest) = self.rest.split_at_checked(DIGEST)?;
        self.rest = rest;
        Some(w)
    }
    /// The indices and words of the nodes above, with each open sibling taken from the sent words.
    fn paired(&mut self, at: &[u32], known: &[Digest]) -> Option<(Vec<u32>, Vec<u64>)> {
        let mut above = Vec::with_capacity(at.len());
        let mut pairs = Vec::with_capacity(2 * DIGEST * at.len());
        let mut i = 0;
        while i < at.len() {
            let both = has_sibling(at, i);
            let other = if both { &known[i + 1][..] } else { self.hint()? };
            above.push(at[i] >> 1);
            if at[i] & 1 == 0 {
                pairs.extend_from_slice(&known[i]);
                pairs.extend_from_slice(other)
            } else {
                pairs.extend_from_slice(other);
                pairs.extend_from_slice(&known[i])
            }
            i += 1 + both as usize
        }
        Some((above, pairs))
    }
    /// Climbs from the digests of the rows to node 0, which all sent words must have served.
    fn climb(
        &mut self,
        start: &Start,
        (tree, depth): (u8, usize),
        rows: (&[u32], Vec<Digest>),
    ) -> Option<Digest> {
        let (mut at, mut known) = (rows.0.to_vec(), rows.1);
        for height in 1..depth + 1 {
            let (above, pairs) = self.paired(&at, &known)?;
            at = above;
            known = tree_calls(start, tree, height as u8, &at, &pairs, 2 * DIGEST)
        }
        if at.len() == 1 && at[0] == 0 && self.rest.is_empty() { Some(known[0]) } else { None }
    }
}
/// Computes the root above the rows at the given positions, taking the sent siblings height by height, by rising index.
/// Returns None unless the positions strictly rise, the rows match them, every sibling is used and the walk ends at node 0.
pub fn root(
    start: &Start,
    tree: u8,
    depth: usize,
    positions: &[u32],
    rows: &[u64],
    width: usize,
    siblings: &[u64],
) -> Option<Digest> {
    if !rising(positions) || rows.len() != positions.len() * width {
        return None;
    }
    let known = tree_calls(start, tree, 0, positions, rows, width);
    Sent { rest: siblings }.climb(start, (tree, depth), (positions, known))
}
