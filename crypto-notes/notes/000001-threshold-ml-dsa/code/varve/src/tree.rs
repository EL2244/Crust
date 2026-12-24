//! A Merkle tree over digests, filled with zero digests to a power of two. Node 1 is the top, and node i has
//! the children 2i and 2i + 1.
use crate::hash::node;
use crate::wire::{DIGEST, Digest};

fn width(count: usize) -> usize {
    let mut w = 1;
    while w < count {
        w *= 2;
    }
    w
}

/// All nodes over one leaf or more.
pub fn build(leaves: &[Digest]) -> Vec<Digest> {
    let w = width(leaves.len());
    let mut nodes = vec![[0; DIGEST]; 2 * w];
    for i in 0..leaves.len() {
        nodes[w + i] = leaves[i];
    }
    for k in 1..w {
        let i = w - k;
        nodes[i] = node(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes
}

/// The siblings of a leaf and of its ancestors, from below.
pub fn path(nodes: &[Digest], leaf: usize) -> Vec<Digest> {
    let mut out = Vec::new();
    let mut i = nodes.len() / 2 + leaf;
    while i > 1 {
        out.push(nodes[i ^ 1]);
        i /= 2;
    }
    out
}

/// The top that a path gives for this leaf of a tree over count leaves, if the path has the right length.
pub fn climb(count: usize, leaf: usize, digest: Digest, path: &[Digest]) -> Option<Digest> {
    let mut i = width(count) + leaf;
    let mut top = digest;
    for k in 0..path.len() {
        if i <= 1 {
            return None;
        }
        top = if i & 1 == 0 { node(&top, &path[k]) } else { node(&path[k], &top) };
        i /= 2;
    }
    if i == 1 { Some(top) } else { None }
}
