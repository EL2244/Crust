//! Seed trees (Section C) and the VOLE values of a copy (Section F.1).

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::wire::*;
use std::sync::OnceLock;

/// The hidden seed of each lane.
pub type Delta = [u8; LANES];
pub const DELTA_BYTES: usize = (LANES * LOG_SEEDS).div_ceil(8);
const LEAVES: usize = LANES * SEEDS;

/// The shape of the tree. The root is node 1, and the children of an inner node are neighbors.
struct Layout {
    parent: Vec<usize>,
    /// the left child, or 0 at a leaf
    child: Vec<usize>,
    /// the inner nodes of each depth
    depths: Vec<Vec<usize>>,
    /// the node of seed (j, y), at j * SEEDS + y
    leaf: Vec<usize>,
}

fn layout() -> &'static Layout {
    static LAYOUT: OnceLock<Layout> = OnceLock::new();
    LAYOUT.get_or_init(|| {
        let nodes = 2 * LEAVES;
        let mut t = Layout { parent: vec![0; nodes], child: vec![0; nodes], depths: vec![], leaf: vec![0; LEAVES] };
        // (node, range of y, range of lanes); the top levels split y, the others the lanes
        let (mut level, mut next) = (vec![(1, 0..SEEDS, 0..LANES)], 2);
        while !level.is_empty() {
            let (mut below, mut inner) = (vec![], vec![]);
            for (node, y, j) in level {
                if y.len() == 1 && j.len() == 1 {
                    t.leaf[j.start * SEEDS + y.start] = node;
                    continue;
                }
                if y.len() > 1 {
                    let mid = y.start + y.len() / 2;
                    below.extend([(next, y.start..mid, j.clone()), (next + 1, mid..y.end, j)]);
                } else {
                    let mid = j.start + j.len().div_ceil(2);
                    below.extend([(next, y.clone(), j.start..mid), (next + 1, y, mid..j.end)]);
                }
                (t.child[node], t.parent[next], t.parent[next + 1]) = (next, node, node);
                inner.push(node);
                next += 2;
            }
            t.depths.push(inner);
            level = below;
        }
        t
    })
}

fn hidden(delta: &Delta, j: usize) -> usize {
    j * SEEDS + delta[j] as usize
}

/// The least set of nodes that covers exactly the leaves off delta.
pub fn copath(delta: &Delta) -> Vec<usize> {
    let t = layout();
    let (mut on_path, mut path) = ([false; 2 * LEAVES], vec![]);
    for j in 0..LANES {
        let mut node = t.leaf[hidden(delta, j)];
        while node > 1 && !on_path[node] {
            on_path[node] = true;
            path.push(node);
            node = t.parent[node];
        }
    }
    path.iter().map(|node| node ^ 1).filter(|&sibling| !on_path[sibling]).collect()
}

pub fn pack_delta(delta: &Delta) -> Vec<u8> {
    let mut b = vec![0; DELTA_BYTES];
    for i in 0..LANES * LOG_SEEDS {
        b[i / 8] |= (delta[i / LOG_SEEDS] >> (i % LOG_SEEDS) & 1) << (i % 8);
    }
    b
}

/// Reads delta from the low bits of b.
pub fn unpack_delta(b: &[u8]) -> Delta {
    let mut delta = [0; LANES];
    for i in 0..LANES * LOG_SEEDS {
        delta[i / LOG_SEEDS] |= (b[i / 8] >> (i % 8) & 1) << (i % LOG_SEEDS);
    }
    delta
}

/// The lane values Enc(mu)_j, for j = 1, ..., tau.
pub fn encode(mu: &[L]) -> [L; LANES] {
    std::array::from_fn(|j| horner(&mu[..3], fp(j as u64 + 1)))
}

/// A tree, whole or opened.
#[derive(Clone)]
pub struct SeedTree {
    pub iv: Digest,
    nodes: Vec<Digest>,
    /// the seeds (j, y) that are known
    known: Vec<usize>,
    com: Vec<Digest>,
}

impl SeedTree {
    pub fn from_root(iv: Digest, root: Digest) -> SeedTree {
        SeedTree::from_nodes(iv, &[(1, root)])
    }

    /// Expands the given nodes, and commits to the seeds below them.
    pub fn from_nodes(iv: Digest, given: &[(usize, Digest)]) -> SeedTree {
        let t = layout();
        let (mut nodes, mut have) = (vec![NO_DIGEST; 2 * LEAVES], vec![false; 2 * LEAVES]);
        for &(node, x) in given {
            (nodes[node], have[node]) = (x, true);
        }
        for depth in &t.depths {
            let inner: Vec<(usize, Digest)> = depth.iter().filter(|&&n| have[n]).map(|&n| (n, nodes[n])).collect();
            let input = |i: usize| (inner[i].0 as u32, join(&inner[i].1, &NO_DIGEST));
            blocks(&iv, Type::Node, inner.len(), input, |i, o| {
                let c = t.child[inner[i].0];
                (nodes[c], nodes[c + 1]) = (first_half(&o), [o[4], o[5], o[6], o[7]]);
                (have[c], have[c + 1]) = (true, true);
            });
        }
        let known: Vec<usize> = (0..LEAVES).filter(|&s| have[t.leaf[s]]).collect();
        let mut com = vec![NO_DIGEST; LEAVES];
        let input = |i: usize| (known[i] as u32, join(&nodes[t.leaf[known[i]]], &NO_DIGEST));
        blocks(&iv, Type::Com, known.len(), input, |i, o| com[known[i]] = first_half(&o));
        SeedTree { iv, nodes, known, com }
    }

    pub fn hc(&self) -> Digest {
        hash(Type::Hc, 0, &[bytes(&self.iv), bytes(&self.com)])
    }

    /// For each lane, the sums of r_jy and of y r_jy over the known seeds.
    pub fn sums(&self, label: u8) -> ([L; LANES], [L; LANES]) {
        let t = layout();
        let (mut plain, mut weighted) = ([[0u128; 2]; LANES], [[0u128; 2]; LANES]);
        let input =
            |i: usize| (self.known[i] as u32, join(&self.nodes[t.leaf[self.known[i]]], &[label as u64, 0, 0, 0]));
        blocks(&self.iv, Type::Stream, self.known.len(), input, |i, o| {
            let (j, y) = (self.known[i] / SEEDS, self.known[i] % SEEDS);
            for c in 0..2 {
                let r = reduce192(&o[3 * c..]) as u128;
                plain[j][c] += r;
                weighted[j][c] += r * y as u128;
            }
        });
        let field = |s: [[u128; 2]; LANES]| s.map(|x| L(reduce(x[0]), reduce(x[1])));
        (field(plain), field(weighted))
    }

    /// The corrections C and the values V of a note on a whole tree.
    pub fn commit(&self, label: u8, mu: &[L; 3]) -> ([L; LANES], [L; LANES]) {
        let ((t, weighted), code) = (self.sums(label), encode(mu));
        (std::array::from_fn(|j| code[j] - t[j]), weighted.map(|x| -x))
    }

    /// iv, the co-path and the commitments of the hidden seeds
    pub fn open(&self, delta: &Delta) -> Vec<u8> {
        let path = copath(delta).into_iter().map(|n| self.nodes[n]);
        let com = (0..LANES).map(|j| self.com[hidden(delta, j)]);
        bytes(&[self.iv].into_iter().chain(path).chain(com).collect::<Vec<_>>()).to_vec()
    }

    pub fn read_opening(r: &mut Reader, delta: &Delta) -> Res<SeedTree> {
        let (iv, path) = (r.words()?, copath(delta));
        if path.len() > COPATH {
            return Err("co-path too long");
        }
        let given: Vec<_> = path.iter().copied().zip(r.digests(path.len())?).collect();
        let mut tree = SeedTree::from_nodes(iv, &given);
        for j in 0..LANES {
            tree.com[hidden(delta, j)] = r.words()?;
        }
        Ok(tree)
    }

    /// The verifier's values q_j, on an opened tree.
    pub fn q(&self, delta: &Delta, label: u8, c: &[L]) -> [L; LANES] {
        let (plain, weighted) = self.sums(label);
        std::array::from_fn(|j| (plain[j] + c[j]) * delta[j] as u64 - weighted[j])
    }
}

/// The digest l of a copy.
pub fn copy_digest(hc: &Digest, label: u8, c: &[L]) -> Digest {
    hash(Type::Copy, 0, &[bytes(hc), &[label], bytes(c)])
}
