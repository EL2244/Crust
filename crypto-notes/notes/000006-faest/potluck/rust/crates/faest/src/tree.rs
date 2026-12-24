//! The batched all-but-one vector commitment (Section 5.2).

use crate::Params;
use crate::challenge::Chall3;
use crate::hash::{self, Iv};
use tf_core::{Gf128, aes, ct};

/// The PRG tweak that derives `u_hi` from the root. Node `n` is expanded under tweak `n`.
pub const U_HI_TWEAK: u32 = (1 << 31) - 1;

/// The PRG tweak of the leaf commitments of vector `i`.
pub fn leaf_tweak(params: &Params, i: usize) -> u32 {
    (params.leaves() - 1 + i) as u32
}

/// The PRG tweak of the VOLE streams of vector `i`.
pub fn stream_tweak(i: usize) -> u32 {
    (1 << 31) + i as u32
}

/// The plaintext of block `counter` of the PRG (Fig. 3.6): the counter is added to the first
/// 32-bit word of `iv` and the tweak to the last.
#[inline]
pub fn prg_input(iv: &Iv, tweak: u32, counter: u32) -> Gf128 {
    Gf128::from_bytes(*iv).add_words([counter, 0, 0, tweak])
}

/// The first `N` blocks of the PRG.
#[inline]
pub fn prg<const N: usize>(seed: Gf128, iv: &Iv, tweak: u32) -> [Gf128; N] {
    let mut blocks = [Gf128::ZERO; N];
    for counter in 0..N {
        blocks[counter] = prg_input(iv, tweak, counter as u32);
    }
    aes::encrypt_once(seed, blocks)
}

/// `seed * key` in GF(2^384), the part of a non-Even-Mansour leaf commitment that is linear in the seed.
pub fn leaf_hash(seed: Gf128, key: &[u8; 48]) -> [Gf128; 3] {
    let key = hash::decode::<3>(key);
    let (a, b, c) = (seed.carryless_mul(key[0]), seed.carryless_mul(key[1]), seed.carryless_mul(key[2]));
    let overflow = c[1].carryless_mul(Gf128::new(0x100d));
    [a[0] ^ overflow[0], a[1] ^ b[0] ^ overflow[1], b[1] ^ c[0]]
}

/// What a signature reveals of the tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// See [`Chall3::hidden_commitments`].
    pub hidden_commitments: Vec<u8>,
    /// The values of [`Chall3::revealed_nodes`], without padding.
    pub nodes: Vec<Gf128>,
}

/// An expanded tree. In the verifier's copy, hidden nodes and seeds are zero.
pub struct Tree {
    /// Every node.
    pub nodes: Vec<Gf128>,
    /// The VOLE seed of every leaf, in the order of [`Params::leaf_index`].
    pub seeds: Vec<Gf128>,
    /// The commitment of every leaf, in the same order.
    pub leaf_commitments: Vec<u8>,
}

impl Tree {
    /// BAVC.Commit (Fig. 5.4), except for [`hash::commitment`].
    pub fn expand(params: &Params, root: Gf128, iv: &Iv) -> Self {
        let mut nodes = vec![Gf128::ZERO; params.nodes()];
        nodes[0] = root;
        Self::complete(params, nodes, iv, &vec![false; params.nodes()])
    }

    /// BAVC.Open (Fig. 5.4), without the limit on the number of nodes.
    pub fn open(&self, chall3: Chall3) -> Opening {
        let revealed = chall3.revealed_nodes();
        let mut nodes = Vec::with_capacity(revealed.len());
        for i in 0..revealed.len() {
            nodes.push(self.nodes[revealed[i]]);
        }
        Opening { hidden_commitments: chall3.hidden_commitments(&self.leaf_commitments), nodes }
    }

    /// BAVC.Reconstruct (Fig. 5.5). Panics if the opening is shorter than `chall3` determines.
    pub fn reconstruct(params: &Params, opening: &Opening, chall3: Chall3, iv: &Iv) -> Self {
        let (mut nodes, revealed) = (vec![Gf128::ZERO; params.nodes()], chall3.revealed_nodes());
        for i in 0..revealed.len() {
            nodes[revealed[i]] = opening.nodes[i];
        }
        let mut tree = Self::complete(params, nodes, iv, &chall3.hidden_nodes());
        let width = params.leaf_commitment_bytes();
        for i in 0..params.tau {
            let leaf = params.leaf_index(i, chall3.hidden_leaf(i));
            tree.seeds[leaf] = Gf128::ZERO;
            tree.leaf_commitments[leaf * width..(leaf + 1) * width]
                .copy_from_slice(&opening.hidden_commitments[i * width..(i + 1) * width]);
        }
        tree
    }

    /// Expands the inner nodes that are not hidden and commits to every leaf (Fig. 5.3).
    fn complete(params: &Params, mut nodes: Vec<Gf128>, iv: &Iv, hidden: &[bool]) -> Self {
        for node in 0..params.leaves() - 1 {
            if !hidden[node] {
                let children = prg::<2>(nodes[node], iv, node as u32);
                nodes[2 * node + 1] = children[0];
                nodes[2 * node + 2] = children[1];
            }
        }
        let key = hash::leaf_key(iv);
        let mut seeds = Vec::with_capacity(params.leaves());
        let mut leaf_commitments = Vec::with_capacity(params.leaves() * params.leaf_commitment_bytes());
        for i in 0..params.tau {
            let tweak = leaf_tweak(params, i);
            for j in 0..params.vector_leaves(i) {
                let leaf = nodes[params.leaf_node(i, j)];
                if params.even_mansour {
                    let blocks = prg::<2>(leaf, iv, tweak);
                    seeds.push(leaf);
                    for block in 0..2 {
                        leaf_commitments.extend_from_slice(&blocks[block].to_bytes());
                    }
                } else {
                    let blocks = prg::<4>(leaf, iv, tweak);
                    let hashed = leaf_hash(blocks[0], &key);
                    seeds.push(blocks[0]);
                    for block in 0..3 {
                        leaf_commitments.extend_from_slice(&(hashed[block] ^ blocks[block + 1]).to_bytes());
                    }
                }
            }
        }
        Self { nodes, seeds, leaf_commitments }
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        ct::wipe(&mut self.nodes);
        ct::wipe(&mut self.seeds);
    }
}
