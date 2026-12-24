//! The last challenge: grinding for it, and the tree nodes that it selects.

use crate::hash::{self, Chall2, Digest};
use crate::params::{DEGREE, Params, Variant};
use tf_core::Gf128;
use tf_core::shake::Shake128;

/// A last challenge whose grinding bits are zero. It is public, and nothing here is constant-time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chall3 {
    params: Params,
    bits: u128,
}

impl Chall3 {
    /// The challenge with these bytes, if its grinding bits are zero.
    pub fn from_bytes(params: &Params, bytes: [u8; 16]) -> Option<Self> {
        let bits = u128::from_le_bytes(bytes);
        if bits >> params.n_delta() == 0 { Some(Self { params: *params, bits }) } else { None }
    }

    /// The encoding.
    pub fn to_bytes(self) -> [u8; 16] {
        self.bits.to_le_bytes()
    }

    /// The challenge as an integer below `2^n_delta`.
    pub fn bits(self) -> u128 {
        self.bits
    }

    /// The hidden leaf of vector `i` (Fig. 5.7).
    pub fn hidden_leaf(self, i: usize) -> usize {
        (self.bits >> self.params.columns(i).start) as usize % self.params.vector_leaves(i)
    }

    /// The nodes that an opening reveals, in the order of the signature, which is decreasing.
    pub fn revealed_nodes(self) -> Vec<usize> {
        let params = &self.params;
        // A queue of hidden nodes in decreasing order, which starts with the leaves.
        let mut queue: Vec<usize> = Vec::with_capacity(params.n_delta() + 2 * params.tau);
        for i in 0..params.tau {
            let mut node = params.leaf_node(i, self.hidden_leaf(i));
            for place in 0..i {
                if queue[place] < node {
                    std::mem::swap(&mut queue[place], &mut node);
                }
            }
            queue.push(node);
        }
        // Every parent precedes every leaf, so appending parents keeps the order.
        let (mut revealed, mut front) = (Vec::with_capacity(params.n_delta()), 0);
        while queue[front] != 0 {
            let node = queue[front];
            let sibling = ((node + 1) ^ 1) - 1;
            queue.push((node - 1) / 2);
            if queue[front + 1] == sibling {
                front += 2;
            } else {
                revealed.push(sibling);
                front += 1;
            }
        }
        revealed
    }

    /// For each node, whether it is a hidden leaf or an ancestor of one.
    pub fn hidden_nodes(self) -> Vec<bool> {
        let mut hidden = vec![false; self.params.nodes()];
        hidden[0] = true;
        for i in 0..self.params.tau {
            let mut node = self.params.leaf_node(i, self.hidden_leaf(i));
            while node != 0 {
                hidden[node] = true;
                node = (node - 1) / 2;
            }
        }
        hidden
    }

    /// Whether the opening has at most `t_open` nodes.
    pub fn fits(self) -> bool {
        self.revealed_nodes().len() <= self.params.t_open
    }

    /// Picks the commitments of the hidden leaves out of all leaf commitments.
    pub fn hidden_commitments(self, leaf_commitments: &[u8]) -> Vec<u8> {
        let width = self.params.leaf_commitment_bytes();
        let mut hidden = vec![0; self.params.tau * width];
        for i in 0..self.params.tau {
            let leaf = self.params.leaf_index(i, self.hidden_leaf(i));
            hidden[i * width..(i + 1) * width]
                .copy_from_slice(&leaf_commitments[leaf * width..(leaf + 1) * width]);
        }
        hidden
    }
}

/// `H_2^3` with everything but the counter absorbed.
pub struct LastHash(Shake128);

impl LastHash {
    /// Only FAEST′ hashes `mu` here. In v3 it is already part of the first challenge.
    pub fn new(variant: Variant, chall2: &Chall2, a: &[Gf128; DEGREE], mu: &Digest) -> Self {
        let mut sponge = Shake128::new();
        sponge.absorb(chall2).absorb(&hash::encode(a));
        if variant == Variant::Prime {
            sponge.absorb(mu);
        }
        Self(sponge)
    }

    /// The output for one counter.
    pub fn output(&self, ctr: u32) -> [u8; 16] {
        self.0.clone().absorb(&ctr.to_le_bytes()).absorb(&[hash::CHALL3]).finish().bytes()
    }

    /// The outputs for the eight counters from `first` on.
    fn outputs(&self, first: u32) -> [[u8; 16]; 8] {
        let mut tails = [[hash::CHALL3; 5]; 8];
        for i in 0..8 {
            tails[i][..4].copy_from_slice(&(first + i as u32).to_le_bytes());
        }
        let mut sponges = self.0.times8();
        sponges
            .absorb([&tails[0], &tails[1], &tails[2], &tails[3], &tails[4], &tails[5], &tails[6], &tails[7]]);
        sponges.finish()
    }

    /// The first counter whose output `accept` takes, with what it returned.
    pub fn search<T>(&self, mut accept: impl FnMut([u8; 16]) -> Option<T>) -> Option<(u32, T)> {
        (0..=u32::MAX).step_by(8).find_map(|first| {
            (first..=first + 7)
                .zip(self.outputs(first))
                .find_map(|(ctr, output)| Some((ctr, accept(output)?)))
        })
    }

    /// The first counter that the verifier accepts, with its challenge.
    pub fn grind(&self, params: &Params) -> Option<(u32, Chall3)> {
        let (mut found, mut group) = (None, 0);
        while found.is_none() && group < 1 << 29 {
            found = first_accepted(params, 8 * group, &self.outputs(8 * group));
            group += 1;
        }
        found
    }
}

/// The first of eight outputs that the verifier accepts, where `first` is the counter of the first.
fn first_accepted(params: &Params, first: u32, outputs: &[[u8; 16]; 8]) -> Option<(u32, Chall3)> {
    let (mut found, mut i) = (None, 0);
    while found.is_none() && i < 8 {
        if let Some(chall3) = Chall3::from_bytes(params, outputs[i])
            && chall3.fits()
        {
            found = Some((first + i as u32, chall3));
        }
        i += 1;
    }
    found
}
