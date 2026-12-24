//! The form in which a presignature holds the tree.
//!
//! The box shares `encode(nodes)` among the signers. Once the challenge is known, they apply the linear
//! map [`release`](NodeCode::release) to their shares. The value that the results reconstruct depends
//! only on the revealed nodes, and determines them.
//! `docs/protocols/node-sketch.md` has the argument.

use faest::challenge::Chall3;
use faest::hash::Iv;
use faest::{Params, tree};
use std::iter::successors;
use std::ops::Range;
use tf_core::{BitMatrix, Gf128, ct};

/// A GF(2^128)-linear encoding of the tree's nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeCode {
    /// Every node but the root: 74 kB for the fast parameter sets and 721 kB for the short ones.
    Table,
    /// A few Reed-Solomon syndromes for each layer of the tree: about 4.3 kB for every set.
    Sketch,
}

impl tf_core::guard::Spare for NodeCode {}

impl NodeCode {
    /// Every code with its name.
    pub const ALL: [(&str, Self); 2] = [("table", Self::Table), ("sketch", Self::Sketch)];

    /// The byte that names this code in hashes and files.
    pub(crate) fn id(self) -> u8 {
        self as u8
    }

    pub(crate) fn from_id(id: u8) -> Option<Self> {
        Self::ALL.into_iter().map(|(_, code)| code).find(|code| code.id() == id)
    }

    /// The number of field elements in an encoding.
    pub(crate) fn rows(self, params: &Params) -> usize {
        match self {
            Self::Table => params.nodes() - 1,
            Self::Sketch => layers(params).iter().map(|layer| layer.rows.len()).sum(),
        }
    }

    /// The encoding of `nodes`, whose row `n - 1` is node `n`.
    pub(crate) fn encode(self, params: &Params, nodes: &BitMatrix) -> BitMatrix {
        if self == Self::Table {
            return nodes.clone();
        }
        let nodes = nodes.to_elements();
        BitMatrix::from_elements(&Vec::from_iter(
            layers(params).iter().flat_map(|layer| layer.sketch(&nodes)),
        ))
    }

    /// One element for each node that `chall3` reveals, from an encoding or a share of one. `fetch`
    /// supplies the listed rows of it.
    ///
    /// Releasing shares under two challenges, or under the wrong code, reveals the signing key.
    pub(crate) fn release(
        self,
        params: &Params,
        chall3: Chall3,
        fetch: impl FnOnce(Vec<usize>) -> Vec<Gf128>,
    ) -> Vec<Gf128> {
        if self == Self::Table {
            return fetch(chall3.revealed_nodes().into_iter().map(|node| node - 1).collect());
        }
        let (mut sketch, hidden) = (fetch((0..self.rows(params)).collect()), chall3.hidden_nodes());
        let mut released = Vec::new();
        for layer in layers(params) {
            released.extend(
                layer.filters(&hidden).iter().map(|filter| filter.apply(&sketch[layer.rows.clone()])),
            );
        }
        ct::wipe(&mut sketch);
        released.reverse();
        released
    }

    /// The revealed nodes, from the release of the encoding itself.
    pub(crate) fn recover(
        self,
        params: &Params,
        chall3: Chall3,
        iv: &Iv,
        mut released: Vec<Gf128>,
    ) -> Vec<Gf128> {
        if self == Self::Table {
            return released;
        }
        let (mut nodes, hidden) = (vec![Gf128::ZERO; params.nodes() - 1], chall3.hidden_nodes());
        let mut remaining = released.iter_mut().rev();
        for layer in layers(params) {
            for parent in layer.parents.clone().filter(|&parent| !hidden[parent]) {
                [nodes[2 * parent], nodes[2 * parent + 1]] = tree::prg(nodes[parent - 1], iv, parent as u32);
            }
            let (known, filters) = (layer.sketch(&nodes), layer.filters(&hidden));
            // One inversion serves the whole layer.
            let inverse = filters.iter().fold(Gf128::ONE, |product, filter| product * filter.gain).inverse();
            for (filter, value) in filters.iter().zip(&mut remaining) {
                let others = filters.iter().filter(|other| other.node != filter.node);
                *value =
                    others.fold((*value ^ filter.apply(&known)) * inverse, |value, other| value * other.gain);
                nodes[filter.node - 1] = *value;
            }
        }
        released
    }
}

/// `1, x, x^2, ...`, which are distinct: the evaluation points of a layer's nodes.
fn points() -> impl Iterator<Item = Gf128> {
    successors(Some(1), |point: &u128| Some((point << 1) ^ (0x87 * (point >> 127)))).map(Gf128::new)
}

/// Consecutive inner nodes of which none descends from another, so that at most `tau` are hidden.
struct Layer {
    parents: Range<usize>,
    /// Its part of the sketch: two elements for each parent that can be hidden at once.
    rows: Range<usize>,
}

/// All inner nodes, from the root down.
fn layers(params: &Params) -> Vec<Layer> {
    let mut end = 0;
    let layer = |height: u32| {
        let [first, next] = [height + 1, height].map(|height| params.leaves().div_ceil(1 << height) - 1);
        let start = end;
        end += 2 * (next - first).min(params.tau());
        Layer { parents: first..next, rows: start..end }
    };
    (0..params.leaves().next_power_of_two().ilog2()).rev().map(layer).collect()
}

impl Layer {
    /// Element `2 j + b` is the sum, over the parents, of child `b` times the `j`-th power of the
    /// parent's point. `nodes[n - 1]` is node `n`.
    fn sketch(&self, nodes: &[Gf128]) -> Vec<Gf128> {
        let mut sums = vec![[Gf128::ZERO; 2]; self.rows.len() / 2];
        let steps: Vec<_> = points().take(sums.len()).collect();
        // The j-th power of point i is the i-th power of point j, so Horner's rule applies.
        for &[left, right] in nodes.as_chunks().0[self.parents.clone()].iter().rev() {
            for (sum, &step) in sums.iter_mut().zip(&steps) {
                *sum = [(sum[0] * step) ^ left, (sum[1] * step) ^ right];
            }
        }
        sums.into_flattened()
    }

    /// A filter for each revealed child of this layer, in increasing order.
    fn filters(&self, hidden: &[bool]) -> Vec<Filter> {
        let parents: Vec<_> =
            self.parents.clone().zip(points()).filter(|&(parent, _)| hidden[parent]).collect();
        assert!(2 * parents.len() <= self.rows.len());
        // The product of Z + point over the hidden parents, highest degree first.
        let mut product = vec![Gf128::ONE];
        for &(_, point) in &parents {
            product.push(Gf128::ZERO);
            (1..product.len()).rev().for_each(|j| product[j] = product[j] ^ (product[j - 1] * point));
        }
        let filter = |&(parent, point): &(usize, Gf128)| {
            let node = (2 * parent + 1..=2 * parent + 2).find(|&child| !hidden[child])?;
            // Divide out this parent's factor, and evaluate the quotient at its point.
            let (mut coefficients, mut carry, mut gain) =
                (vec![Gf128::ZERO; parents.len()], Gf128::ZERO, Gf128::ZERO);
            for (coefficient, &term) in coefficients.iter_mut().rev().zip(&product) {
                carry = (carry * point) ^ term;
                (*coefficient, gain) = (carry, (gain * point) ^ carry);
            }
            Some(Filter { node, coefficients, gain })
        };
        parents.iter().filter_map(filter).collect()
    }
}

/// For one revealed node, the polynomial that vanishes at the other hidden parents of its layer.
struct Filter {
    node: usize,
    /// Lowest degree first.
    coefficients: Vec<Gf128>,
    /// Its value at the node's own parent, which is not zero.
    gain: Gf128,
}

impl Filter {
    /// `gain` times the node, plus multiples of nodes whose parents are not hidden.
    fn apply(&self, sketch: &[Gf128]) -> Gf128 {
        let same_side = sketch[(self.node - 1) % 2..].iter().step_by(2);
        self.coefficients
            .iter()
            .zip(same_side)
            .fold(Gf128::ZERO, |sum, (&weight, &term)| sum ^ (weight * term))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use faest::tree::Tree;
    use tf_core::Prg;

    #[test]
    fn a_release_determines_the_revealed_nodes_and_ignores_the_hidden_ones() {
        let mut coins = Prg::new([6; 32]);
        for (params, (_, code)) in Params::ALL.into_iter().flat_map(|p| NodeCode::ALL.map(|code| (p, code))) {
            let iv = coins.bytes();
            let tree = Tree::expand(params, coins.gf128(), &iv);
            // The first two challenges hide neighbouring leaves, at either end of the tree.
            for bits in [0, u128::MAX].into_iter().chain(coins.blocks::<20>().map(Gf128::to_u128)) {
                let chall3 = Chall3::from_bytes(params, (bits >> params.w_grind()).to_le_bytes()).unwrap();
                let release = |nodes: &[Gf128]| {
                    let encoding = code.encode(params, &BitMatrix::from_elements(&nodes[1..]));
                    assert_eq!(encoding.rows(), code.rows(params));
                    code.release(params, chall3, |rows| encoding.select_rows(rows).to_elements())
                };
                let released = release(&tree.nodes);
                let mut scrambled = tree.nodes.clone();
                for i in 0..params.tau() {
                    let leaf = params.leaf_node(i, chall3.hidden_leaf(i));
                    successors(Some(leaf), |node| Some(node.checked_sub(1)? / 2))
                        .for_each(|node| scrambled[node] = coins.gf128());
                }
                assert_eq!(release(&scrambled), released);
                assert_eq!(code.recover(params, chall3, &iv, released), tree.open(chall3).nodes);
            }
        }
    }

    #[test]
    fn layers_cover_the_inner_nodes_and_have_distinct_points() {
        for params in Params::ALL {
            let layers = layers(params);
            assert!(layers.iter().flat_map(|layer| layer.parents.clone()).eq(0..params.leaves() - 1));
            assert!(layers.iter().all(|layer| 2 * layer.parents.start + 1 >= layer.parents.end));
            assert!(points().skip(1).take(params.leaves()).all(|point| point != Gf128::ONE));
            assert_eq!(NodeCode::Sketch.rows(params), if params.tau() == 17 { 272 } else { 262 });
        }
    }
}
