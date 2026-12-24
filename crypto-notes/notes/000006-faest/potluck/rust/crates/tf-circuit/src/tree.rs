//! The seed tree and the expansion of its leaves (FAEST v3, Figs. 5.3, 5.4 and 5.6), for a batch of
//! trees that share their rounds.

use crate::aes::{self, Stream};
use crate::owf::Encryption;
use crate::rounds::RoundPrice;
use faest::hash::{self, Iv};
use faest::params::N_MASK;
use faest::{Params, tree};
use std::iter::repeat_n;
use tf_core::{BitMatrix, Gf128};
use tf_mpc::sboxes::{self, Direct, Sboxes, State};
use tf_mpc::{Abb, Result, Shared};

/// One value for each of some nodes, in every tree of the batch.
#[derive(Clone)]
struct Table {
    nodes: Vec<usize>,
    /// With `batch` trees, row `batch * i + t` belongs to `nodes[i]` in tree `t`.
    values: Shared,
}

impl Table {
    fn join(tables: &[Self]) -> Self {
        Self {
            nodes: tables.iter().flat_map(|table| &table.nodes).copied().collect(),
            values: Shared::stack(&tables.iter().map(|table| &table.values).collect::<Vec<_>>()),
        }
    }

    fn batch(&self) -> usize {
        self.values.rows() / self.nodes.len()
    }

    /// The entries of the nodes that `keep` accepts, if there are any.
    fn filter(&self, keep: impl Fn(usize) -> bool) -> Option<Self> {
        let (kept, nodes): (Vec<usize>, Vec<usize>) =
            self.nodes.iter().enumerate().filter(|&(_, &node)| keep(node)).unzip();
        let batch = self.batch();
        let rows: Vec<_> = kept.iter().flat_map(|i| batch * i..batch * (i + 1)).collect();
        (!nodes.is_empty()).then(|| Self { nodes, values: self.values.select_rows(rows.iter().copied()) })
    }

    /// The children of these nodes, given the two PRG blocks of each row.
    fn children(&self, pairs: &Shared) -> Self {
        Self::join(&[0, 1].map(|side| Self {
            nodes: self.nodes.iter().map(|node| 2 * node + 1 + side).collect(),
            values: pairs.slice_lanes(128 * side..128 * (side + 1)),
        }))
    }

    /// One matrix per tree, with a row for each of `order`, which lists exactly this table's nodes.
    fn into_trees(self, order: &[usize]) -> Vec<Shared> {
        assert_eq!(order.len(), self.nodes.len());
        let batch = self.batch();
        let mut first_row = vec![None; self.nodes.iter().max().map_or(0, |last| last + 1)];
        self.nodes.iter().enumerate().for_each(|(i, &node)| first_row[node] = Some(batch * i));
        let rows: Vec<_> = order.iter().map(|&node| first_row[node].expect("a node of this table")).collect();
        (0..batch).map(|t| self.values.select_rows(rows.iter().map(|row| row + t))).collect()
    }
}

/// A batch of partly expanded trees.
#[derive(Clone)]
struct Growth {
    /// The nodes so far. Only those of the last table can still have children to come.
    levels: Vec<Table>,
    u_hi: Option<Shared>,
    /// The commitments and the streams.
    leaves: Option<[Table; 2]>,
}

impl State for Growth {
    fn secrets(&mut self) -> Vec<&mut Shared> {
        let tables = self.levels.iter_mut().chain(self.leaves.iter_mut().flatten());
        tables.map(|table| &mut table.values).chain(&mut self.u_hi).collect()
    }
}

/// An expanded tree. Leaves are in the order of [`Params::leaf_index`].
pub struct Tree {
    /// Every node.
    pub nodes: Shared,
    /// The commitment of every leaf.
    pub leaf_commitments: Shared,
    /// The VOLE stream of every leaf.
    pub streams: Shared,
    /// The high part of every mask, `N_MASK` by `w_grind`.
    pub u_hi: Shared,
}

/// Samples one secret root per IV and expands it, and completes `encryption` in the same rounds.
pub fn expand(
    abb: &mut dyn Abb,
    params: &Params,
    price: RoundPrice,
    ivs: &[Iv],
    encryption: &mut Encryption,
) -> Result<Vec<Tree>> {
    let forest = Forest::new(params, ivs);
    let root = Table { nodes: vec![0], values: abb.random(ivs.len(), 128)? };
    let mut state = (Growth { levels: vec![root], u_hi: None, leaves: None }, encryption.clone());
    let grow = |sboxes: &mut dyn Sboxes, (growth, encryption): &mut (Growth, Encryption), widest| {
        forest.grow(&mut encryption.alongside(sboxes), growth, widest)
    };
    if width(ivs.len(), 256) <= price.sboxes() {
        sboxes::masked(abb, price.sbox_pairs(), &mut state, |sboxes, state| {
            grow(sboxes, state, price.sboxes())
        })?;
    }
    grow(&mut Direct(abb), &mut state, usize::MAX)?;
    let (Growth { levels, u_hi, leaves }, finished) = state;
    *encryption = finished;

    let (u_hi, [commitments, streams]) = u_hi.zip(leaves).expect("fully grown");
    let nodes = Table::join(&levels).into_trees(&(0..params.nodes()).collect::<Vec<_>>());
    let leaves = commitments.into_trees(&forest.leaves).into_iter().zip(streams.into_trees(&forest.leaves));
    let u_hi = (0..ivs.len()).map(|t| u_hi.select_rows([t]).reshape(N_MASK, params.w_grind()));
    let tree = |((nodes, (leaf_commitments, streams)), u_hi)| Tree { nodes, leaf_commitments, streams, u_hi };
    Ok(nodes.into_iter().zip(leaves).zip(u_hi).map(tree).collect())
}

/// Roughly the S-boxes in one round of expanding each of `keys` keys to `bits` bits.
fn width(keys: usize, bits: usize) -> usize {
    keys * (4 + bits / 8)
}

/// The public description of a batch of trees.
struct Forest<'a> {
    params: &'a Params,
    ivs: &'a [Iv],
    /// The leaves' nodes, vector by vector.
    leaves: Vec<usize>,
    /// For each node that is a leaf, its vector.
    vector: Vec<Option<usize>>,
}

impl<'a> Forest<'a> {
    fn new(params: &'a Params, ivs: &'a [Iv]) -> Self {
        let mut forest = Self { params, ivs, leaves: Vec::new(), vector: vec![None; params.nodes()] };
        for i in 0..params.tau() {
            for node in (0..params.vector_leaves(i)).map(|j| params.leaf_node(i, j)) {
                forest.leaves.push(node);
                forest.vector[node] = Some(i);
            }
        }
        forest
    }

    /// A PRG output for every row of `table`, under the tweak of that row's node.
    fn stream(&self, table: &Table, bits: usize, tweak: impl Fn(usize) -> u32) -> Stream<'a> {
        let tweaks = table.nodes.iter().flat_map(|&node| repeat_n(tweak(node), self.ivs.len()));
        Stream { inputs: self.ivs.iter().cycle().zip(tweaks).collect(), bits }
    }

    /// Expands the trees level by level, and then the leaves. Stops before a step with more than
    /// `widest` S-boxes in a round; a later call can carry on from there.
    fn grow(
        &self,
        sboxes: &mut dyn Sboxes,
        Growth { levels, u_hi, leaves }: &mut Growth,
        widest: usize,
    ) -> Result<()> {
        sboxes.meter().stage("tree");
        while let Some(parents) = levels[levels.len() - 1].filter(|node| self.vector[node].is_none()) {
            if width(parents.values.rows(), 256) > widest {
                return Ok(());
            }
            let children = self.stream(&parents, 256, |node| node as u32);
            if parents.nodes == [0] {
                let masks = self.stream(&parents, N_MASK * self.params.w_grind(), |_| tree::U_HI_TWEAK);
                let [pairs, masks] = aes::prg(sboxes, &parents.values, [children, masks])?;
                levels.push(parents.children(&pairs));
                *u_hi = Some(masks);
            } else {
                let [pairs] = aes::prg(sboxes, &parents.values, [children])?;
                levels.push(parents.children(&pairs));
            }
        }

        let is_leaf = |node: usize| self.vector[node].is_some();
        let keys = levels.iter().flat_map(|level| &level.nodes).filter(|&&node| is_leaf(node)).count();
        if leaves.is_none() && width(keys * self.ivs.len(), 256 + self.params.stream_bits()) <= widest {
            let stage = sboxes.meter().stage("leaves");
            let seeds =
                Table::join(&levels.iter().filter_map(|level| level.filter(is_leaf)).collect::<Vec<_>>());
            let outputs = self.expand_leaves(sboxes, &seeds)?;
            *leaves = Some(outputs.map(|values| Table { nodes: seeds.nodes.clone(), values }));
            sboxes.meter().stage(stage);
        }
        Ok(())
    }

    /// The commitments and the streams of `leaves`.
    fn expand_leaves(&self, sboxes: &mut dyn Sboxes, leaves: &Table) -> Result<[Shared; 2]> {
        let vector = |node: usize| self.vector[node].expect("a leaf");
        let commitment = |bits| self.stream(leaves, bits, |node| tree::leaf_tweak(self.params, vector(node)));
        let stream = self.stream(leaves, self.params.stream_bits(), |node| tree::stream_tweak(vector(node)));
        if self.params.even_mansour() {
            return aes::prg(sboxes, &leaves.values, [commitment(256), stream]);
        }
        let [expanded] = aes::prg(sboxes, &leaves.values, [commitment(512)])?;
        let [streams] = aes::prg(sboxes, &expanded.slice_lanes(0..128), [stream])?;
        let keys: Vec<_> = self.ivs.iter().map(hash::leaf_key).collect();
        let commitments = expanded.map(|plane| {
            let seeds = plane.slice_lanes(0..128).to_elements().into_iter();
            let hashes: Vec<Gf128> =
                seeds.zip(keys.iter().cycle()).flat_map(|(seed, key)| tree::leaf_hash(seed, key)).collect();
            BitMatrix::from_elements(&hashes).reshape(plane.rows(), 384) ^ &plane.slice_lanes(128..512)
        });
        Ok([commitments, streams])
    }
}
