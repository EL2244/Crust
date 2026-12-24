//! The trees of a batch of presignatures and the expansion of their leaves, in shared rounds.
//!
//! A row is one node. The nodes of one level are listed tree by tree, from left to right.

use crate::aes;
use mqom::Params;
use mqom::tree::{self, Use};
use tf_circuit::rounds::RoundPrice;
use tf_core::{BitMatrix, Gf128};
use tf_mpc::sboxes::{self, Direct, Sboxes, State};
use tf_mpc::{Abb, Result, Shared};

/// The distinct S-boxes in the five encryptions of a leaf: 800, less 92 that repeat.
const LEAF_SBOXES: usize = 708;

/// The expanded trees.
pub struct Forest {
    /// For each depth from 1 on, the sum of the left children in each tree.
    pub left_sums: Vec<Shared>,
    /// The commitment of each leaf, 256 bits to a row.
    pub commitments: Shared,
    /// The three blocks of the stream of each leaf.
    pub streams: [Shared; 3],
}

/// Partly expanded trees.
#[derive(Clone)]
struct Growth {
    levels: Vec<Shared>,
    /// The encryptions of the leaves: two for the commitments, then three for the streams.
    leaves: Option<[Shared; 5]>,
}

impl State for Growth {
    fn secrets(&mut self) -> Vec<&mut Shared> {
        self.levels.iter_mut().chain(self.leaves.iter_mut().flatten()).collect()
    }
}

/// Expands `tau` trees for each salt. `roots` has the left node at depth 1 of each tree.
pub fn expand(
    abb: &mut dyn Abb,
    params: &Params,
    price: RoundPrice,
    salts: &[Gf128],
    roots: &Shared,
    delta: &Shared,
) -> Result<Forest> {
    let trees = roots.rows();
    let mut growth =
        Growth { levels: vec![siblings(roots, &delta.select_rows(vec![0; trees]))], leaves: None };
    // As in note 000006, masking a layer saves three rounds for 20 more bits per S-box, and pairing
    // two layers saves one more for 1442 more bits per pair of S-boxes.
    let bits = 8 * price.0.min(RoundPrice::MAX.0) as usize;
    let (widest, widest_pair) = (bits * 3 / 20, bits / 1442);
    if 16 * 2 * trees <= widest {
        sboxes::masked(abb, widest_pair, &mut growth, |sboxes, growth| {
            grow(sboxes, params, salts, growth, widest)
        })?;
    }
    grow(&mut Direct(abb), params, salts, &mut growth, usize::MAX)?;

    let Growth { mut levels, leaves } = growth;
    let left_sums = levels.iter().map(|level| level.map(|plane| left_sums(plane, trees))).collect();
    let seeds = levels.pop().expect("the leaves");
    let [first, second, base, key, mask] = leaves.expect("fully grown");
    let feed = seeds.map(psi);
    let commitments = Shared::concat(&[&(first ^ &feed), &(second ^ &feed)]);
    Ok(Forest { left_sums, commitments, streams: [seeds, key ^ &base, mask ^ &base] })
}

/// Expands the trees level by level, and then the leaves. Stops before a step with more than
/// `widest` S-boxes in an average round; a later call can carry on from there.
fn grow(
    sboxes: &mut dyn Sboxes,
    params: &Params,
    salts: &[Gf128],
    Growth { levels, leaves }: &mut Growth,
    widest: usize,
) -> Result<()> {
    let keys = |purpose| -> Vec<_> {
        salts.iter().flat_map(|&salt| (0..params.tau).map(move |e| tree::key(salt, e, purpose))).collect()
    };
    sboxes.meter().stage("tree");
    while levels.len() < params.depth {
        let parents = &levels[levels.len() - 1];
        if 16 * parents.rows() > widest {
            return Ok(());
        }
        let [encrypted] = aes::encrypt(sboxes, parents, [keys(Use::Derive(levels.len()))])?;
        let children = siblings(&(encrypted ^ &parents.map(psi)), parents);
        levels.push(children);
    }
    let seeds = &levels[params.depth - 1];
    if leaves.is_none() && LEAF_SBOXES * seeds.rows() / 10 <= widest {
        sboxes.meter().stage("leaves");
        let uses = [Use::Commit(0), Use::Commit(1), Use::Expand(0), Use::Expand(1), Use::Expand(2)];
        *leaves = Some(aes::encrypt(sboxes, seeds, uses.map(keys))?);
    }
    Ok(())
}

/// Each left child, followed by its sibling.
fn siblings(left: &Shared, parents: &Shared) -> Shared {
    Shared::combine(&[left, parents], |planes| {
        BitMatrix::from_elements(&children(&planes[0].to_elements(), &planes[1].to_elements()))
    })
}

/// [`siblings`] on one plane.
fn children(left: &[Gf128], parents: &[Gf128]) -> Vec<Gf128> {
    let mut level = Vec::with_capacity(2 * left.len());
    for i in 0..left.len() {
        level.extend_from_slice(&[left[i], left[i] ^ parents[i]]);
    }
    level
}

fn psi(nodes: &BitMatrix) -> BitMatrix {
    let mut nodes = nodes.to_elements();
    for i in 0..nodes.len() {
        nodes[i] = tree::psi(nodes[i]);
    }
    BitMatrix::from_elements(&nodes)
}

fn left_sums(level: &BitMatrix, trees: usize) -> BitMatrix {
    let (nodes, mut sums) = (level.to_elements(), vec![Gf128::ZERO; trees]);
    let pairs = nodes.len() / trees / 2;
    for i in 0..trees * pairs {
        sums[i / pairs] ^= nodes[2 * i];
    }
    BitMatrix::from_elements(&sums)
}
