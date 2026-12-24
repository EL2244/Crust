//! The prime design's epoch tree, hashed while the sorted words stream past.
//!
//! The leaves are `H_yl(g, g')` for neighbors g and g', between 0 and the all-ones word. The nodes
//! are `H_yf`, an empty subtree is `H_em()`, and the depth is the least that fits. Each of the
//! sixteen lanes builds its own subtree of 256 leaves, and only the tops of these are kept.

use crate::lanes::{load_pairs, Columns, Tag, LANES};
use crate::sort::{EpochSort, Numeric, Order};
use crate::stream::Runs;
use crate::Word;
use prime_rows::gadgets::empty;
use prover::hash::digests16;

const HEIGHT: usize = 8;
const GROUP: usize = 1 << HEIGHT;

/// A leaf and its path: for each level, whether the node is a right child, and its sibling.
#[derive(Clone, Debug, PartialEq)]
pub struct Path {
    pub leaf: [Word; 2],
    pub up: Vec<(u64, Word)>,
}

/// The root, and a path to the gap of each word that was asked for.
#[derive(Debug, PartialEq)]
pub struct Built {
    pub root: Word,
    pub paths: Vec<Path>,
}

struct Hashes {
    leaf: Tag,
    node: Tag,
    empty: Word,
}

impl Hashes {
    fn new() -> Hashes {
        Hashes { leaf: Tag::new("yl"), node: Tag::new("yf"), empty: empty() }
    }

    /// The tops of sixteen groups.
    fn run(&self, run: &[Word]) -> [Word; LANES] {
        let mut stack: Vec<Columns> = Vec::with_capacity(HEIGHT);
        let (mut a, mut b) = load_pairs(run, 0, GROUP);
        for pair in 0..GROUP / 2 {
            let (c, d) = load_pairs(run, 2 * pair + 2, GROUP);
            let left = self.leaf.hash_pairs(&a, &b);
            let right = self.leaf.hash_pairs(&b, &c);
            let mut node = self.node.hash_pairs(&left, &right);
            for _ in 0..pair.trailing_ones() {
                node = self.node.hash_pairs(&stack.pop().unwrap(), &node);
            }
            stack.push(node);
            (a, b) = (c, d);
        }
        digests16(&stack[0])
    }

    fn leaves(&self, sorted: &[Word]) -> Vec<Word> {
        sorted.windows(2).map(|pair| self.leaf.hash(pair)).collect()
    }

    /// Hashes `height` levels up from `level`, one call at a time. Appends to each path the
    /// siblings of the node with the number beside it. Gives the top level.
    fn climb(&self, mut level: Vec<Word>, height: usize, paths: &mut [(usize, &mut Path)]) -> Vec<Word> {
        for _ in 0..height {
            if level.len() % 2 == 1 {
                level.push(self.empty);
            }
            for (at, path) in paths.iter_mut() {
                path.up.push(((*at & 1) as u64, level[*at ^ 1]));
                *at /= 2;
            }
            for i in 0..level.len() / 2 {
                level[i] = self.node.hash(&level[2 * i..2 * i + 2]);
            }
            level.truncate(level.len() / 2);
        }
        level
    }
}

fn depth(leaves: usize) -> usize {
    leaves.next_power_of_two().trailing_zeros() as usize
}

/// Empties the sorter into a tree.
pub fn build(sorter: &mut EpochSort, asked: &[Word]) -> Built {
    let h = Hashes::new();
    let mut runs = Runs::new(LANES * GROUP, GROUP, asked);
    let mut tops = Vec::new();
    sorter.drain(&mut |sorted| runs.absorb(sorted, |run| tops.extend(h.run(run))));
    let (rest, groups) = runs.finish(|_| 1);
    let leaves = tops.len() * GROUP + rest.len() - 1;
    let low = depth(leaves).min(HEIGHT);
    for start in (0..rest.len() - 1).step_by(GROUP) {
        let group = &rest[start..rest.len().min(start + GROUP + 1)];
        tops.extend(h.climb(h.leaves(group), low, &mut []));
    }
    let leaf = |g: &crate::stream::Group| [g.words[g.gap], g.words[g.gap + 1]];
    let mut paths: Vec<Path> = groups.iter().map(|g| Path { leaf: leaf(g), up: Vec::new() }).collect();
    for (group, path) in groups.iter().zip(&mut paths) {
        h.climb(h.leaves(&group.words), low, &mut [(group.gap, path)]);
    }
    let mut upper: Vec<(usize, &mut Path)> = groups.iter().map(|g| g.number).zip(&mut paths).collect();
    let root = h.climb(tops, depth(leaves) - low, &mut upper)[0];
    Built { root, paths }
}

/// The same tree by a comparison sort and one hash call at a time.
pub fn build_plain(mut values: Vec<Word>, asked: &[Word]) -> Built {
    let h = Hashes::new();
    values.extend([[0; 4], [u64::MAX; 4]]);
    values.sort_unstable_by(Numeric::compare);
    let leaves = values.len() - 1;
    let gap = |x: &Word| values[..leaves].partition_point(|w| Numeric::compare(w, x).is_le()) - 1;
    let gaps: Vec<usize> = asked.iter().map(gap).collect();
    let path = |&i: &usize| Path { leaf: [values[i], values[i + 1]], up: Vec::new() };
    let mut paths: Vec<Path> = gaps.iter().map(path).collect();
    for i in 0..leaves {
        values[i] = h.leaf.hash(&values[i..i + 2]);
    }
    values.truncate(leaves);
    let mut all: Vec<(usize, &mut Path)> = gaps.into_iter().zip(&mut paths).collect();
    let root = h.climb(values, depth(leaves), &mut all)[0];
    Built { root, paths }
}
