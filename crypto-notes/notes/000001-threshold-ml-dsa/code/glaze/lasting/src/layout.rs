//! Where each value of a pool lies among the slots, and how many values open in each round.
use crate::claims::LANES;
use crate::params::{DEGREE, MOST_GROUPS, MOST_SLOTS};
use crate::program;
use crate::session::Plan;

/// The shortest and the longest chain.
const CHAIN: [usize; 2] = [4, 23];
/// Slots of mu in a block.
const LINK: usize = 4;

/// The layout: coin by coin the sources, the square masks and u, then block by block the four slots of mu, then by
/// group and lane the spare slots and u'.
#[derive(Clone)]
pub struct Layout {
    /// Attempts of a block, blocks and groups.
    pub per_block: usize,
    /// Blocks.
    pub blocks: usize,
    /// Groups.
    pub groups: usize,
    /// The length of the chain, and the bits of the comb's index.
    pub chain: usize,
    /// 7 or 6.
    pub index: usize,
    /// Whether the halves take the tree.
    pub tree: bool,
    /// The masks that each round takes from a coin.
    asked: Vec<usize>,
    masks: usize,
}

impl Layout {
    /// The layout, if it keeps the caps, has a block and a group, and n_7 is at most n_s.
    pub fn new(
        per_block: usize,
        blocks: usize,
        groups: usize,
        chain: usize,
        comb: usize,
        tree: bool,
    ) -> Option<Layout> {
        let counts = 1 <= per_block && per_block <= MOST_SLOTS && 1 <= blocks && blocks <= MOST_SLOTS;
        let sized = CHAIN[0] <= chain && chain <= CHAIN[1] && (comb == 128 || comb == 64);
        if !counts || !sized || groups < 1 || groups > MOST_GROUPS {
            return None;
        }
        let index = comb.ilog2() as usize;
        let (asked, mut masks) = (program::asked(chain, index, tree), 0);
        for r in 0..asked.len() {
            masks += asked[r];
        }
        let out = Layout { per_block, blocks, groups, chain, index, tree, asked, masks };
        if out.used() <= MOST_SLOTS && out.sevens() <= out.sources() { Some(out) } else { None }
    }

    /// Coins in all.
    pub fn coins(&self) -> usize {
        self.per_block * self.blocks
    }

    /// n_s.
    pub fn sources(&self) -> usize {
        self.chain + self.index
    }

    /// n_m.
    pub fn masks(&self) -> usize {
        self.masks
    }

    /// n_q.
    pub fn squares(&self) -> usize {
        self.sources() + self.masks
    }

    /// n_7, the count of spare slots of weight 7 in a lane.
    pub fn sevens(&self) -> usize {
        self.masks / 2
    }

    /// The slot of source i of coin k.
    pub fn source(&self, k: usize, i: usize) -> usize {
        k * (self.squares() + 1) + i
    }

    /// The slot of square mask m of coin k.
    pub fn mask(&self, k: usize, m: usize) -> usize {
        self.source(k, self.sources() + m)
    }

    /// The slot u_k.
    pub fn plain(&self, k: usize) -> usize {
        self.source(k, self.squares())
    }

    /// The slot of mu_(b, j).
    pub fn mu(&self, b: usize, j: usize) -> usize {
        self.source(self.coins(), LINK * b + j)
    }

    /// Spare slot i of a lane of a group.
    pub fn spare(&self, group: usize, lane: usize, i: usize) -> usize {
        self.mu(self.blocks, (LANES * group + lane) * (self.squares() + 1) + i)
    }

    /// The slot u' of a lane.
    pub fn spare_plain(&self, group: usize, lane: usize) -> usize {
        self.spare(group, lane, self.squares())
    }

    /// The slots that hold a value.
    pub fn used(&self) -> usize {
        self.spare(self.groups, 0, 0)
    }

    /// The plan of the session, for so many lanes of Check.
    pub fn plan(&self, lanes: usize) -> Plan {
        let mut opened = vec![false; self.used().div_ceil(DEGREE) * DEGREE];
        for k in 0..self.coins() {
            for i in 0..self.sources() {
                opened[self.source(k, i)] = true;
            }
        }
        Plan { opened, groups: self.groups, lanes }
    }

    /// R, the rounds of openings under square masks. The last openings take one more round.
    pub fn rounds(&self) -> usize {
        self.asked.len()
    }

    /// The count of values that open in round r, from 0 to R.
    pub fn openings(&self, r: usize) -> usize {
        if r >= self.rounds() {
            return self.coins();
        }
        self.coins() * self.asked[r] + if r == 0 { LANES * self.groups } else { 0 }
    }
}
