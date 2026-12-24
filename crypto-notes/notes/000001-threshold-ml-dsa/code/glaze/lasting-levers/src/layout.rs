//! Where each value of a pool lies among the slots, which products Multiply forms, and how many values open in each
//! round of a block.
use crate::claims::LANES;
use crate::class::Class;
use crate::params::{DEGREE, MOST_GROUPS};
use crate::program;
use crate::session::Plan;

/// The shortest and the longest chain.
const CHAIN: [usize; 2] = [4, 23];
/// Slots of mu in a block.
const LINK: usize = 4;
/// A value with no slot yet, or a pair of samples with no product.
const NONE: usize = usize::MAX;

/// The layout. Values count coin by coin (sources, square masks, u), then block by block (mu), then by group and lane
/// (spare slots, u').
#[derive(Clone)]
pub struct Layout {
    /// Attempts of a block.
    pub per_block: usize,
    /// Blocks.
    pub blocks: usize,
    /// Groups.
    pub groups: usize,
    /// The length of the chain.
    pub chain: usize,
    /// The bits of the comb's index, 7 or 6.
    pub index: usize,
    /// Whether the halves take the tree.
    pub tree: bool,
    /// The class.
    pub class: Class,
    /// The masks that each round takes from a coin.
    asked: Vec<usize>,
    masks: usize,
    /// The slot of each value.
    slots: Vec<usize>,
    samples: usize,
    /// The number of the cross on samples a < b of four f, at 16 f + 4 a + b.
    crosses: Vec<usize>,
    /// The first of the last samples.
    last: usize,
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
        class: Class,
    ) -> Option<Layout> {
        let cap = class.constants().slots;
        let counts = 1 <= per_block && per_block <= cap && 1 <= blocks && blocks <= cap / per_block;
        let sized = CHAIN[0] <= chain && chain <= CHAIN[1] && (comb == 128 || comb == 64);
        if !counts || !sized || groups < 1 || groups > MOST_GROUPS {
            return None;
        }
        let index = comb.ilog2() as usize;
        let (asked, mut masks) = (program::asked(chain, index, tree), 0);
        for r in 0..asked.len() {
            masks += asked[r];
        }
        let (slots, crosses, samples, last) = (Vec::new(), Vec::new(), 0, 0);
        let mut out = Layout {
            per_block,
            blocks,
            groups,
            chain,
            index,
            tree,
            class,
            asked,
            masks,
            slots,
            samples,
            crosses,
            last,
        };
        let fours = (2 * out.coins() + (out.coins() * (out.units().len() - 2)).div_ceil(2)).div_ceil(DEGREE);
        out.samples = out.values().div_ceil(DEGREE).max(4 * fours);
        if DEGREE * out.samples > cap || out.sevens() > out.sources() {
            return None;
        }
        let taken = out.fours(fours);
        out.fill(&taken);
        Some(out)
    }

    /// The units of a coin, each by its first source and its size: the high bits, the low bits and the pairs.
    pub fn units(&self) -> Vec<[usize; 2]> {
        let (mut out, half) =
            (vec![[self.chain + 3, self.index - 3], [self.chain, 3]], self.chain.div_ceil(2));
        for i in 1..self.chain {
            let within = if i < half { i } else { i - half };
            if within == 1 || (self.tree && within % 2 == 1) {
                out.push([i - 1, 2]);
            }
        }
        out
    }

    /// Places the units, and numbers the crosses. It gives the slots that are taken.
    fn fours(&mut self, fours: usize) -> Vec<bool> {
        let (units, coins, mut taken) = (self.units(), self.coins(), vec![false; DEGREE * self.samples]);
        (self.slots, self.crosses) = (vec![NONE; self.values()], vec![NONE; 16 * fours]);
        let pairs = units.len() - 2;
        for x in 0..coins * units.len() {
            // The coin, its unit, the slot number counted over all fours, and the first sample in the four.
            let (k, u, at, first) = if x < 2 * coins {
                (x % coins, x / coins, x, 0)
            } else {
                let y = x - 2 * coins;
                (y / pairs, 2 + y % pairs, 2 * coins + y / 2, 2 * (y % 2))
            };
            let (four, [source, size]) = (at / DEGREE, units[u]);
            for a in 0..size {
                let (slot, value) =
                    (DEGREE * (4 * four + first + a) + at % DEGREE, self.value(k, source + a));
                (self.slots[value], taken[slot]) = (slot, true);
                for b in a + 1..size {
                    self.crosses[16 * four + 4 * (first + a) + first + b] = 0;
                }
            }
        }
        let mut next = self.samples;
        for x in 0..self.crosses.len() {
            if self.crosses[x] != NONE {
                (self.crosses[x], next) = (next, next + 1);
            }
        }
        taken
    }

    /// All u and then all mu take the last empty slots, and all other values the first ones.
    fn fill(&mut self, taken: &[bool]) {
        let (mut empty, mut late) = (Vec::new(), Vec::new());
        for slot in 0..taken.len() {
            if !taken[slot] {
                empty.push(slot);
            }
        }
        for k in 0..self.coins() {
            late.push(self.value(k, self.squares()));
        }
        for x in 0..LINK * self.blocks {
            late.push(self.value(self.coins(), x));
        }
        let (from, mut next) = (empty.len() - late.len(), 0);
        for x in 0..late.len() {
            self.slots[late[x]] = empty[from + x];
        }
        for value in 0..self.slots.len() {
            if self.slots[value] == NONE {
                (self.slots[value], next) = (empty[next], next + 1);
            }
        }
        self.last = empty[from] / DEGREE;
    }

    /// The number of value i of coin k.
    fn value(&self, k: usize, i: usize) -> usize {
        k * (self.squares() + 1) + i
    }

    /// The count of values.
    fn values(&self) -> usize {
        self.value(self.coins() + LANES * self.groups, LINK * self.blocks)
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
        self.slots[self.value(k, i)]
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
        self.source(self.coins() + LANES * group + lane, LINK * self.blocks + i)
    }

    /// The slot u' of a lane.
    pub fn spare_plain(&self, group: usize, lane: usize) -> usize {
        self.spare(group, lane, self.squares())
    }

    /// Where the product of sources s < t of one unit of coin k lies among the slots of all products. The square of
    /// a slot lies at the number of this slot.
    pub fn cross(&self, k: usize, s: usize, t: usize) -> usize {
        let (a, b) = (self.source(k, s) / DEGREE, self.source(k, t) / DEGREE);
        DEGREE * self.crosses[4 * a + b % 4] + self.source(k, s) % DEGREE
    }

    /// The plan of the session.
    pub fn plan(&self) -> Plan {
        let mut products = Vec::new();
        for j in 0..self.samples {
            products.push([j, j]);
        }
        for x in 0..self.crosses.len() {
            if self.crosses[x] != NONE {
                products.push([x / 4, x / 16 * 4 + x % 4]);
            }
        }
        Plan { class: self.class, samples: self.samples, products, last: self.last, groups: self.groups }
    }

    /// R, the rounds of openings under square masks. The last openings take one more round.
    pub fn rounds(&self) -> usize {
        self.asked.len()
    }

    /// The count of values that one block opens in round r of its program, from 0 to R.
    pub fn openings(&self, r: usize) -> usize {
        self.per_block * if r < self.rounds() { self.asked[r] } else { 1 }
    }
}
