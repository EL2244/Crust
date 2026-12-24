//! Where each value of a pool on squares lies on the engine (specs/glaze-squares.md).
//!
//! Each ciphertext is paired with itself, so each slot has its square. Groups of four, three or two ciphertexts are also
//! paired with each other, and sources that meet in a product share a slot number there. All other values fill the
//! empty slots, coin by coin. Only the squares of sources open. A unit is a run of sources that share a slot number.
use crate::place::{CAPS, TOSSES};
use moulin_mpc::layout::{Layout, SLOTS};

/// The sizes of groups, and their pairs beside the squares. A group of four has no pair of its last two ciphertexts,
/// which keeps a row of B^2 at 23, under the engine's cap of 24.
const SIZES: [usize; 3] = [4, 3, 2];
const CROSSES: [[usize; 2]; 5] = [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3]];
const CROSSED: [usize; 3] = [5, 3, 1];
/// The shortest and the longest chain.
const CHAIN: [usize; 2] = [4, 23];
/// The mark of a value that has no place yet.
const UNPLACED: u32 = u32::MAX;

/// What names a layout beside the count of coins and the row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Whether first products come from pairs of ciphertexts: in the chain, the low bits and the high bits (0 or 1).
    pub cross: [usize; 3],
    /// Whether the halves of the chain take the prefix tree (0 or 1).
    pub tree: usize,
    /// The counts of groups of four, three and two.
    pub groups: [usize; 3],
}

/// The products that a prefix tree takes on this many bits.
fn tree_products(bits: usize) -> usize {
    let mut sum = 0;
    for i in 0..bits {
        sum += i.count_ones() as usize;
    }
    sum
}

impl Shape {
    /// The seven bytes that the task names.
    pub fn bytes(&self) -> [u8; 7] {
        let (x, g) = (self.cross, self.groups);
        [x[0] as u8, x[1] as u8, x[2] as u8, self.tree as u8, g[0] as u8, g[1] as u8, g[2] as u8]
    }

    /// The square masks of a coin, for a chain and an index of these lengths: the halves, their join, the products of
    /// low and of high bits less those that are crossed, and the seven terms.
    pub fn masks(&self, chain: usize, index: usize) -> usize {
        let (high, crossed) = if index == 7 { (11, 5) } else { (4, 3) };
        let halves = if self.tree == 1 {
            tree_products(chain.div_ceil(2)) + tree_products(chain / 2)
        } else {
            chain - 2 - 2 * self.cross[0]
        };
        halves + 1 + 4 - 3 * self.cross[1] + high - crossed * self.cross[2] + 7
    }

    /// The units that need a group of four, of three and of two.
    fn units(&self, coins: usize, index: usize) -> [usize; 3] {
        let (x, wide) = (self.cross, index - 6);
        [coins * x[2] * wide, coins * (x[1] + x[2] * (1 - wide)), 2 * coins * x[0]]
    }

    /// The least count of groups of two with which all units find a place, or None if those of four or three do not.
    fn least_twos(&self, coins: usize, index: usize) -> Option<usize> {
        let (units, four, three) = (self.units(coins, index), self.groups[0] * SLOTS, self.groups[1] * SLOTS);
        let left = four.checked_sub(units[0])?.checked_sub(units[1].saturating_sub(three))?;
        Some(units[2].saturating_sub(three.saturating_sub(units[1]) + 2 * left).div_ceil(SLOTS))
    }

    /// The counts of ciphertexts and pairs.
    fn size(&self, coins: usize, chain: usize, index: usize) -> [usize; 2] {
        let (g, values) = (self.groups, coins * (chain + index + self.masks(chain, index) + 1));
        let c = values.div_ceil(SLOTS).max(4 * g[0] + 3 * g[1] + 2 * g[2]);
        [c, c + 5 * g[0] + 3 * g[1] + g[2]]
    }
}

/// Whether chain and comb are those of the specification. The bound on quartets only keeps the products small.
fn sized(quartets: usize, chain: usize, comb: usize) -> bool {
    let points = comb == 128 || comb == 64;
    quartets >= 1 && quartets <= CAPS[0] * SLOTS && CHAIN[0] <= chain && chain <= CHAIN[1] && points
}

/// The shape within the caps that sends the fewest bytes among this many signers, the first one at a tie.
pub fn choose(quartets: usize, chain: usize, comb: usize, signers: usize, tree: bool) -> Option<Shape> {
    if !sized(quartets, chain, comb) || signers > 128 {
        return None;
    }
    let (coins, index) = (4 * quartets, comb.ilog2() as usize);
    let bits = 40 + (usize::BITS - (15 * signers).leading_zeros()) as usize;
    let (mut least, mut found) = (usize::MAX, None);
    for flags in 0..if tree { 4 } else { 8 } {
        for four in 0..CAPS[0] / 4 + 1 {
            for three in 0..CAPS[0] / 3 + 1 {
                let cross = [flags >> 2, flags >> 1 & 1, flags & 1];
                let mut shape = Shape { cross, tree: tree as usize, groups: [four, three, 0] };
                if let Some(two) = shape.least_twos(coins, index) {
                    shape.groups[2] = two;
                    let [c, p] = shape.size(coins, chain, index);
                    if c <= CAPS[0] && p <= CAPS[1] {
                        // In halves of a byte: ciphertexts, pairs and openings.
                        let opened = coins * (shape.masks(chain, index) + 1);
                        let cost = 2 * (233_472 * c + 2_048 * bits * p) + 11 * opened;
                        if cost < least {
                            (least, found) = (cost, Some(shape));
                        }
                    }
                }
            }
        }
    }
    found
}

/// The slot numbers of the groups, as units take them.
struct SlotNumbers {
    groups: [usize; 3],
    /// By size of group: the first ciphertext, and the count of slot numbers taken.
    first: [usize; 3],
    taken: [usize; 3],
    /// The place on ciphertext 1 of a group of four whose slot number holds one unit of two so far.
    half: Option<usize>,
}

impl SlotNumbers {
    /// The next slot number in the groups of size SIZES[g], as a place on their first ciphertext.
    fn next(&mut self, g: usize) -> Option<usize> {
        let x = self.taken[g];
        if x == self.groups[g] * SLOTS {
            return None;
        }
        self.taken[g] += 1;
        Some(SLOTS * (self.first[g] + SIZES[g] * (x / SLOTS)) + x % SLOTS)
    }

    /// The place of bit 0 of the next unit of this size, and the count of ciphertexts from one bit to the next.
    fn unit(&mut self, size: usize) -> Option<(usize, usize)> {
        let (mut found, mut g) = (None, 3);
        while found.is_none() && g > 1 {
            g -= 1;
            if size <= SIZES[g] {
                found = self.next(g);
            }
        }
        if let Some(at) = found {
            return Some((at, 1));
        }
        if size > 2 {
            return Some((self.next(0)?, 1));
        }
        if let Some(at) = self.half.take() {
            return Some((at, 2));
        }
        let at = self.next(0)?;
        self.half = Some(at + SLOTS);
        Some((at, 2))
    }
}

/// The layout of a pool on squares and the place of each of its values.
pub struct Slots {
    /// The coins of the pool, four for each quartet.
    pub coins: usize,
    /// The length of the chain of fair bits.
    pub chain: usize,
    /// The bits of the comb's index, 7 or 6.
    pub index: usize,
    /// The shape.
    pub shape: Shape,
    /// By coin: the sources of the chain and of the index, the square masks, and the plain value.
    places: Vec<u32>,
    width: usize,
    layout: Layout,
}

impl Slots {
    /// The places for this many quartets, or None unless the chain has 4 to 23 bits, the comb 128 or 64 points, each
    /// flag is 0 or 1, the tree has no cross in the chain, all units find a place and the pool keeps the caps.
    pub fn new(quartets: usize, chain: usize, comb: usize, shape: Shape) -> Option<Self> {
        let (x, g) = (shape.cross, shape.groups);
        let flags = (x[0] | x[1] | x[2] | shape.tree) <= 1 && x[0] * shape.tree == 0;
        if !sized(quartets, chain, comb) || !flags || (g[0] | g[1] | g[2]) > 255 {
            return None;
        }
        let (coins, index) = (4 * quartets, comb.ilog2() as usize);
        let [c, p] = shape.size(coins, chain, index);
        if c > CAPS[0] || p > CAPS[1] {
            return None;
        }
        let (sources, first) = (chain + index, [0, 4 * g[0], 4 * g[0] + 3 * g[1]]);
        let width = sources + shape.masks(chain, index) + 1;
        let (mut places, mut taken) = (vec![UNPLACED; coins * width], vec![false; c * SLOTS]);
        let mut numbers = SlotNumbers { groups: g, first, taken: [0; 3], half: None };
        // The kinds of units: the flag, the first source and the size.
        let kinds =
            [[x[2], chain + 3, index - 3], [x[1], chain, 3], [x[0], 0, 2], [x[0], chain.div_ceil(2), 2]];
        let mut fits = true;
        for j in 0..kinds.len() {
            let (from, size) = (kinds[j][1], kinds[j][2]);
            for k in 0..coins * kinds[j][0] {
                if let Some((at, step)) = numbers.unit(size) {
                    for e in 0..size {
                        places[k * width + from + e] = (at + e * step * SLOTS) as u32;
                        taken[at + e * step * SLOTS] = true;
                    }
                } else {
                    fits = false;
                }
            }
        }
        if !fits {
            return None;
        }
        let mut next = 0;
        for i in 0..places.len() {
            if places[i] == UNPLACED {
                while taken[next] {
                    next += 1;
                }
                places[i] = next as u32;
                next += 1;
            }
        }
        let mut source = vec![false; c * SLOTS];
        for i in 0..places.len() {
            source[places[i] as usize] = i % width < sources;
        }
        let layout = Layout::new(c, &pairs(c, g), &runs(&source), TOSSES, 0);
        Some(Self { coins, chain, index, shape, places, width, layout })
    }

    /// The layout for the engine.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// The place of source i of coin k: the bits of the chain from the first, then those of the index from the lowest.
    pub fn source(&self, k: usize, i: usize) -> usize {
        assert!(i < self.chain + self.index, "a coin has such a source");
        self.places[k * self.width + i] as usize
    }

    /// The count of square masks of a coin.
    pub fn masks(&self) -> usize {
        self.width - self.chain - self.index - 1
    }

    /// The place of square mask m of coin k.
    pub fn mask(&self, k: usize, m: usize) -> usize {
        assert!(m < self.masks(), "a coin has such a mask");
        self.places[k * self.width + self.chain + self.index + m] as usize
    }

    /// The place of the plain value of coin k = 4 g + j, which is -mu_(g, j).
    pub fn plain(&self, k: usize) -> usize {
        self.places[(k + 1) * self.width - 1] as usize
    }
}

/// The squares by ciphertext, then the crosses by group.
fn pairs(ciphertexts: usize, groups: [usize; 3]) -> Vec<[usize; 2]> {
    let (mut out, mut at) = (Vec::new(), 0);
    for j in 0..ciphertexts {
        out.push([j, j]);
    }
    for g in 0..3 {
        for _ in 0..groups[g] {
            for x in 0..CROSSED[g] {
                out.push([at + CROSSES[x][0], at + CROSSES[x][1]]);
            }
            at += SIZES[g];
        }
    }
    out
}

/// The runs of marked slots, each with its ciphertext, whose number is that of its square.
fn runs(marked: &[bool]) -> Vec<(usize, core::ops::Range<usize>)> {
    let (mut out, mut at) = (Vec::new(), 0);
    while at < marked.len() {
        let start = at;
        at += 1;
        if marked[start] {
            while at % SLOTS != 0 && marked[at] {
                at += 1;
            }
            out.push((start / SLOTS, start % SLOTS..(at - 1) % SLOTS + 1));
        }
    }
    out
}
