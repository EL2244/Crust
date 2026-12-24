//! Where each value of the pool's program lies on the engine.
//!
//! The masks of the links come first, four plain slots for each quartet of attempts, in ciphertexts that have no pair.
//! The signs lie in groups of ciphertexts, one value of each kind's pattern at each slot in use:
//!
//! | Kind | Ciphertexts | Pairs | Signs of an attempt |
//! |-|-|-|-|
//! | one | sign, twin | its square, sign and twin | the chain's first n - 2, and the comb's sign 3 |
//! | pair | two signs | both squares, their product | the chain's last two |
//! | base | three signs, a twin | three squares, three products, the third sign and the twin | the comb's signs 0 to 2 |
//! | upper | sign, five twins (three with 64 points) | its square, the sign with each twin | the comb's signs 4 and 5 |
//! | four | sign, four twins | the same | the comb's sign 6, with 128 points |
//!
//! A sign's source is a random slot whose square the engine opens. A twin is a random slot whose product with the
//! source the engine gives, and it masks one value that the sign multiplies.
use moulin_mpc::layout::{Layout, SLOTS};

/// The engine's caps on ciphertexts and pairs. Each kind keeps a row of B^2 at 19 or less, under its third cap of 24.
pub const CAPS: [usize; 2] = [176, 192];
/// The tosses of the engine.
pub const TOSSES: usize = 3;
const KINDS: usize = 5;
const ONE: usize = 0;
const PAIR: usize = 1;
const BASE: usize = 2;
const UPPER: usize = 3;
const FOUR: usize = 4;

/// A sign of one attempt: bit i of the chain, or bit i of the comb's index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// Bit i of the chain, from the first.
    Chain(usize),
    /// Bit i of the index J, from the lowest.
    Index(usize),
}

/// The pairs of a group with this many sources and twins, by offset: the squares, the products of two sources, and
/// the last source with each twin.
fn pairs_of(sources: usize, twins: usize) -> Vec<[usize; 2]> {
    let mut out = Vec::new();
    for a in 0..sources {
        out.push([a, a]);
    }
    for a in 0..sources {
        for b in a + 1..sources {
            out.push([a, b]);
        }
    }
    for j in 0..twins {
        out.push([sources - 1, sources + j]);
    }
    out
}

/// The layout of a pool and the place of each of its values. A place counts slots through all ciphertexts, as the
/// engine's program does.
#[derive(Clone)]
pub struct Placement {
    /// The coins of the pool, four for each quartet.
    pub coins: usize,
    /// The length of the chain of fair bits.
    pub chain: usize,
    /// The bits of the comb's index, 7 or 6.
    pub index: usize,
    /// By kind: sources, twins and units of an attempt, and the first ciphertext.
    shape: [[usize; 3]; KINDS],
    first: [usize; KINDS],
    layout: Layout,
}

impl Placement {
    /// The placement for this many quartets, or None if there is none, the chain is shorter than 3, the comb has
    /// neither 128 nor 64 points, or the pool passes the engine's caps.
    pub fn new(quartets: usize, chain: usize, comb: usize) -> Option<Self> {
        // A group holds one unit a slot, so these bounds refuse no pool within the caps, and what follows stays small.
        let most = CAPS[0] * SLOTS;
        if quartets == 0
            || quartets > most
            || chain < 3
            || chain > most / quartets
            || (comb != 128 && comb != 64)
        {
            return None;
        }
        let (coins, wide) = (4 * quartets, (comb == 128) as usize);
        let shape = [[1, 1, chain - 1], [2, 0, 1], [3, 1, 1], [1, 3 + 2 * wide, 2], [1, 4, wide]];
        let (mut first, mut at) = ([0; KINDS], coins.div_ceil(SLOTS));
        for k in 0..KINDS {
            first[k] = at;
            at += (shape[k][2] * coins).div_ceil(SLOTS) * (shape[k][0] + shape[k][1]);
        }
        if at > CAPS[0] {
            return None;
        }
        let (mut pairs, mut opened) = (Vec::new(), Vec::new());
        for k in 0..KINDS {
            let (units, list) = (shape[k][2] * coins, pairs_of(shape[k][0], shape[k][1]));
            for g in 0..units.div_ceil(SLOTS) {
                let base = first[k] + g * (shape[k][0] + shape[k][1]);
                for p in 0..list.len() {
                    if p < shape[k][0] {
                        opened.push((pairs.len(), 0..(units - g * SLOTS).min(SLOTS)));
                    }
                    pairs.push([base + list[p][0], base + list[p][1]]);
                }
            }
        }
        if pairs.len() > CAPS[1] {
            return None;
        }
        let layout = Layout::new(at, &pairs, &opened, TOSSES, 0);
        Some(Self { coins, chain, index: 6 + wide, shape, first, layout })
    }

    /// The layout for the engine.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// The kind of a sign, its unit within the attempt, and the offset of its source in the group.
    fn unit_of(&self, sign: Sign) -> (usize, usize, usize) {
        match sign {
            Sign::Chain(i) if i + 2 < self.chain => (ONE, i, 0),
            Sign::Chain(i) => (PAIR, 0, i + 2 - self.chain),
            Sign::Index(i) if i < 3 => (BASE, 0, i),
            Sign::Index(3) => (ONE, self.chain - 2, 0),
            Sign::Index(i) if i < 6 => (UPPER, i - 4, 0),
            Sign::Index(_) => (FOUR, 0, 0),
        }
    }

    /// The place of offset off in the group of unit r of attempt k.
    fn at(&self, kind: usize, r: usize, k: usize, off: usize) -> usize {
        let u = k * self.shape[kind][2] + r;
        SLOTS * (self.first[kind] + u / SLOTS * (self.shape[kind][0] + self.shape[kind][1]) + off) + u % SLOTS
    }

    /// The number of twins of a sign.
    pub fn twins(&self, sign: Sign) -> usize {
        let (kind, _, off) = self.unit_of(sign);
        if off + 1 == self.shape[kind][0] { self.shape[kind][1] } else { 0 }
    }

    /// The place of a sign's source in attempt k.
    pub fn sign(&self, sign: Sign, k: usize) -> usize {
        let (kind, r, off) = self.unit_of(sign);
        self.at(kind, r, k, off)
    }

    /// The place of twin j of a sign in attempt k.
    pub fn twin(&self, sign: Sign, j: usize, k: usize) -> usize {
        assert!(j < self.twins(sign), "the sign has such a twin");
        let (kind, r, _) = self.unit_of(sign);
        self.at(kind, r, k, self.shape[kind][0] + j)
    }

    /// The place of mask j of quartet g. The mask is -mu_(g, j).
    pub fn mask(&self, g: usize, j: usize) -> usize {
        4 * g + j
    }
}

/// The largest sum of a row of B^2, where B holds 1 for each pair of two ciphertexts and 2 for each square.
#[cfg(test)]
fn largest_row(layout: &Layout) -> usize {
    let c = layout.ciphertexts();
    let (mut degree, mut sums) = (vec![0usize; c], vec![0usize; c]);
    for p in 0..layout.pairs() {
        let [x, y] = layout.pair(p);
        degree[x] += 1;
        degree[y] += 1;
    }
    for p in 0..layout.pairs() {
        let [x, y] = layout.pair(p);
        sums[x] += degree[y];
        sums[y] += degree[x];
    }
    let mut largest = 0;
    for x in 0..c {
        largest = largest.max(sums[x]);
    }
    largest
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_value_has_a_place_of_its_own_and_the_caps_hold() {
        for (quartets, chain, comb) in [
            (1, 3, 128),
            (1, 13, 64),
            (341, 13, 128),
            (4096, 23, 128),
            (12288, 15, 128),
            (12288, 22, 64),
            (7000, 9, 64),
        ] {
            let p = Placement::new(quartets, chain, comb).expect("within the caps");
            assert_eq!(largest_row(p.layout()), 19);
            let mut seen = std::collections::HashSet::new();
            let step = (p.coins / 1500).max(1);
            for k in
                (0..p.coins).step_by(step).chain([p.coins - 1]).collect::<std::collections::BTreeSet<_>>()
            {
                for s in (0..chain).map(Sign::Chain).chain((0..p.index).map(Sign::Index)) {
                    assert!(seen.insert(p.sign(s, k)), "{s:?} {k}");
                    assert!(p.layout().shown(p.layout().square(p.sign(s, k))));
                    for j in 0..p.twins(s) {
                        assert!(seen.insert(p.twin(s, j, k)), "{s:?} {j} {k}");
                        assert!(!p.layout().shown(p.layout().product(p.sign(s, k), p.twin(s, j, k))));
                    }
                }
                assert!(seen.insert(p.mask(k / 4, k % 4)));
            }
        }
        // A full layout has 2n + 22 ciphertexts and 2n + 25 pairs, or 2n + 13 and 2n + 16 with 64 points.
        for (comb, c, pairs) in [(128, 52, 55), (64, 43, 46)] {
            let p = Placement::new(4096, 15, comb).expect("within the caps");
            assert_eq!([p.layout().ciphertexts(), p.layout().pairs()], [c, pairs]);
        }
        // Controls: pools past each cap, a chain too short, no quartet and another comb.
        for (quartets, chain, comb) in
            [(16384, 15, 128), (12288, 19, 128), (36864, 3, 64), (10, 2, 128), (0, 9, 64), (1, 9, 32)]
        {
            assert!(Placement::new(quartets, chain, comb).is_none());
        }
    }

    #[test]
    fn the_cap_check_sees_a_dense_group() {
        // Control: four signs with all their products pass 24.
        assert_eq!(largest_row(&Layout::new(4, &pairs_of(4, 0), &[], 3, 0)), 25);
    }
}
