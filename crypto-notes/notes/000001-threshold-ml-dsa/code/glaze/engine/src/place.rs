//! Where each value of the pool's program lies on the engine.
//!
//! An attempt's MAC row takes two places of the engine's MAC stacks (three key ciphertexts and three mask
//! ciphertexts each): its key at the first, E's mask and mu_1, mu_2 there, and mu_3, mu_4 at the second, whose own key
//! is linked to the first. The signs lie in groups of ciphertexts of four kinds, one value of each kind's pattern at
//! each slot in use, where every pair of the group is used, but for the last sign's fifth twin, a spare:
//!
//! | Kind | Ciphertexts | Pairs | Signs of an attempt |
//! |-|-|-|-|
//! | one | sign, twin | its square, sign and twin | the chain's first n - 2, and the table's top sign |
//! | pair | two signs | both squares, their product | the chain's last two |
//! | base | three signs, a twin | three squares, three products, the third sign and the twin | the table's first three |
//! | five | sign, five twins | its square, the sign with each twin | the table's last three |
//!
//! A sign's source is a random slot whose square the engine opens; a twin is a random slot whose product with the
//! source the engine gives, which masks one value multiplied by the sign. Each kind keeps every row of the engine's
//! matrix of pairs B^2 at 19 or below, under the cap of 24, and the stacks keep 9.
use core::ops::Range;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::mac::{MASKS, Stacks};

/// The masks of an attempt's MAC row: the one that carries E, and the four of mu.
pub const ROW: usize = 5;
/// The signs of the table's index J.
pub const INDEX: usize = 7;
/// The engine's caps on a layout: ciphertexts, pairs, and the sum of a row of B^2.
pub const CAPS: [usize; 3] = [176, 192, 24];
/// The tosses of the engine.
const TOSSES: usize = 3;

/// A sign of one attempt: bit i of the chain, or bit i of the table's index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// Bit i of the chain, from the first.
    Chain(usize),
    /// Bit i of the index J, from the lowest.
    Index(usize),
}

/// The kinds of group, with their ciphertexts, their pairs (by offset in the group), and the squares among them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    One,
    Pair,
    Base,
    Five,
}

const KINDS: [Kind; 4] = [Kind::One, Kind::Pair, Kind::Base, Kind::Five];

impl Kind {
    fn ciphertexts(self) -> usize {
        match self {
            Kind::One => 2,
            Kind::Pair => 2,
            Kind::Base => 4,
            Kind::Five => 6,
        }
    }

    /// The pairs of a group, squares first in rising order of their ciphertext.
    fn pairs(self) -> Vec<[usize; 2]> {
        match self {
            Kind::One => vec![[0, 0], [0, 1]],
            Kind::Pair => vec![[0, 0], [1, 1], [0, 1]],
            Kind::Base => vec![[0, 0], [1, 1], [2, 2], [0, 1], [0, 2], [1, 2], [2, 3]],
            Kind::Five => vec![[0, 0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5]],
        }
    }

    /// The units of this kind in each attempt.
    fn units(self, chain: usize) -> usize {
        match self {
            Kind::One => chain - 1,
            Kind::Pair => 1,
            Kind::Base => 1,
            Kind::Five => 3,
        }
    }
}

/// The kind, the unit within the attempt and the ciphertext's offset within the group of a sign.
fn unit_of(sign: Sign, chain: usize) -> (Kind, usize, usize) {
    match sign {
        Sign::Chain(i) if i + 2 < chain => (Kind::One, i, 0),
        Sign::Chain(i) => (Kind::Pair, 0, i + 2 - chain),
        Sign::Index(i) if i < 3 => (Kind::Base, 0, i),
        Sign::Index(3) => (Kind::One, chain - 2, 0),
        Sign::Index(i) => (Kind::Five, i - 4, 0),
    }
}

/// The number of twins of a sign.
pub fn twins(sign: Sign, chain: usize) -> usize {
    match unit_of(sign, chain).0 {
        Kind::One => 1,
        Kind::Pair => 0,
        Kind::Base => (sign == Sign::Index(2)) as usize,
        Kind::Five => 5,
    }
}

/// Appends the pairs of the group from ciphertext base on, and the used slots of its squares.
fn group(
    kind: Kind,
    base: usize,
    used: usize,
    pairs: &mut Vec<[usize; 2]>,
    opened: &mut Vec<(usize, Range<usize>)>,
) {
    let list = kind.pairs();
    for p in 0..list.len() {
        if list[p][0] == list[p][1] {
            opened.push((pairs.len(), 0..used));
        }
        pairs.push([base + list[p][0], base + list[p][1]]);
    }
}

/// The layout of a pool and the place of each of its values. A place counts slots through all ciphertexts, as the
/// engine's program does.
#[derive(Clone)]
pub struct Placement {
    /// The attempts of the pool.
    pub attempts: usize,
    /// The length of the chain of fair bits.
    pub chain: usize,
    /// The MAC stacks.
    pub stacks: Stacks,
    first: [usize; 4],
    groups: [usize; 4],
    layout: Layout,
}

impl Placement {
    /// The placement of a pool, or None if it has no attempt, the chain is shorter than 3, or it exceeds the engine's
    /// caps.
    pub fn new(attempts: usize, chain: usize) -> Option<Self> {
        // A group holds one unit a slot, so these bounds refuse no pool within the caps, and what follows stays small.
        let most = CAPS[0] * SLOTS;
        if attempts == 0 || chain < 3 || attempts > most || chain > most / attempts {
            return None;
        }
        let stacks = Stacks::new(&vec![MASKS; (2 * attempts).div_ceil(SLOTS)]);
        let (mut first, mut groups, mut at) = ([0; 4], [0; 4], stacks.ciphertexts());
        for k in 0..4 {
            first[k] = at;
            groups[k] = (KINDS[k].units(chain) * attempts).div_ceil(SLOTS);
            at += groups[k] * KINDS[k].ciphertexts();
        }
        if at > CAPS[0] {
            return None;
        }
        let mut pairs = stacks.pairs();
        let mut opened = Vec::new();
        for k in 0..4 {
            let used_all = KINDS[k].units(chain) * attempts;
            for g in 0..groups[k] {
                let base = first[k] + g * KINDS[k].ciphertexts();
                let used = (used_all - g * SLOTS).min(SLOTS);
                group(KINDS[k], base, used, &mut pairs, &mut opened);
            }
        }
        if pairs.len() > CAPS[1] {
            return None;
        }
        let layout = Layout::new(at, &pairs, &opened, TOSSES, 0);
        Some(Self { attempts, chain, stacks, first, groups, layout })
    }

    /// The layout for the engine.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// The ciphertext of offset off in the group of unit u of a kind, and the unit's slot.
    fn at(&self, kind: usize, u: usize, off: usize) -> usize {
        let (g, slot) = (u / SLOTS, u % SLOTS);
        debug_assert!(g < self.groups[kind], "a unit lies in a group");
        SLOTS * (self.first[kind] + g * KINDS[kind].ciphertexts() + off) + slot
    }

    fn kind_index(kind: Kind) -> usize {
        match kind {
            Kind::One => 0,
            Kind::Pair => 1,
            Kind::Base => 2,
            Kind::Five => 3,
        }
    }

    /// The place of a sign's source in attempt k.
    pub fn sign(&self, sign: Sign, k: usize) -> usize {
        let (kind, r, off) = unit_of(sign, self.chain);
        let u = k * kind.units(self.chain) + r;
        self.at(Self::kind_index(kind), u, off)
    }

    /// The place of twin j of a sign in attempt k.
    pub fn twin(&self, sign: Sign, j: usize, k: usize) -> usize {
        assert!(j < twins(sign, self.chain), "the sign has such a twin");
        let (kind, r, _) = unit_of(sign, self.chain);
        let u = k * kind.units(self.chain) + r;
        let off = match kind {
            Kind::One => 1,
            Kind::Base => 3,
            _ => 1 + j,
        };
        self.at(Self::kind_index(kind), u, off)
    }

    /// The place of coordinate l of the key of attempt k's MAC row, at its first place, or at its second if later.
    pub fn key(&self, k: usize, later: bool, l: usize) -> usize {
        self.stacks.key(2 * k + later as usize, l)
    }

    /// The place of mask v of attempt k's MAC row, and whether it lies at the row's second place.
    pub fn mask(&self, k: usize, v: usize) -> (usize, bool) {
        let later = v >= MASKS;
        (self.stacks.mask(2 * k + later as usize, v % MASKS), later)
    }

    /// The largest sum of a row of B^2, where B holds 1 for each pair of two ciphertexts and 2 for each square.
    pub fn largest_row(&self) -> usize {
        let c = self.layout.ciphertexts();
        let mut b = vec![0usize; c * c];
        for p in 0..self.layout.pairs() {
            let [x, y] = self.layout.pair(p);
            if x == y {
                b[c * x + x] += 2;
            } else {
                b[c * x + y] += 1;
                b[c * y + x] += 1;
            }
        }
        let mut degree = vec![0usize; c];
        for x in 0..c {
            for y in 0..c {
                degree[x] += b[c * x + y];
            }
        }
        let mut largest = 0;
        for x in 0..c {
            let mut sum = 0;
            for y in 0..c {
                sum += b[c * x + y] * degree[y];
            }
            largest = largest.max(sum);
        }
        largest
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_value_has_a_place_of_its_own_and_the_caps_hold() {
        for (attempts, chain) in [(1, 13), (48, 13), (1365, 13), (16384, 13), (16384, 22), (30000, 13)] {
            let p = Placement::new(attempts, chain).expect("within the caps");
            assert!(p.largest_row() <= CAPS[2], "{attempts} {chain}: {}", p.largest_row());
            let mut seen = std::collections::HashSet::new();
            // Every attempt of the small pools, and 64 spread over the large ones.
            let mut ks: Vec<usize> = if attempts <= 1365 {
                (0..attempts).collect()
            } else {
                (0..64).map(|i| i * (attempts - 1) / 63).collect()
            };
            ks.dedup();
            for k in ks {
                let mut signs: Vec<Sign> = (0..chain).map(Sign::Chain).collect();
                signs.extend((0..INDEX).map(Sign::Index));
                for &s in &signs {
                    assert!(seen.insert(p.sign(s, k)), "{s:?} {k}");
                    for j in 0..twins(s, chain) {
                        assert!(seen.insert(p.twin(s, j, k)), "{s:?} {j} {k}");
                        let _ = p.layout().product(p.sign(s, k), p.twin(s, j, k));
                    }
                    let _ = p.layout().square(p.sign(s, k));
                    assert!(p.layout().shown(p.layout().square(p.sign(s, k))));
                }
                for l in 0..3 {
                    assert!(seen.insert(p.key(k, false, l)));
                    assert!(seen.insert(p.key(k, true, l)));
                }
                for v in 0..ROW {
                    let (m, later) = p.mask(k, v);
                    assert!(seen.insert(m));
                    let _ = p.layout().product(p.key(k, later, 0), m);
                }
            }
            for (a, b) in [(0, 1), (0, 2), (1, 2)] {
                let _ = p.layout().product(p.sign(Sign::Index(a), 0), p.sign(Sign::Index(b), 0));
            }
            let _ = p.layout().product(p.sign(Sign::Chain(chain - 2), 0), p.sign(Sign::Chain(chain - 1), 0));
        }
        // Controls: a pool past the caps, and a chain too short.
        assert!(Placement::new(60_000, 22).is_none());
        assert!(Placement::new(10, 2).is_none());
    }

    #[test]
    fn the_cap_check_sees_a_dense_group() {
        // Control: four signs with all their products, as a table on four base signs would need, pass 24.
        let pairs = [[0, 0], [1, 1], [2, 2], [3, 3], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
        let layout = Layout::new(4, &pairs, &[], 3, 0);
        let p = Placement {
            attempts: 1,
            chain: 3,
            stacks: Stacks::new(&[3]),
            first: [0; 4],
            groups: [0; 4],
            layout,
        };
        assert_eq!(p.largest_row(), 25);
    }
}
