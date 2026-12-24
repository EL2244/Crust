//! Where each random value of key generation lies among the engine's slots, and the layout of ciphertexts and pairs
//! that follows. This is a copy of moulin-unaided's placement for a session with no attempts, kept apart since that crate's
//! proofs read its own.
//!
//! A session lists its sets of MAC rows and two kinds of regions: twins (two slots whose product it needs) and free
//! values (slots of a squared ciphertext, for the sources of signs and for masks of squares). Rows take places in
//! stacks first. Twins then take spare places and further ciphertexts, and ciphertexts are squared until the free
//! values fit.
use core::ops::Range;

use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::mac::{KEYS, Placed, Stacks};
use moulin_mpc::program::{Program, Wire, Wires};

/// What the engine does with the square of a value. In a twin of signs the source is the left slot and its square
/// opens; in a twin of trits the source is the right slot and its square stays hidden.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Square {
    /// No square is formed.
    Unasked,
    /// The square is formed and stays hidden.
    Held,
    /// The square is formed and opens.
    Opened,
}

/// A set of MAC rows with this many masks each.
#[derive(Clone, Copy)]
pub struct Set {
    /// The rows.
    pub rows: usize,
    /// The masks of each row.
    pub masks: usize,
}

/// A run of twins or free values.
#[derive(Clone, Copy)]
pub struct Region {
    /// The values.
    pub count: usize,
    /// What happens to the square of each.
    pub square: Square,
}

/// What a session needs. Twins whose square opens come last.
pub struct Needs {
    /// The masks at one place of a stack.
    pub masks: usize,
    /// The sets of rows, in order.
    pub sets: Vec<Set>,
    /// The regions of twins.
    pub twins: Vec<Region>,
    /// The regions of free values.
    pub free: Vec<Region>,
    /// The tosses to which the parties commit.
    pub tosses: usize,
}

/// A ciphertext of stacks or twins with this many empty slots may be squared to give free slots.
const SQUARED_EMPTY: usize = 5_461;

fn total(regions: &[Region]) -> usize {
    let mut sum = 0;
    for i in 0..regions.len() {
        sum += regions[i].count;
    }
    sum
}

/// The number of the first value of each region.
fn starts(regions: &[Region]) -> Vec<usize> {
    let (mut starts, mut next) = (Vec::with_capacity(regions.len()), 0);
    for i in 0..regions.len() {
        starts.push(next);
        next += regions[i].count;
    }
    starts
}

/// The places or slots that hold something.
struct Taken(Vec<bool>);

impl Taken {
    fn free(&self, at: usize) -> bool {
        at >= self.0.len() || !self.0[at]
    }

    fn take(&mut self, at: usize) {
        while self.0.len() <= at {
            self.0.push(false);
        }
        assert!(!self.0[at], "a place holds one row, and a slot one value");
        self.0[at] = true;
    }

    /// Takes the first count that are free from first on.
    fn first(&mut self, first: usize, count: usize) -> Vec<u32> {
        let (mut found, mut at) = (Vec::with_capacity(count), first);
        while found.len() < count {
            if self.free(at) {
                self.take(at);
                found.push(at as u32);
            }
            at += 1;
        }
        found
    }

    /// The free slots of ciphertext k.
    fn empty(&self, k: usize) -> usize {
        let mut count = 0;
        for at in SLOTS * k..SLOTS * (k + 1) {
            if self.free(at) {
                count += 1;
            }
        }
        count
    }
}

/// The places of each set, one after the other, the stacks, and the places that are taken.
fn place(needs: &Needs) -> (Vec<Placed>, Stacks, Taken) {
    let (mut taken, mut next, mut places) = (Taken(Vec::new()), 0, Vec::with_capacity(needs.sets.len()));
    for s in 0..needs.sets.len() {
        let count = needs.sets[s].rows * needs.sets[s].masks.div_ceil(needs.masks);
        places.push(taken.first(next, count));
        next += count;
    }
    let masks = vec![needs.masks; taken.0.len().div_ceil(SLOTS)];
    let (stacks, mut sets) = (Stacks::new(&masks), Vec::with_capacity(needs.sets.len()));
    for s in 0..needs.sets.len() {
        sets.push(Placed::new(&stacks, places[s].clone(), needs.sets[s].rows, needs.sets[s].masks));
    }
    (sets, stacks, taken)
}

/// Takes the slots of the keys and masks of a set.
fn take_rows(slots: &mut Taken, set: &Placed) {
    for r in 0..set.rows() {
        for k in 0..set.masks() {
            slots.take(set.mask(r, k).0 as usize);
            if k == 0 || set.place(r, k) != set.place(r, k - 1) {
                for l in 0..KEYS {
                    slots.take(set.key_beside(r, k, l).0 as usize);
                }
            }
        }
    }
}

/// The left and right slots of each twin. Twins whose square does not open take spare places first, twin l of a place
/// in key l and mask l. The others take pairs of ciphertexts from ciphertext first on.
fn twin_slots(twins: &[Region], stacks: &Stacks, places: &Taken, first: usize) -> (Vec<[u32; 2]>, usize) {
    let (mut unasked, mut slots) = (0, Vec::new());
    for i in 0..twins.len() {
        if twins[i].square != Square::Opened {
            unasked += twins[i].count;
        }
    }
    for place in 0..SLOTS * stacks.count() {
        if places.free(place) {
            for l in 0..stacks.masks_at(place) {
                if slots.len() < unasked {
                    slots.push([stacks.key(place, l) as u32, stacks.mask(place, l) as u32]);
                }
            }
        }
    }
    let rest = total(twins) - slots.len();
    for v in 0..rest {
        let left = SLOTS * (first + 2 * (v / SLOTS)) + v % SLOTS;
        slots.push([left as u32, (left + SLOTS) as u32]);
    }
    (slots, 2 * rest.div_ceil(SLOTS))
}

/// The squared ciphertexts, rising: each that holds a value whose square is asked, each with enough empty slots while
/// the free values do not yet fit, and then the fewest new ones.
fn squared(slots: &Taken, asked: &[bool], need: usize) -> Vec<usize> {
    let (mut squared, mut have) = (Vec::new(), 0);
    for k in 0..asked.len() {
        let empty = slots.empty(k);
        if asked[k] || empty >= SQUARED_EMPTY && have < need {
            squared.push(k);
            have += empty;
        }
    }
    let mut next = asked.len();
    while have < need {
        squared.push(next);
        next += 1;
        have += SLOTS;
    }
    squared
}

/// The runs of slots whose squares open, each as the number of its pair and a range of slots.
fn opened_squares(open: &Taken, squared: &[usize], first_pair: usize) -> Vec<(usize, Range<usize>)> {
    let mut runs = Vec::new();
    for i in 0..squared.len() {
        let (base, mut start) = (SLOTS * squared[i], SLOTS);
        for c in 0..SLOTS + 1 {
            let opens = c < SLOTS && !open.free(base + c);
            if opens && start == SLOTS {
                start = c;
            }
            if !opens && start != SLOTS {
                runs.push((first_pair + i, start..c));
                start = SLOTS;
            }
        }
    }
    runs
}

/// Marks each ciphertext that holds a twin's source, and each such source whose square opens.
fn twin_squares(regions: &[Region], twins: &[[u32; 2]], asked: &mut [bool], open: &mut Taken) {
    let mut v = 0;
    for i in 0..regions.len() {
        let square = regions[i].square;
        for _ in 0..regions[i].count {
            if square == Square::Held {
                asked[twins[v][1] as usize / SLOTS] = true;
            } else if square == Square::Opened {
                asked[twins[v][0] as usize / SLOTS] = true;
                open.take(twins[v][0] as usize);
            }
            v += 1;
        }
    }
}

/// The first empty slots of the squared ciphertexts.
fn free_slots(slots: &Taken, squared: &[usize], need: usize) -> Vec<u32> {
    let mut free = Vec::with_capacity(need);
    for i in 0..squared.len() {
        for at in SLOTS * squared[i]..SLOTS * (squared[i] + 1) {
            if slots.free(at) && free.len() < need {
                free.push(at as u32);
            }
        }
    }
    free
}

/// Marks each free value whose square opens.
fn free_squares(regions: &[Region], free: &[u32], open: &mut Taken) {
    let mut v = 0;
    for i in 0..regions.len() {
        let square = regions[i].square;
        for _ in 0..regions[i].count {
            if square == Square::Opened {
                open.take(free[v] as usize);
            }
            v += 1;
        }
    }
}

/// Where each value of a session lies, with the layout.
pub struct Placement {
    layout: Layout,
    sets: Vec<Placed>,
    twins: Vec<[u32; 2]>,
    free: Vec<u32>,
    twin_starts: Vec<usize>,
    free_starts: Vec<usize>,
}

impl Placement {
    /// Places what a session needs.
    pub fn new(needs: Needs) -> Self {
        let (sets, stacks, places) = place(&needs);
        let (first_twin, mut slots) = (stacks.ciphertexts(), Taken(Vec::new()));
        for s in 0..sets.len() {
            take_rows(&mut slots, &sets[s]);
        }
        let (twins, twin_ciphertexts) = twin_slots(&needs.twins, &stacks, &places, first_twin);
        for v in 0..2 * twins.len() {
            slots.take(twins[v / 2][v % 2] as usize);
        }
        let fixed = first_twin + twin_ciphertexts;
        let (mut asked, mut open, need) = (vec![false; fixed], Taken(Vec::new()), total(&needs.free));
        twin_squares(&needs.twins, &twins, &mut asked, &mut open);
        let squared = squared(&slots, &asked, need);
        let free = free_slots(&slots, &squared, need);
        free_squares(&needs.free, &free, &mut open);
        let mut pairs = stacks.pairs();
        for i in 0..(fixed - first_twin) / 2 {
            pairs.push([first_twin + 2 * i, first_twin + 2 * i + 1]);
        }
        let (opened, mut ciphertexts) = (opened_squares(&open, &squared, pairs.len()), fixed);
        for i in 0..squared.len() {
            pairs.push([squared[i], squared[i]]);
            if squared[i] >= ciphertexts {
                ciphertexts = squared[i] + 1;
            }
        }
        let layout = Layout::new(ciphertexts, &pairs, &opened, needs.tosses, 0);
        let (twin_starts, free_starts) = (starts(&needs.twins), starts(&needs.free));
        Self { layout, sets, twins, free, twin_starts, free_starts }
    }

    /// The layout of ciphertexts and pairs.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// All sets of rows, in order.
    pub fn rows(&self) -> Vec<Placed> {
        self.sets.clone()
    }

    /// The left and right slots of count twins of a region, from its twin first on.
    pub fn twins(&self, program: &mut Program, region: usize, first: usize, count: usize) -> [Wires; 2] {
        let (mut left, mut right) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for v in self.twin_starts[region] + first..self.twin_starts[region] + first + count {
            left.push(Wire(self.twins[v][0]));
            right.push(Wire(self.twins[v][1]));
        }
        [program.list(&left), program.list(&right)]
    }

    fn slots(program: &mut Program, slots: &[u32]) -> Wires {
        let mut wires = Vec::with_capacity(slots.len());
        for i in 0..slots.len() {
            wires.push(Wire(slots[i]));
        }
        program.list(&wires)
    }

    /// count free values of a region, from its value first on.
    pub fn free(&self, program: &mut Program, region: usize, first: usize, count: usize) -> Wires {
        let start = self.free_starts[region] + first;
        Self::slots(program, &self.free[start..start + count])
    }
}
