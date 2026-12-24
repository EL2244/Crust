//! Where each random value of a session lies among the engine's slots, and the layout of ciphertexts and pairs that
//! follows.
//!
//! A session lists its sets of MAC rows and three kinds of regions: twins (two slots whose product it needs), plain
//! values (no product) and free values (slots of a squared ciphertext, for signs and for masks of squares). Rows take
//! places in stacks first. Twins then take spare places and further ciphertexts, plain values take empty slots, and
//! ciphertexts are squared until the free values fit.
use core::ops::Range;

use moulin_core::dist::{
    ATTEMPTS, BITS, BLOCK, CANDIDATE_BITS, CANDIDATES, COORDINATES, NOISE_BITS, NUMBER_BITS, NUMBERS, SIGNS,
};
use moulin_core::params::{KeyDist, WIDE_KEY_SIGNS};

use crate::gadgets::NOISE_MASKS;
use crate::layout::{Layout, SLOTS};
use crate::mac::{KEYS, MASKS, Placed, Stacks};
use crate::program::{Program, Wire, Wires};

/// The key vector (s, Gram values, 0, 0) has 2,946 values, which are 982 elements of the cubic extension.
pub const KEY_VECTOR: usize = 2_946;
pub const KEY_ROWS: usize = KEY_VECTOR / 3;
/// The key vector with the long-term MAC key chi and the MACs of its elements.
pub const KEY_WITH_MACS: usize = 2 * KEY_VECTOR + 3;
/// The Gram values, which are Gamma' for FIPS 204's key and Gamma for the lopsided key.
pub const GRAM: usize = 128;
/// The test row carries the NTT slots of x and of x times the key's masks, the Gram values' masks, and E + r.
pub const SLOTS_OF_U: usize = 256;
pub const TEST_ROW_MASKS: usize = COORDINATES + SLOTS_OF_U + GRAM + 1;
/// The rows that hide w, with three bare masks each, and the rows of the cover, with one mask each.
pub const DIGIT_ROWS: usize = 256;
pub const COVER_ROWS: usize = 429;
/// The rows of share conversion, each with s1 and three bare masks, and the rows of the late seed.
pub const CONVERSION_ROWS: usize = 7;
const CONVERSION_MASKS: usize = 1_283;
const SEED_ROWS: usize = 4;
/// The rows that open t, two for each root of X^256 + 1, with five values of s1 and three of s2 + q kappa.
pub const T_ROWS: usize = 512;
pub const T_MASKS: usize = 8;
/// The bits of each number that masks a quotient of t by q, the candidates of the key test and its masks.
pub const QUOTIENT_BITS: usize = 20;
pub const KEY_CANDIDATES: usize = 6;
const KEY_TEST_MASKS: usize = 649;
/// The random values bl_1 to bl_6 that hide the six sums of the test on dealt shares (C9).
pub const DEAL_SUMS: usize = 6;

/// The sets of rows of a key session, by their numbers. Key generation has the bits of the key test and the rows of t
/// where resharing has the key rows. The product row comes last.
pub const CONVERSION: usize = 0;
pub const SEED: usize = 1;
pub const TEST_BITS: usize = 2;
pub const T: usize = 3;
pub const KEYGEN_PRODUCT: usize = 4;
pub const RESHARED_KEY: usize = 2;
/// In a batch the key rows come first, then three sets for each attempt, the product row and the cover rows.
pub const BATCH_KEY: usize = 0;

/// A ciphertext of stacks, copies or twins with this many empty slots may be squared to give free slots.
const SQUARED_EMPTY: usize = 5_461;
/// The places that the test row, the cell row and the digit rows of one attempt take.
const ATTEMPT_PLACES: usize = TEST_ROW_MASKS / MASKS + moulin_core::dist::CELLS / MASKS + DIGIT_ROWS;
/// The sources of an attempt's bits: twelve numbers, the low bits of E and two candidates.
const ATTEMPT_SIGNS: usize = NUMBERS * NUMBER_BITS + NOISE_BITS + CANDIDATES * CANDIDATE_BITS;
/// The runs of signs of a block.
pub const BLOCK_RUNS: usize = SIGNS + BITS;

/// Where a set of rows lies: after the rows before it, on the grid of attempt i, or on places that no other row takes.
#[derive(Clone, Copy)]
enum At {
    Next,
    Grid(usize),
    Spare,
}

#[derive(Clone, Copy)]
struct Set {
    rows: usize,
    masks: usize,
    at: At,
}

/// What the engine does with the square of a value. In a twin of signs the source is the left slot and its square
/// opens; in a twin of trits the source is the right slot and its square stays hidden.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Square {
    Unasked,
    Held,
    Opened,
}

#[derive(Clone, Copy)]
struct Region {
    count: usize,
    square: Square,
}

/// What a session needs. Twins whose square opens come last.
struct Needs {
    masks: usize,
    sets: Vec<Set>,
    twins: Vec<Region>,
    plain: usize,
    free: Vec<Region>,
    tosses: usize,
    attempts: usize,
}

const fn set(rows: usize, masks: usize, at: At) -> Set {
    Set { rows, masks, at }
}

const fn region(count: usize, square: Square) -> Region {
    Region { count, square }
}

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

/// The first place of attempt i. The key rows end in the third run of 1,363 places, and a stack holds twelve.
/// So the masks of x lie at the same slots in each stack, and one copy of the key's masks serves many attempts.
const fn grid(i: usize) -> usize {
    let (run, runs) = ((3 * KEY_ROWS).div_ceil(ATTEMPT_PLACES) + i, SLOTS / ATTEMPT_PLACES);
    SLOTS * (run / runs) + ATTEMPT_PLACES * (run % runs)
}

/// The places that a set takes with this many masks a place.
const fn places_for(set: Set, masks: usize) -> usize {
    set.rows * set.masks.div_ceil(masks)
}

/// The places of the sets that lie in order or on the grid, with none for the others, and the end of the last.
fn fixed_places(needs: &Needs, taken: &mut Taken) -> (Vec<Vec<u32>>, usize) {
    let (mut places, mut next) = (Vec::with_capacity(needs.sets.len()), 0);
    for s in 0..needs.sets.len() {
        let set = needs.sets[s];
        let (least, count) = match set.at {
            At::Spare => (0, 0),
            At::Next => (0, places_for(set, needs.masks)),
            At::Grid(i) => (grid(i), places_for(set, needs.masks)),
        };
        if least > next {
            next = least;
        }
        places.push(taken.first(next, count));
        next += count;
    }
    (places, next)
}

/// The places of each set, the stacks, and the places that are taken. Stacks past those of the sets with fixed places
/// hold cover rows, with one mask a place.
fn place(needs: &Needs) -> (Vec<Placed>, Stacks, Taken) {
    let (mut taken, mut spare) = (Taken(Vec::new()), 0);
    let (mut places, end) = fixed_places(needs, &mut taken);
    let fixed = end.div_ceil(SLOTS);
    for s in 0..needs.sets.len() {
        let set = needs.sets[s];
        if places[s].is_empty() {
            places[s] = taken.first(spare, places_for(set, needs.masks));
            spare = places[s][places[s].len() - 1] as usize + 1;
            assert!(set.masks == 1 || spare <= SLOTS * fixed, "a cover stack holds rows of one mask alone");
        }
    }
    let mut masks = Vec::new();
    for stack in 0..taken.0.len().div_ceil(SLOTS) {
        masks.push(if stack < fixed { needs.masks } else { 1 });
    }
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

/// The mark of a copy slot that no mask of x meets.
const UNMET: u32 = u32::MAX;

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

/// Where each value of one kind of session lies, with the layout.
pub struct Placement {
    layout: Layout,
    sets: Vec<Placed>,
    /// The first ciphertext of the copies of the key's masks. For each slot of the three copies, the number of the mask
    /// of x that meets it, and its number among the slots that are met.
    copies: usize,
    met: Vec<u32>,
    copy_numbers: Vec<u32>,
    twins: Vec<[u32; 2]>,
    plain: Vec<u32>,
    free: Vec<u32>,
    /// The number of the first value of each region.
    twin_starts: Vec<usize>,
    free_starts: Vec<usize>,
}

/// For each slot of the three copies, the number of the mask of x that meets it.
fn met(sets: &[Placed], attempts: usize) -> Vec<u32> {
    let mut met = vec![UNMET; if attempts > 0 { SLOTS * MASKS } else { 0 }];
    for an in 0..attempts * COORDINATES {
        let (a, n) = (an / COORDINATES, an % COORDINATES);
        let at = SLOTS * (n % MASKS) + sets[1 + 3 * a].place(0, n) % SLOTS;
        assert!(met[at] == UNMET || met[at] == n as u32, "a copy meets one NTT slot of x");
        met[at] = n as u32;
    }
    met
}

/// Takes the copy slots that are met, and numbers them.
fn take_copies(slots: &mut Taken, met: &[u32], first: usize) -> Vec<u32> {
    let (mut numbers, mut count) = (vec![UNMET; met.len()], 0);
    for at in 0..met.len() {
        if met[at] != UNMET {
            slots.take(SLOTS * first + at);
            numbers[at] = count;
            count += 1;
        }
    }
    numbers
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

/// The pairs of rows, of masks with copies, and of twins. The copies lie from ciphertext copies up to twins, and the
/// twins from there up to end.
fn pairs(stacks: &Stacks, copies: usize, twins: usize, end: usize) -> Vec<[usize; 2]> {
    let mut pairs = stacks.pairs();
    for sj in 0..stacks.count() * (twins - copies) {
        let (s, j) = (sj / MASKS, sj % MASKS);
        if stacks.masks_at(SLOTS * s) == MASKS {
            pairs.push([stacks.first(s) + KEYS + j, copies + j]);
        }
    }
    for i in 0..(end - twins) / 2 {
        pairs.push([twins + 2 * i, twins + 2 * i + 1]);
    }
    pairs
}

impl Placement {
    fn new(needs: Needs) -> Self {
        let (sets, stacks, places) = place(&needs);
        let (copies, mut slots) = (stacks.ciphertexts(), Taken(Vec::new()));
        for s in 0..sets.len() {
            take_rows(&mut slots, &sets[s]);
        }
        let met = met(&sets, needs.attempts);
        let (copy_numbers, first_twin) = (take_copies(&mut slots, &met, copies), copies + met.len() / SLOTS);
        let (twins, twin_ciphertexts) = twin_slots(&needs.twins, &stacks, &places, first_twin);
        for v in 0..2 * twins.len() {
            slots.take(twins[v / 2][v % 2] as usize);
        }
        let (fixed, plain) = (first_twin + twin_ciphertexts, slots.first(0, needs.plain));
        assert!(slots.0.len() <= SLOTS * fixed, "the empty slots hold the plain values");
        let (mut asked, mut open, need) = (vec![false; fixed], Taken(Vec::new()), total(&needs.free));
        twin_squares(&needs.twins, &twins, &mut asked, &mut open);
        let squared = squared(&slots, &asked, need);
        let free = free_slots(&slots, &squared, need);
        free_squares(&needs.free, &free, &mut open);
        let (mut pairs, mut ciphertexts) = (pairs(&stacks, copies, first_twin, fixed), fixed);
        let opened = opened_squares(&open, &squared, pairs.len());
        for i in 0..squared.len() {
            pairs.push([squared[i], squared[i]]);
            if squared[i] >= ciphertexts {
                ciphertexts = squared[i] + 1;
            }
        }
        let layout = Layout::new(ciphertexts, &pairs, &opened, needs.tosses, needs.attempts);
        let (twin_starts, free_starts) = (starts(&needs.twins), starts(&needs.free));
        Self { layout, sets, copies, met, copy_numbers, twins, plain, free, twin_starts, free_starts }
    }

    /// Key generation. A wide key takes 12,544 signs, and a key of FIPS 204 takes 5,632 trits.
    pub fn keygen(key: KeyDist) -> Self {
        let mut twins = vec![region(11 * GRAM, Square::Unasked)];
        let mut signs = WIDE_KEY_SIGNS;
        if key == KeyDist::Fips204 {
            twins.push(region(2 * COORDINATES, Square::Held));
            signs = 0;
        }
        Self::new(Needs {
            masks: 2,
            sets: vec![
                set(CONVERSION_ROWS, CONVERSION_MASKS, At::Next),
                set(SEED_ROWS, 3, At::Next),
                set(1, 2, At::Next),
                set(T_ROWS, T_MASKS, At::Next),
                set(1, KEY_VECTOR, At::Spare),
            ],
            twins,
            plain: KEY_WITH_MACS + DEAL_SUMS,
            free: vec![
                region(signs, Square::Opened),
                region(1_536 * QUOTIENT_BITS, Square::Opened),
                region(KEY_CANDIDATES * CANDIDATE_BITS, Square::Opened),
                region(KEY_TEST_MASKS, Square::Held),
            ],
            tosses: 4,
            attempts: 0,
        })
    }

    /// Resharing, at the old signers.
    pub fn reshare() -> Self {
        Self::new(Needs {
            masks: 2,
            sets: vec![
                set(CONVERSION_ROWS, CONVERSION_MASKS, At::Next),
                set(SEED_ROWS, 3, At::Next),
                set(KEY_ROWS, 9, At::Next),
                set(1, KEY_VECTOR, At::Spare),
            ],
            twins: Vec::new(),
            plain: DEAL_SUMS + KEY_VECTOR,
            free: Vec::new(),
            tosses: 3,
            attempts: 0,
        })
    }

    /// A batch of this many attempts, a multiple of four.
    pub fn batch(attempts: usize) -> Self {
        assert!(
            attempts > 0 && attempts / ATTEMPTS * ATTEMPTS == attempts,
            "attempts come in blocks of four"
        );
        let (mut sets, mut twins, mut free) = (vec![set(KEY_ROWS, 9, At::Next)], Vec::new(), Vec::new());
        for i in 0..attempts {
            sets.push(set(1, TEST_ROW_MASKS, At::Grid(i)));
            sets.push(set(1, moulin_core::dist::CELLS, At::Grid(i)));
            sets.push(set(DIGIT_ROWS, 3, At::Grid(i)));
        }
        sets.push(set(1, KEY_VECTOR, At::Spare));
        for _ in 0..attempts {
            sets.push(set(COVER_ROWS, 1, At::Spare));
        }
        for _ in 0..attempts / ATTEMPTS {
            twins.push(region(BLOCK, Square::Unasked));
            free.push(region(BLOCK_RUNS * BLOCK, Square::Opened));
        }
        for _ in 0..attempts / ATTEMPTS {
            twins.push(region(BLOCK, Square::Opened));
        }
        for _ in 0..attempts {
            free.push(region(ATTEMPT_SIGNS, Square::Opened));
            free.push(region(NOISE_MASKS, Square::Held));
        }
        Self::new(Needs { masks: MASKS, sets, twins, plain: KEY_VECTOR, free, tosses: 3, attempts })
    }

    /// A batch, with one slot that it leaves empty for the loading and one for each attempt.
    pub fn batch_with_blinds(attempts: usize) -> (Self, Vec<Wire>) {
        let placement = Self::batch(attempts);
        let blinds = placement.unused(1 + attempts);
        (placement, blinds)
    }

    /// Resharing, with one slot that it leaves empty.
    pub fn reshare_with_blind() -> (Self, Vec<Wire>) {
        let placement = Self::reshare();
        let blinds = placement.unused(1);
        (placement, blinds)
    }

    /// The first count slots that hold no value.
    fn unused(&self, count: usize) -> Vec<Wire> {
        let (mut slots, mut out) = (Taken(Vec::new()), Vec::with_capacity(count));
        for s in 0..self.sets.len() {
            take_rows(&mut slots, &self.sets[s]);
        }
        take_copies(&mut slots, &self.met, self.copies);
        for v in 0..2 * self.twins.len() {
            slots.take(self.twins[v / 2][v % 2] as usize);
        }
        for i in 0..self.plain.len() {
            slots.take(self.plain[i] as usize);
        }
        for i in 0..self.free.len() {
            slots.take(self.free[i] as usize);
        }
        let found = slots.first(0, count);
        assert!(slots.0.len() <= SLOTS * self.layout.ciphertexts(), "the ciphertexts hold these slots");
        for i in 0..count {
            out.push(Wire(found[i]));
        }
        out
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// The attempts of a batch, and 0 in other sessions.
    pub fn attempts(&self) -> usize {
        self.layout.attempts
    }

    /// All sets of rows, in the order of their numbers.
    pub fn rows(&self) -> Vec<Placed> {
        self.sets.clone()
    }

    /// The left and right slots of count twins of a region.
    fn twins(&self, program: &mut Program, region: usize, count: usize) -> [Wires; 2] {
        let (mut left, mut right) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for v in self.twin_starts[region]..self.twin_starts[region] + count {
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

    fn plain(&self, program: &mut Program, first: usize, count: usize) -> Wires {
        Self::slots(program, &self.plain[first..first + count])
    }

    /// count free slots of a region, from its slot first on.
    fn free(&self, program: &mut Program, region: usize, first: usize, count: usize) -> Wires {
        let start = self.free_starts[region] + first;
        Self::slots(program, &self.free[start..start + count])
    }
}

/// The values of a batch.
impl Placement {
    /// The masks of the key's MACs, in a batch and in a resharing. They are the last plain values.
    pub fn mac_masks(&self, program: &mut Program) -> Wires {
        self.plain(program, self.plain.len() - KEY_VECTOR, KEY_VECTOR)
    }

    /// The copy slots that masks of x meet, rising, with the number 256 b + k of the mask at each.
    pub fn copies(&self) -> (Vec<Wire>, Vec<usize>) {
        let (mut copies, mut met) = (Vec::new(), Vec::new());
        for at in 0..self.met.len() {
            if self.met[at] != UNMET {
                copies.push(Wire::slot(SLOTS * self.copies + at));
                met.push(self.met[at] as usize);
            }
        }
        (copies, met)
    }

    /// The number, among the copy slots, of the one that mask j of attempt a's test row meets.
    pub fn first_copy(&self, a: usize, j: usize) -> usize {
        self.copy_numbers[SLOTS * j + self.sets[1 + 3 * a].place(0, j) % SLOTS] as usize
    }

    /// The two masks of the product in each entry of a block.
    pub fn entry_masks(&self, program: &mut Program, block: usize) -> [Wires; 2] {
        self.twins(program, block, BLOCK)
    }

    /// The sources of a block's last signs, with their masks.
    pub fn last_signs(&self, program: &mut Program, block: usize) -> [Wires; 2] {
        self.twins(program, self.attempts() / ATTEMPTS + block, BLOCK)
    }

    /// The sources of run j of a block's signs.
    pub fn block_run(&self, program: &mut Program, block: usize, j: usize) -> Wires {
        self.free(program, block, BLOCK * j, BLOCK)
    }

    /// count sources of attempt a's bits from number first on: the numbers, the low bits and the candidates in turn.
    pub fn attempt_bits(&self, program: &mut Program, a: usize, first: usize, count: usize) -> Wires {
        self.free(program, self.attempts() / ATTEMPTS + 2 * a, first, count)
    }

    /// The masks of attempt a's noise.
    pub fn noise_masks(&self, program: &mut Program, a: usize) -> Wires {
        self.free(program, self.attempts() / ATTEMPTS + 2 * a + 1, 0, NOISE_MASKS)
    }
}

/// The values of key sessions.
impl Placement {
    /// The masks of the products that give Gamma.
    pub fn gram_masks(&self, program: &mut Program) -> [Wires; 2] {
        self.twins(program, 0, 11 * GRAM)
    }

    /// The sources of the trits and the masks of their squares.
    pub fn trit_sources(&self, program: &mut Program) -> [Wires; 2] {
        let [masks, sources] = self.twins(program, 1, 2 * COORDINATES);
        [sources, masks]
    }

    /// The values R that key generation deals.
    pub fn dealt_masks(&self, program: &mut Program) -> Wires {
        self.plain(program, 0, KEY_WITH_MACS)
    }

    /// The six values that hide the sums of the test on dealt shares.
    pub fn sum_masks(&self, program: &mut Program) -> Wires {
        self.plain(program, if self.plain.len() > KEY_WITH_MACS { KEY_WITH_MACS } else { 0 }, DEAL_SUMS)
    }

    /// The sources of the signs of a wide key.
    pub fn key_signs(&self, program: &mut Program) -> Wires {
        self.free(program, 0, 0, WIDE_KEY_SIGNS)
    }

    /// The sources of the bits of the quotient masks.
    pub fn quotient_bits(&self, program: &mut Program) -> Wires {
        self.free(program, 1, 0, 1_536 * QUOTIENT_BITS)
    }

    /// The sources of the bits of candidate c of the key test.
    pub fn candidate_bits(&self, program: &mut Program, c: usize) -> Wires {
        self.free(program, 2, CANDIDATE_BITS * c, CANDIDATE_BITS)
    }

    /// The masks of the key test.
    pub fn test_masks(&self, program: &mut Program) -> Wires {
        self.free(program, 3, 0, KEY_TEST_MASKS)
    }
}

/// For tests that a reused value is found.
#[cfg(test)]
impl Placement {
    /// Puts free value to in the slot of free value from, and gives the first value of each free region.
    pub fn reuse_free(&mut self, from: usize, to: usize) -> &[usize] {
        self.free[to] = self.free[from];
        &self.free_starts
    }
}

#[cfg(test)]
mod tests;
