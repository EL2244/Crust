//! Where each random value of a block lies among the engine's slots. The rule is that of a batch, with one change: each
//! group of full stacks has a triple of copies of its own, which keeps the norm of the layout's matrix low.
use core::ops::Range;

use moulin_core::dist::{CANDIDATE_BITS, CANDIDATES, CELLS, COORDINATES, NOISE_BITS, NUMBER_BITS, NUMBERS};
use moulin_lines::profile::Profile;
use moulin_mpc::gadgets::NOISE_MASKS;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::mac::{KEYS, MASKS, Placed, Stacks};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_unaided::placement::{COVER_ROWS, DIGIT_ROWS, KEY_ROWS, KEY_VECTOR, TEST_ROW_MASKS};

/// A ciphertext of stacks, copies or twins with this many empty slots may be squared to give free slots.
const SQUARED_EMPTY: usize = 5_461;
/// The places of a test row and of a cell row, and those of one attempt with its digit rows.
const TEST_PLACES: usize = TEST_ROW_MASKS / MASKS;
const CELL_PLACES: usize = CELLS / MASKS;
const ATTEMPT_PLACES: usize = TEST_PLACES + CELL_PLACES + DIGIT_ROWS;
/// The sources of an attempt's bits: twelve numbers, the low bits of E and two candidates.
const ATTEMPT_SIGNS: usize = NUMBERS * NUMBER_BITS + NOISE_BITS + CANDIDATES * CANDIDATE_BITS;
/// The values that a program makes beside the nonce stay below this number for each attempt, and moulin-mpc sets aside
/// room in units of the second number.
const MADE: usize = 30_000;
const ROOM: usize = 50_000;
/// The mark of a copy slot that no mask of x meets.
const UNMET: u32 = u32::MAX;

/// The places or slots that hold something.
struct Taken(Vec<bool>);

impl Taken {
    fn free(&self, at: usize) -> bool {
        at >= self.0.len() || !self.0[at]
    }

    fn take(&mut self, at: usize) {
        if self.0.len() <= at {
            self.0.resize(at + 1, false);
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

/// The first place of attempt a. The key rows end in the third run of 1,363 places, and a stack holds twelve.
/// So the masks of x lie at the same slots in each stack, and one copy of the key's masks serves many attempts.
const fn grid(a: usize) -> usize {
    SLOTS * ((a + 3) / 12) + ATTEMPT_PLACES * ((a + 3) % 12)
}

/// The sets of rows in the order of a batch: the key rows, three sets for each attempt, the product row and the cover
/// rows. It also gives the stacks, the count of full ones, and the places that are taken.
fn rows(attempts: usize) -> (Vec<Placed>, Stacks, usize, Taken) {
    let mut taken = Taken(Vec::new());
    let mut sets = vec![(taken.first(0, 3 * KEY_ROWS), KEY_ROWS, 9)];
    for a in 0..attempts {
        sets.push((taken.first(grid(a), TEST_PLACES), 1, TEST_ROW_MASKS));
        sets.push((taken.first(grid(a), CELL_PLACES), 1, CELLS));
        sets.push((taken.first(grid(a), DIGIT_ROWS), DIGIT_ROWS, 3));
    }
    let full = taken.0.len().div_ceil(SLOTS);
    sets.push((taken.first(0, KEY_ROWS), 1, KEY_VECTOR));
    let mut spare = 0;
    for _ in 0..attempts {
        let places = taken.first(spare, COVER_ROWS);
        spare = places[COVER_ROWS - 1] as usize;
        sets.push((places, COVER_ROWS, 1));
    }
    let mut masks = Vec::new();
    for s in 0..taken.0.len().div_ceil(SLOTS) {
        masks.push(if s < full { MASKS } else { 1 });
    }
    let (stacks, mut placed) = (Stacks::new(&masks), Vec::with_capacity(sets.len()));
    for s in 0..sets.len() {
        placed.push(Placed::new(&stacks, sets[s].0.clone(), sets[s].1, sets[s].2));
    }
    (placed, stacks, full, taken)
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

/// The slot, counted through all copies, that serves mask n of a test row: copy n mod 3 of the triple of its stack.
fn copy_slot(test: &Placed, group: usize, n: usize) -> usize {
    let place = test.place(0, n);
    SLOTS * (MASKS * (place / SLOTS / group) + n % MASKS) + place % SLOTS
}

/// For each slot of the copies, the number of the mask of x that meets it.
fn met(sets: &[Placed], attempts: usize, group: usize, copies: usize) -> Vec<u32> {
    let mut met = vec![UNMET; SLOTS * copies];
    for an in 0..attempts * COORDINATES {
        let (a, n) = (an / COORDINATES, an % COORDINATES);
        let at = copy_slot(&sets[1 + 3 * a], group, n);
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

/// The left and right slots of each twin. The twins of lines take spare places first, twin l of a place in key l and
/// mask l. The others, and then those of BySign, take pairs of ciphertexts from ciphertext first on.
fn twin_slots(profile: &Profile, stacks: &Stacks, places: &Taken, first: usize) -> (Vec<[u32; 2]>, usize) {
    let mut slots = Vec::with_capacity(profile.lines() + profile.coordinates());
    for place in 0..SLOTS * stacks.count() {
        if places.free(place) {
            for l in 0..stacks.masks_at(place) {
                if slots.len() < profile.lines() {
                    slots.push([stacks.key(place, l) as u32, stacks.mask(place, l) as u32]);
                }
            }
        }
    }
    let rest = profile.lines() + profile.coordinates() - slots.len();
    for v in 0..rest {
        let left = SLOTS * (first + 2 * (v / SLOTS)) + v % SLOTS;
        slots.push([left as u32, (left + SLOTS) as u32]);
    }
    (slots, 2 * rest.div_ceil(SLOTS))
}

/// The squared ciphertexts, rising: each that holds a source of BySign, each with enough empty slots while the free
/// values do not yet fit, and then the fewest new ones.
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

/// The pairs of rows, of masks with the copies of their group, and of twins. The copies follow the stacks, and the twins
/// lie from ciphertext twins up to end.
fn pairs(stacks: &Stacks, full: usize, group: usize, twins: usize, end: usize) -> Vec<[usize; 2]> {
    let mut pairs = stacks.pairs();
    for sj in 0..full * MASKS {
        let (s, j) = (sj / MASKS, sj % MASKS);
        pairs.push([stacks.first(s) + KEYS + j, stacks.ciphertexts() + MASKS * (s / group) + j]);
    }
    for i in 0..(end - twins) / 2 {
        pairs.push([twins + 2 * i, twins + 2 * i + 1]);
    }
    pairs
}

/// Where each value of a block lies, with the layout.
pub struct Placement {
    layout: Layout,
    profile: Profile,
    group: usize,
    sets: Vec<Placed>,
    /// The first ciphertext of the copies. For each of their slots, the number of the mask of x that meets it, and its
    /// number among the slots that are met.
    copies: usize,
    met: Vec<u32>,
    copy_numbers: Vec<u32>,
    twins: Vec<[u32; 2]>,
    plain: Vec<u32>,
    /// The sources of points and own signs, and then for each attempt the sources of its bits and its square masks.
    free: Vec<u32>,
}

impl Placement {
    /// The block of this profile, with one triple of copies for each group of this many full stacks.
    pub fn new(profile: &Profile, group: usize) -> Self {
        let (attempts, lines) = (profile.attempts, profile.lines());
        let (sets, stacks, full, places) = rows(attempts);
        let (copies, mut slots) = (stacks.ciphertexts(), Taken(Vec::new()));
        for s in 0..sets.len() {
            take_rows(&mut slots, &sets[s]);
        }
        let met = met(&sets, attempts, group, MASKS * full.div_ceil(group));
        let (copy_numbers, first_twin) = (take_copies(&mut slots, &met, copies), copies + met.len() / SLOTS);
        let (twins, twin_ciphertexts) = twin_slots(profile, &stacks, &places, first_twin);
        for v in 0..2 * twins.len() {
            slots.take(twins[v / 2][v % 2] as usize);
        }
        let (fixed, plain) = (first_twin + twin_ciphertexts, slots.first(0, KEY_VECTOR));
        assert!(slots.0.len() <= SLOTS * fixed, "the empty slots hold the plain values");
        let (mut asked, mut open) = (vec![false; fixed], Taken(Vec::new()));
        for v in lines..twins.len() {
            asked[twins[v][0] as usize / SLOTS] = true;
            open.take(twins[v][0] as usize);
        }
        let (signs, each) = (profile.outer(), ATTEMPT_SIGNS + NOISE_MASKS);
        let squared = squared(&slots, &asked, signs + each * attempts);
        let free = free_slots(&slots, &squared, signs + each * attempts);
        for v in 0..free.len() {
            if v < signs || (v - signs) % each < ATTEMPT_SIGNS {
                open.take(free[v] as usize);
            }
        }
        let mut pairs = pairs(&stacks, full, group, first_twin, fixed);
        let opened = opened_squares(&open, &squared, pairs.len());
        for i in 0..squared.len() {
            pairs.push([squared[i], squared[i]]);
        }
        let ciphertexts = fixed.max(squared[squared.len() - 1] + 1);
        let made = signs + 5 * lines + 3 * profile.coordinates() + MADE * attempts;
        let layout = Layout::new(ciphertexts, &pairs, &opened, 3, made / ROOM);
        Self { layout, profile: *profile, group, sets, copies, met, copy_numbers, twins, plain, free }
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn profile(&self) -> &Profile {
        &self.profile
    }

    /// All sets of rows, in the order of their numbers.
    pub fn rows(&self) -> Vec<Placed> {
        self.sets.clone()
    }

    fn slots(program: &mut Program, slots: &[u32]) -> Wires {
        let mut wires = Vec::with_capacity(slots.len());
        for i in 0..slots.len() {
            wires.push(Wire(slots[i]));
        }
        program.list(&wires)
    }

    /// The left and right slots of the twins from first up to end.
    fn twins(&self, program: &mut Program, first: usize, end: usize) -> [Wires; 2] {
        let (mut left, mut right) = (Vec::with_capacity(end - first), Vec::with_capacity(end - first));
        for v in first..end {
            left.push(Wire(self.twins[v][0]));
            right.push(Wire(self.twins[v][1]));
        }
        [program.list(&left), program.list(&right)]
    }

    /// The masks of the key's MACs.
    pub fn mac_masks(&self, program: &mut Program) -> Wires {
        Self::slots(program, &self.plain)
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
        self.copy_numbers[copy_slot(&self.sets[1 + 3 * a], self.group, j)] as usize
    }

    /// The sources of the signs on points, and of the lines' first and second own signs.
    pub fn line_sources(&self, program: &mut Program) -> Wires {
        Self::slots(program, &self.free[..self.profile.outer()])
    }

    /// The two masks of the product in each line's entry.
    pub fn entry_masks(&self, program: &mut Program) -> [Wires; 2] {
        self.twins(program, 0, self.profile.lines())
    }

    /// The sources of the signs of coordinates, with their masks.
    pub fn last_signs(&self, program: &mut Program) -> [Wires; 2] {
        self.twins(program, self.profile.lines(), self.twins.len())
    }

    /// count sources of attempt a's bits from number first on: the numbers, the low bits and the candidates in turn.
    pub fn attempt_bits(&self, program: &mut Program, a: usize, first: usize, count: usize) -> Wires {
        let start = self.profile.outer() + (ATTEMPT_SIGNS + NOISE_MASKS) * a + first;
        Self::slots(program, &self.free[start..start + count])
    }

    /// The masks of attempt a's noise.
    pub fn noise_masks(&self, program: &mut Program, a: usize) -> Wires {
        self.attempt_bits(program, a, ATTEMPT_SIGNS, NOISE_MASKS)
    }

    /// Lets one slot of a triple of copies carry the next entry, for tests that a false entry is found.
    #[cfg(test)]
    pub fn move_entry(&mut self, triple: usize) {
        let at = (SLOTS * MASKS * triple..self.met.len()).find(|&at| self.met[at] != UNMET).unwrap();
        self.met[at] += 1;
    }

    /// Puts free value to in the slot of free value from, for tests that a reused value is found.
    #[cfg(test)]
    pub fn reuse_free(&mut self, from: usize, to: usize) {
        self.free[to] = self.free[from];
    }
}

#[cfg(test)]
mod tests;
