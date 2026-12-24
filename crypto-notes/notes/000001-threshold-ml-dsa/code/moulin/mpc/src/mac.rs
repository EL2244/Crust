//! One-time MACs on opened values, as in SPDZ.
//!
//! A row has a key Delta in the cubic extension of F_P and masks m_k in F_P, all random, and the parties share each
//! product Delta m_k. A mask either carries a value, whose difference from the mask (the tie) was opened before the
//! final check, or is bare. After the final check a row opens one element y = y_0 + sum_k a_k m_k, with public y_0 and
//! a_k. On a returned y', party i's check share is sum_k a_k (Delta m_k)_i - (y' - y_0) Delta_i, and the terms of all
//! parties sum to Delta (y - y'). So a false y' passes a check with chance P^-3.
//!
//! The engine multiplies slots with equal index in two ciphertexts. A stack has three ciphertexts of key coordinates
//! and up to three of masks, with all products between the two groups, and a place is one index in a stack. A row with
//! more masks takes more places. Each later place has a key Delta' of its own, and the opened Delta - Delta' turns
//! Delta' m into Delta m.
use moulin_core::field::{F3, Fp};
use moulin_core::secret::Secret;

use crate::layout::SLOTS;
use crate::program::{Factor, Input, Program, Wire, Wires};

/// The coordinates of a key.
pub const KEYS: usize = 3;
/// The most masks at one place.
pub const MASKS: usize = 3;

/// The mark of a mask that carries nothing, and of a key that is not yet linked.
const NONE: u32 = u32::MAX;

/// The stacks of a session. Place v is slot v mod 16,384 of stack floor(v / 16,384).
#[derive(Clone)]
pub struct Stacks {
    /// The first ciphertext of each stack, and its masks a place.
    first: Vec<usize>,
    masks: Vec<usize>,
}

impl Stacks {
    /// Stacks with these masks a place, one after the other from ciphertext 0.
    pub fn new(masks: &[usize]) -> Self {
        let (mut first, mut at) = (Vec::with_capacity(masks.len()), 0);
        for s in 0..masks.len() {
            first.push(at);
            at += KEYS + masks[s];
        }
        Self { first, masks: masks.to_vec() }
    }

    /// The number of stacks.
    pub fn count(&self) -> usize {
        self.first.len()
    }

    /// The ciphertexts of all stacks.
    pub fn ciphertexts(&self) -> usize {
        let last = self.count() - 1;
        self.first[last] + KEYS + self.masks[last]
    }

    /// The first ciphertext of stack s.
    pub fn first(&self, s: usize) -> usize {
        self.first[s]
    }

    /// The masks a place in the stack of this place.
    pub fn masks_at(&self, place: usize) -> usize {
        self.masks[place / SLOTS]
    }

    /// The slot of key coordinate l at a place.
    pub fn key(&self, place: usize, l: usize) -> usize {
        SLOTS * (self.first[place / SLOTS] + l) + place % SLOTS
    }

    /// The slot of mask g at a place.
    pub fn mask(&self, place: usize, g: usize) -> usize {
        SLOTS * (self.first[place / SLOTS] + KEYS + g) + place % SLOTS
    }

    /// The pairs of ciphertexts that the rows need, by stack, mask and key.
    pub fn pairs(&self) -> Vec<[usize; 2]> {
        let mut pairs = Vec::new();
        for s in 0..self.count() {
            for gl in 0..self.masks[s] * KEYS {
                pairs.push([self.first[s] + gl % KEYS, self.first[s] + KEYS + gl / KEYS]);
            }
        }
        pairs
    }
}

/// A set of rows before the final check, each with the same number of masks. With c masks a place, mask k of a row lies
/// at the row's place floor(k / c).
#[derive(Clone)]
pub struct Placed {
    stacks: Stacks,
    rows: usize,
    masks: usize,
    /// The places of all rows in turn, and where each row's places begin, with one more entry at the end.
    places: Vec<u32>,
    starts: Vec<u32>,
    /// For each place, where Delta - Delta' was opened. First places have no entry that is read.
    links: Vec<u32>,
    /// For mask k of row r, at r masks + k, where the value that it carries was opened under it.
    carried: Vec<u32>,
}

impl Placed {
    /// Rows on these places, each on as many as its masks need.
    pub fn new(stacks: &Stacks, places: Vec<u32>, rows: usize, masks: usize) -> Self {
        let (mut starts, mut at) = (vec![0u32], 0);
        for _ in 0..rows {
            let c = stacks.masks_at(places[at] as usize);
            at += masks.div_ceil(c);
            starts.push(at as u32);
        }
        assert!(at == places.len(), "the places fit the rows");
        let (links, carried) = (vec![NONE; at], vec![NONE; rows * masks]);
        Self { stacks: stacks.clone(), rows, masks, places, starts, links, carried }
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The number of masks in a row.
    pub fn masks(&self) -> usize {
        self.masks
    }

    /// The masks a place of row r.
    fn width(&self, r: usize) -> usize {
        self.stacks.masks_at(self.places[self.starts[r] as usize] as usize)
    }

    /// The number, among the set's places, of the place of mask k of row r.
    fn slot(&self, r: usize, k: usize) -> usize {
        self.starts[r] as usize + k / self.width(r)
    }

    /// The place of mask k of row r.
    pub fn place(&self, r: usize, k: usize) -> usize {
        self.places[self.slot(r, k)] as usize
    }

    /// The slot of mask k of row r.
    pub fn mask(&self, r: usize, k: usize) -> Wire {
        Wire::slot(self.stacks.mask(self.place(r, k), k % self.width(r)))
    }

    /// The slot of coordinate l of row r's key.
    pub fn key(&self, r: usize, l: usize) -> Wire {
        Wire::slot(self.stacks.key(self.place(r, 0), l))
    }

    /// The slot of coordinate l of the key at the place of mask k of row r.
    pub fn key_beside(&self, r: usize, k: usize, l: usize) -> Wire {
        Wire::slot(self.stacks.key(self.place(r, k), l))
    }

    /// The key of row 0.
    pub fn first_key(&self, program: &mut Program) -> Wires {
        program.list(&[self.key(0, 0), self.key(0, 1), self.key(0, 2)])
    }

    /// The engine's product of mask k of row r with coordinate l of the key at its place.
    pub fn held(&self, program: &Program, r: usize, k: usize, l: usize) -> Wire {
        Wire::slot(program.layout.product(self.key_beside(r, k, l).0 as usize, self.mask(r, k).0 as usize))
    }

    /// Coordinate l of the opened Delta - Delta' at the place of mask k of row r, which is 0 at a first place.
    pub fn link(&self, program: &Program, r: usize, k: usize, l: usize) -> Fp {
        if k < self.width(r) { Fp::ZERO } else { program.opened(self.links[self.slot(r, k)] as usize + l) }
    }

    /// Where the value that mask k of row r carries was opened under it.
    pub fn carried_at(&self, r: usize, k: usize) -> usize {
        self.carried[r * self.masks + k] as usize
    }

    /// The tie of mask k of row r, which is 0 for a bare mask.
    pub fn tie(&self, program: &Program, r: usize, k: usize) -> Fp {
        let at = self.carried[r * self.masks + k];
        if at == NONE { Fp::ZERO } else { program.opened(at as usize) }
    }

    /// Delta_l times each value that row 0 carries, as wires. A product row serves this use alone.
    pub fn times_key(&self, program: &mut Program, l: usize) -> Wires {
        let (mut held, mut masks, mut links, mut ties) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for k in 0..self.masks {
            held.push(self.held(program, 0, k, l));
            masks.push(self.mask(0, k));
            links.push(self.link(program, 0, k, l));
            ties.push(self.tie(program, 0, k));
        }
        let (links, ties) = (program.store(&links), program.store(&ties));
        let (held, masks) = (program.list(&held), program.list(&masks));
        program.lanes(&[
            Input { wires: held, factor: Factor::ONE },
            Input { wires: masks, factor: Factor::stored(Fp::ONE, links) },
            Input { wires: Wires::repeat(self.key(0, l), self.masks), factor: Factor::stored(Fp::ONE, ties) },
        ])
    }

    fn note(&mut self, r: usize, k: usize, at: usize) {
        self.carried[r * self.masks + k] = at as u32;
    }

    /// Mask k of each row from row first on.
    fn column(&self, program: &mut Program, first: usize, k: usize) -> Wires {
        let mut slots = Vec::with_capacity(self.rows - first);
        for r in first..self.rows {
            slots.push(self.mask(r, k));
        }
        program.list(&slots)
    }

    /// Lets mask 0 of the rows from row first on carry these values, one a row.
    pub fn carry_from(&mut self, program: &mut Program, first: usize, values: Wires) {
        let masks = self.column(program, first, 0);
        let at = program.open_masked(values, masks);
        for r in first..self.rows {
            self.note(r, 0, at.first + r - first);
        }
    }

    /// Lets the masks of row 0 from mask first on carry these values, one a mask.
    pub fn carry_in_row(&mut self, program: &mut Program, first: usize, values: Wires) {
        let mut slots = Vec::with_capacity(values.len());
        for k in 0..values.len() {
            slots.push(self.mask(0, first + k));
        }
        let masks = program.list(&slots);
        let at = program.open_masked(values, masks);
        for k in 0..values.len() {
            self.note(0, first + k, at.first + k);
        }
    }

    /// Lets mask first + j of each row r carry value r of vector j. The openings go row by row and then by mask.
    pub fn carry_in_rows(&mut self, program: &mut Program, first: usize, values: &[Wires]) {
        let mut masked = Vec::with_capacity(values.len());
        for j in 0..values.len() {
            let masks = self.column(program, 0, first + j);
            masked.push(program.less_masks(values[j], masks));
        }
        let at = program.open_zipped(&masked);
        for r in 0..self.rows {
            for j in 0..values.len() {
                self.note(r, first + j, at.first + at.step * r + j);
            }
        }
    }

    /// This party's share of coordinate l of Delta m, for mask k of row r.
    fn mac(&self, program: &Program, r: usize, k: usize, l: usize) -> Fp {
        program.share(self.held(program, r, k, l))
            + self.link(program, r, k, l) * program.share(self.mask(r, k))
    }

    /// The rows as a party holds them after the final check.
    pub fn keep(&self, program: &Program) -> Rows {
        let count = self.rows * self.masks;
        let mut keys = Secret::new(Vec::with_capacity(self.rows));
        for r in 0..self.rows {
            keys.push(F3([
                program.share(self.key(r, 0)),
                program.share(self.key(r, 1)),
                program.share(self.key(r, 2)),
            ]));
        }
        let (mut masks, mut macs) =
            (Secret::new(Vec::with_capacity(count)), Secret::new(Vec::with_capacity(count)));
        let mut ties = Vec::with_capacity(count);
        for i in 0..count {
            let (r, k) = (i / self.masks, i % self.masks);
            masks.push(program.share(self.mask(r, k)));
            macs.push(F3([
                self.mac(program, r, k, 0),
                self.mac(program, r, k, 1),
                self.mac(program, r, k, 2),
            ]));
            ties.push(self.tie(program, r, k));
        }
        Rows { width: self.masks, one: program.share(program.one()), ties, keys, masks, macs }
    }

    /// Enters each later place of this set, which has number s, in a table of all places: the set, the row, and the
    /// place's number among those of the set.
    fn enter_later(&self, s: usize, table: &mut [[u32; 3]]) {
        for r in 0..self.rows {
            for own in self.starts[r] + 1..self.starts[r + 1] {
                table[self.places[own as usize] as usize] = [s as u32, r as u32, own];
            }
        }
    }

    fn set_link(&mut self, own: usize, at: usize) {
        self.links[own] = at as u32;
    }
}

/// Opens Delta - Delta' at each later place of all rows of a session, by place and coordinate.
pub fn link_keys(program: &mut Program, sets: &mut [Placed]) {
    let mut table = vec![[NONE; 3]; SLOTS * sets[0].stacks.count()];
    for s in 0..sets.len() {
        sets[s].enter_later(s, &mut table);
    }
    let mut later = Vec::new();
    for place in 0..table.len() {
        if table[place][0] != NONE {
            later.push(place);
        }
    }
    let (mut row_keys, mut own_keys) = (Vec::new(), Vec::new());
    for il in 0..KEYS * later.len() {
        let (place, l) = (later[il / KEYS], il % KEYS);
        row_keys.push(sets[table[place][0] as usize].key(table[place][1] as usize, l));
        own_keys.push(Wire::slot(sets[0].stacks.key(place, l)));
    }
    let (row_keys, own_keys) = (program.list(&row_keys), program.list(&own_keys));
    let first = program.open_masked(row_keys, own_keys).first;
    set_links(sets, &table, &later, first);
}

/// Notes for each later place where its Delta - Delta' was opened.
fn set_links(sets: &mut [Placed], table: &[[u32; 3]], later: &[usize], first: usize) {
    for i in 0..later.len() {
        let (s, own) = (table[later[i]][0] as usize, table[later[i]][2] as usize);
        sets[s].set_link(own, first + KEYS * i);
    }
}

/// A set of rows after the final check. It has no copy, and one opening uses it up.
pub struct Rows {
    /// The masks of a row.
    width: usize,
    /// The party's share of the constant 1.
    one: Fp,
    /// For each mask of each row, its tie, and 0 for a bare mask.
    ties: Vec<Fp>,
    /// The shares of each row's key Delta, of each mask m and of each Delta m.
    keys: Secret<Vec<F3>>,
    masks: Secret<Vec<Fp>>,
    macs: Secret<Vec<F3>>,
}

impl Rows {
    /// Rows of given shares, for tests.
    #[cfg(any(test, feature = "testing"))]
    pub fn of(width: usize, one: Fp, ties: Vec<Fp>, keys: Vec<F3>, masks: Vec<Fp>, macs: Vec<F3>) -> Self {
        Self { width, one, ties, keys: Secret::new(keys), masks: Secret::new(masks), macs: Secret::new(macs) }
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.keys.len()
    }

    /// This party's share of mask k of row r.
    pub fn mask(&self, r: usize, k: usize) -> Fp {
        self.masks[r * self.width + k]
    }

    /// The tie of mask k of row r: the value that it carries less the mask.
    pub fn tie(&self, r: usize, k: usize) -> Fp {
        self.ties[r * self.width + k]
    }

    /// This party's share of row r's MAC key.
    pub fn key(&self, r: usize) -> F3 {
        self.keys[r]
    }

    /// This party's share of the value that mask k of row r carries.
    pub fn value(&self, r: usize, k: usize) -> Fp {
        self.mask(r, k) + self.one * self.tie(r, k)
    }

    /// One element for each row: its constant plus the sum of each factor times the value that its mask carries. The
    /// factors come row by row, one for each mask.
    pub fn combine(self, factors: Vec<F3>, constants: &[F3]) -> Opening {
        let rows = self.rows();
        assert!(
            factors.len() == rows * self.width && constants.len() == rows,
            "a factor a mask, a constant a row"
        );
        let mut public = Vec::with_capacity(rows);
        for r in 0..rows {
            let mut y = constants[r];
            for i in r * self.width..(r + 1) * self.width {
                y = y + factors[i].scale(self.ties[i]);
            }
            public.push(y);
        }
        Opening { rows: self, factors, public }
    }

    /// For rows of up to three masks, the element whose coordinates are the carried values, plus a constant.
    pub fn elements(self, constants: &[F3]) -> Opening {
        let mut factors = Vec::with_capacity(self.masks.len());
        for i in 0..self.masks.len() {
            factors.push(power(i % self.width));
        }
        self.combine(factors, constants)
    }
}

/// Y^k in the cubic extension, for k below 3.
pub fn power(k: usize) -> F3 {
    let mut y = F3::ZERO;
    y.0[k] = Fp::ONE;
    y
}

/// Element i of a vector that holds three coordinates an element.
pub fn element(values: &[Fp], i: usize) -> F3 {
    F3([values[KEYS * i], values[KEYS * i + 1], values[KEYS * i + 2]])
}

/// The elements that a set of rows opens: y = y_0 + sum_k a_k m_k for each row.
pub struct Opening {
    rows: Rows,
    /// The a_k, and the y_0, which take in the ties.
    factors: Vec<F3>,
    public: Vec<F3>,
}

impl Opening {
    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.public.len()
    }

    /// This party's share of each y, three values a row.
    pub fn shares(&self) -> Secret<Vec<Fp>> {
        let (width, mut out) = (self.rows.width, Secret::new(Vec::with_capacity(KEYS * self.rows())));
        for r in 0..self.rows() {
            let mut y = self.public[r].scale(self.rows.one);
            for i in r * width..(r + 1) * width {
                y = y + self.factors[i].scale(self.rows.masks[i]);
            }
            out.extend_from_slice(&y.0);
        }
        out
    }

    /// This party's check share on row r for the returned element y.
    fn term(&self, r: usize, y: F3) -> F3 {
        let (width, mut sum) = (self.rows.width, F3::ZERO);
        for i in r * width..(r + 1) * width {
            sum = sum + self.factors[i] * self.rows.macs[i];
        }
        sum - (y - self.public[r]) * self.rows.keys[r]
    }

    /// This party's check share on all rows, for the returned values, three a row.
    pub fn check(self, returned: &[Fp]) -> F3 {
        self.terms(returned)
    }

    /// This party's check share on all rows, for the claim that each element is 0.
    pub fn check_zero(self) -> F3 {
        self.zero_terms()
    }

    fn zero_terms(&self) -> F3 {
        let mut sum = F3::ZERO;
        for r in 0..self.rows() {
            sum = sum + self.term(r, F3::ZERO);
        }
        sum
    }

    fn terms(&self, returned: &[Fp]) -> F3 {
        let mut sum = F3::ZERO;
        for r in 0..self.rows() {
            sum = sum + self.term(r, element(returned, r));
        }
        sum
    }

    /// This party's check share on each row alone, for the claim that its element is 0.
    pub fn check_each(self) -> Secret<Vec<F3>> {
        let mut terms = Secret::new(Vec::with_capacity(self.rows()));
        for r in 0..self.rows() {
            terms.push(self.term(r, F3::ZERO));
        }
        terms
    }
}

/// This party's share of the check value delta on several sets, each with its returned values, or with none for the
/// claim 0. The shares of all parties sum to 0 if all returned values are true.
pub fn check_share(sets: Vec<(Opening, Vec<Fp>)>) -> Secret<[Fp; KEYS]> {
    let mut sum = F3::ZERO;
    for i in 0..sets.len() {
        sum = sum + if sets[i].1.is_empty() { sets[i].0.zero_terms() } else { sets[i].0.terms(&sets[i].1) };
    }
    Secret::new(sum.0)
}
