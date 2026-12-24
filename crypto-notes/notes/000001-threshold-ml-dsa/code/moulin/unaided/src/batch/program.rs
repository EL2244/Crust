//! The program of a batch: the nonces, each attempt's noise and mask, the rows that carry what the online rounds open,
//! and the masks under which the key is loaded.
use moulin_core::dist::{
    ATTEMPTS, CANDIDATE_BITS, CANDIDATES, COORDINATES, NOISE_BITS, NUMBER_BITS, NUMBERS,
};
use moulin_core::field::Fp;
use moulin_core::ntt::N;
use moulin_core::params::{POLYNOMIALS, Params};

use crate::Abort;
use crate::gadgets::{Noise, NonceBlock, formed};
use crate::load::{self, Loading};
use crate::mac::{MASKS, Placed, link_keys};
use crate::maps::Map;
use crate::online::{AttemptRows, extension};
use crate::placement::{BATCH_KEY, BLOCK_RUNS, COVER_ROWS, GRAM, Placement, SLOTS_OF_U, TEST_ROW_MASKS};
use crate::program::{Factor, Input, Opened, Program, Wires};

/// The first masks, in the test row, of x times the key's masks, of the Gram values' masks and of E + r.
const U_AT: usize = COORDINATES;
const GRAM_AT: usize = U_AT + SLOTS_OF_U;
const NOISE_AT: usize = TEST_ROW_MASKS - 1;

fn block(program: &mut Program, placement: &Placement, b: usize, sound: &mut bool) -> NonceBlock {
    let mut runs = Vec::with_capacity(BLOCK_RUNS);
    for j in 0..BLOCK_RUNS {
        runs.push(placement.block_run(program, b, j));
    }
    let (last, products) = (placement.last_signs(program, b), placement.entry_masks(program, b));
    NonceBlock::new(program, &runs, last, products, sound)
}

fn noise(program: &mut Program, placement: &Placement, a: usize, sound: &mut bool) -> Noise {
    let (mut numbers, mut candidates) = (Vec::with_capacity(NUMBERS), Vec::with_capacity(CANDIDATES));
    for u in 0..NUMBERS {
        numbers.push(placement.attempt_bits(program, a, NUMBER_BITS * u, NUMBER_BITS));
    }
    let low = placement.attempt_bits(program, a, NUMBERS * NUMBER_BITS, NOISE_BITS);
    for c in 0..CANDIDATES {
        let first = NUMBERS * NUMBER_BITS + NOISE_BITS + CANDIDATE_BITS * c;
        candidates.push(placement.attempt_bits(program, a, first, CANDIDATE_BITS));
    }
    let masks = placement.noise_masks(program, a);
    Noise::new(program, &numbers, low, &candidates, masks, sound)
}

/// Lets cover row j carry Ext_j(phi) for j from 4 on, where phi is the masks of rows 1 to 3.
fn carry_extension(program: &mut Program, cover: &mut Placed) {
    let phi = [cover.mask(0, 0), cover.mask(1, 0), cover.mask(2, 0)];
    let mut extended = Vec::with_capacity(COVER_ROWS - 3);
    for j in 4..COVER_ROWS + 1 {
        let weights = extension(j);
        extended.push(program.sum(&[
            phi[0].times(weights[0]),
            phi[1].times(weights[1]),
            phi[2].times(weights[2]),
        ]));
    }
    let extended = program.list(&extended);
    cover.carry_from(program, 3, extended);
}

/// A batch's program, in eight rounds.
pub struct BatchProgram {
    params: Params,
    pub round: usize,
    /// The key rows; the test row, the cell row and the digit rows of each attempt; the product row; the cover rows.
    pub sets: Vec<Placed>,
    pub loading: Loading,
    blocks: Vec<NonceBlock>,
    noise: Vec<Noise>,
    /// For each attempt the candidate that serves as r, or the count of candidates if it is void.
    chosen: Vec<usize>,
    /// The copies of the key's masks: their slots, the NTT slot of x that each meets, and where they opened. For each
    /// attempt and each of the three mask ciphertexts, the number of the first copy that it meets.
    copies: Wires,
    met: Vec<usize>,
    copied: Opened,
    first_copies: Vec<usize>,
}

impl BatchProgram {
    /// The program on the engine's values. It reads the opened squares of the signs.
    pub fn new(program: &mut Program, placement: &Placement, params: &Params) -> Result<Self, Abort> {
        let (attempts, mut sound) = (placement.attempts(), true);
        let (mut blocks, mut noises, mut first_copies) = (Vec::new(), Vec::new(), Vec::new());
        for b in 0..attempts / ATTEMPTS {
            blocks.push(block(program, placement, b, &mut sound));
        }
        for a in 0..attempts {
            noises.push(noise(program, placement, a, &mut sound));
        }
        formed(sound)?;
        for aj in 0..attempts * MASKS {
            first_copies.push(placement.first_copy(aj / MASKS, aj % MASKS));
        }
        let (slots, met) = placement.copies();
        Ok(Self {
            params: *params,
            round: 0,
            sets: placement.rows(),
            loading: Loading::new(BATCH_KEY, 1 + 3 * attempts, placement.mac_masks(program)),
            blocks,
            noise: noises,
            chosen: vec![CANDIDATES; attempts],
            copies: program.list(&slots),
            met,
            copied: Opened::NOWHERE,
            first_copies,
        })
    }

    fn attempts(&self) -> usize {
        self.noise.len()
    }

    /// The copy that meets NTT slot k of x_b carries NTT slot 255 - k of the mask of s_b, which is NTT slot k of its
    /// conjugate.
    fn carry_copies(&mut self, program: &mut Program, masks_of_s: Wires) {
        let slots = program.map(masks_of_s, Map::Ntt);
        let mut values = Vec::with_capacity(self.met.len());
        for i in 0..self.met.len() {
            values.push(program.at(slots, N * (self.met[i] / N) + N - 1 - self.met[i] % N));
        }
        let values = program.list(&values);
        self.copied = program.open_masked(values, self.copies);
    }

    /// The products of NTT slots j, j + 3 and so on of x with their copies. These masks lie in one ciphertext at places
    /// in a row, so their copies lie in a row too.
    fn products(&self, program: &mut Program, a: usize, j: usize) -> Wires {
        let (row, count, first) =
            (1 + 3 * a, (COORDINATES - j + 2) / MASKS, self.first_copies[MASKS * a + j]);
        let mut masks = Vec::with_capacity(count);
        for p in 0..count {
            masks.push(self.sets[row].mask(0, j + MASKS * p));
        }
        let masks = program.list(&masks);
        let x = Opened { first: self.sets[row].carried_at(0, j), step: MASKS };
        let copied = Opened { first: self.copied.first + first, step: 1 };
        program.carried_product(masks, self.copies.slice(first, first + count), x, copied)
    }

    /// The NTT slots of the sum over b of g_b x_b m_b*, for the masks m of s. It is the part of u that is no public
    /// multiple of x once the key is loaded.
    fn masked_u(&self, program: &mut Program, a: usize) -> Wires {
        let products =
            [self.products(program, a, 0), self.products(program, a, 1), self.products(program, a, 2)];
        let mut ordered = Vec::with_capacity(COORDINATES);
        for n in 0..COORDINATES {
            ordered.push(program.at(products[n % MASKS], n / MASKS));
        }
        let (ordered, mut inputs) = (program.list(&ordered), Vec::with_capacity(POLYNOMIALS));
        for b in 0..POLYNOMIALS {
            inputs.push(Input {
                wires: ordered.slice(N * b, N * (b + 1)),
                factor: Factor::number(Fp::from_i64(self.params.scale(b))),
            });
        }
        program.lanes(&inputs)
    }

    fn round_1(&mut self, program: &mut Program) {
        let attempts = self.attempts();
        link_keys(program, &mut self.sets);
        self.loading.first(program, &mut self.sets);
        let m = self.loading.m(program, &self.sets);
        self.carry_copies(program, m.slice(0, COORDINATES));
        for b in 0..self.blocks.len() {
            self.blocks[b].multiply(program);
        }
        for a in 0..attempts {
            self.sets[1 + 3 * a].carry_in_row(program, GRAM_AT, m.slice(COORDINATES, COORDINATES + GRAM));
        }
        for a in 0..attempts {
            carry_extension(program, &mut self.sets[2 + 3 * attempts + a]);
        }
        for a in 0..attempts {
            self.noise[a].pairs(program);
        }
    }

    fn round_2(&mut self, program: &mut Program) {
        self.loading.second(program, &mut self.sets);
        for b in 0..self.blocks.len() {
            self.blocks[b].mix(program);
        }
        for a in 0..self.attempts() {
            self.noise[a].compare(program);
        }
        self.compare(program);
        for a in 0..self.attempts() {
            self.noise[a].first_joins(program);
        }
    }

    fn round_3(&mut self, program: &mut Program) {
        for a in 0..self.attempts() {
            let at = COORDINATES * (a % ATTEMPTS);
            let slots = program.map(self.blocks[a / ATTEMPTS].nonces().slice(at, at + COORDINATES), Map::Ntt);
            self.sets[1 + 3 * a].carry_in_row(program, 0, slots);
        }
        self.compare(program);
        for a in 0..self.attempts() {
            self.noise[a].second_joins(program);
        }
    }

    fn round_4(&mut self, program: &mut Program) {
        for a in 0..self.attempts() {
            let u = self.masked_u(program, a);
            self.sets[1 + 3 * a].carry_in_row(program, U_AT, u);
        }
        self.compare(program);
    }

    /// One round of each attempt's comparisons.
    fn compare(&mut self, program: &mut Program) {
        for a in 0..self.attempts() {
            self.noise[a].round(program);
        }
    }

    fn round_7(&mut self, program: &mut Program) {
        for a in 0..self.attempts() {
            self.noise[a].open_ranges(program);
        }
    }

    /// Each attempt that has a candidate below P lets its rows carry E + r and the indicators of r's cell.
    fn round_8(&mut self, program: &mut Program) -> Result<(), Abort> {
        let mut sound = true;
        for a in 0..self.attempts() {
            self.chosen[a] = self.noise[a].candidate(program, &mut sound);
        }
        formed(sound)?;
        for a in 0..self.attempts() {
            if self.chosen[a] < CANDIDATES {
                let masked = self.noise[a].masked_noise(program, self.chosen[a]);
                self.sets[1 + 3 * a].carry_in_row(program, NOISE_AT, Wires::run(masked, 1));
            }
        }
        for a in 0..self.attempts() {
            if self.chosen[a] < CANDIDATES {
                let bits = self.noise[a].cell_bits(program, self.chosen[a]);
                self.sets[2 + 3 * a].carry_in_row(program, 0, bits);
            }
        }
        Ok(())
    }

    /// Puts the next round of openings into the program, and says whether there was one.
    pub fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        self.round += 1;
        match self.round {
            1 => self.round_1(program),
            2 => self.round_2(program),
            3 => self.round_3(program),
            4 => self.round_4(program),
            5 | 6 => self.compare(program),
            7 => self.round_7(program),
            8 => self.round_8(program)?,
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn rows(&self, program: &Program, a: usize) -> AttemptRows {
        AttemptRows {
            digits: self.sets[3 + 3 * a].keep(program),
            test: self.sets[1 + 3 * a].keep(program),
            cells: self.sets[2 + 3 * a].keep(program),
            cover: self.sets[2 + 3 * self.attempts() + a].keep(program),
        }
    }

    /// What a party keeps after the final check.
    pub fn keep(self, program: &Program) -> Kept {
        let mut attempts = Vec::with_capacity(self.attempts());
        for a in 0..self.attempts() {
            if self.chosen[a] < CANDIDATES {
                attempts.push((a, self.rows(program, a)));
            }
        }
        Kept { loaded: self.loading.keep(program, &self.sets), attempts }
    }
}

/// A batch after the final check.
pub struct Kept {
    pub loaded: load::Kept,
    /// Each attempt that is not void, with its number and rows.
    pub attempts: Vec<(usize, AttemptRows)>,
}
