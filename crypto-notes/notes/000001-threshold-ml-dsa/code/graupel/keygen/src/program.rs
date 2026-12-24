//! The program of key generation (rounds 4 to 17): it draws the secrets Xi from the engine's random values, forms
//! their products, tests the key, and ties each value to a mask of the long row. It has no private output.
use moulin_core::field::{Fp, P};
use moulin_mpc::error::Abort;
use moulin_mpc::gadgets::{Comparisons, Masks, Trits, bit_pairs, bits, fips_key, first_one, formed, numbers};
use moulin_mpc::mac::{Placed, Rows, link_keys};
use moulin_mpc::maps::Map;
use moulin_mpc::program::{Factor, HALF, Input, Opened, Program, Stored, Wires};

use crate::draws::places::{A, G, G_OK, GAMMA, LOCK_KEY, LOCK_KEYS, MAIN, OK, OPENING, S, SECRETS, SK, SK2};
use crate::layout::{BY_SIGNS, LONG, PRODUCTS, SMALL, SOURCES, SQUARE_MASKS, SQUARES, TRIT_TWINS, TRITS};
use crate::placement::Placement;
use crate::slots::{
    Maps, POINTS, ROW, from_points_main, from_points_small, maps, points_main, points_small, runs,
};

/// The candidates of the two tests, and the bits of each.
const CANDIDATES: usize = 6;
const CANDIDATE_BITS: usize = 44;
/// The caps of the norm bit and of the key bit, and the weight of a_0 in the key bit.
const CAPS: [u64; 2] = [15_000 * 15_000, 82_261_899_999];
const FIRST_WEIGHT: i64 = 171_500;
/// The polynomials of s, those of s1, and the weight of those of s2 in a.
const POLYNOMIALS: usize = 11;
const FIRST_PART: usize = 5;
const SECOND_WEIGHT: i64 = 36;
/// The products of one g_j ok: one at each point of each slot.
const LOCK_PRODUCTS: usize = POINTS * ROW;
/// The values of a lock key in one component.
const STRIDE: usize = 16;

/// (e_0 + e_1)/2 for two runs of signs, from their sources in a row: the sum of the two bits less 1.
fn half_sums(program: &mut Program, sources: Wires, sound: &mut bool) -> Wires {
    let (both, count) = (bits(program, sources, sound), sources.len() / 2);
    let ones = program.ones(count);
    program.lanes(&[
        Input { wires: both.slice(0, count), factor: Factor::ONE },
        Input { wires: both.slice(count, 2 * count), factor: Factor::ONE },
        Input { wires: ones, factor: Factor::number(-Fp::ONE) },
    ])
}

/// The inverse roots of the opened squares of these sources, which turn each source into its sign.
fn inverse_roots(program: &mut Program, sources: Wires, sound: &mut bool) -> Stored {
    let mut squares = Vec::with_capacity(sources.len());
    for i in 0..sources.len() {
        let square = program.layout.square(program.at(sources, i).0 as usize);
        squares.push(program.opened_product(square));
    }
    let inverses = Fp::inverse_roots(&squares);
    for i in 0..inverses.len() {
        *sound = *sound && inverses[i] != Fp::ZERO;
    }
    program.store(&inverses)
}

/// One step that keeps each value with chance 1/2: x to (x + x e)/2 for a fresh sign e.
#[derive(Clone, Copy)]
struct Thinning {
    sources: Wires,
    masks: Wires,
    inverses: Stored,
}

impl Thinning {
    /// Step number step, on its twins.
    fn new(program: &mut Program, placement: &Placement, step: usize, sound: &mut bool) -> Self {
        let twins = placement.twins(program, BY_SIGNS, MAIN * step, MAIN);
        Self { sources: twins[0], masks: twins[1], inverses: inverse_roots(program, twins[0], sound) }
    }

    fn apply(&self, program: &mut Program, x: Wires) -> Wires {
        let signed = program.times_sign(self.sources, self.inverses, x, self.masks);
        program.combine(x, HALF, signed, HALF)
    }
}

/// A lock key as an element of the small ring: value 16 r + i is the coefficient of X^i in component r.
fn spread(program: &mut Program, key: Wires) -> Wires {
    let (zero, mut wires) = (program.sum(&[]), Vec::with_capacity(OPENING));
    for at in 0..OPENING {
        let (component, i) = (at / ROW, at % ROW);
        wires.push(if i < STRIDE { program.at(key, STRIDE * component + i) } else { zero });
    }
    program.list(&wires)
}

/// The products of slots k and 255 - k of each polynomial s_b, for k below 128. Each is slot k and slot 255 - k of
/// s_b(X) s_b(1/X).
fn correlation_products(program: &mut Program, s: Wires, masks: [Wires; 2]) -> Wires {
    let (slots, mut left, mut right) = (program.map(s, Map::Ntt), Vec::new(), Vec::new());
    for i in 0..POLYNOMIALS * GAMMA {
        left.push(program.at(slots, ROW * (i / GAMMA) + i % GAMMA));
        right.push(program.at(slots, ROW * (i / GAMMA) + ROW - 1 - i % GAMMA));
    }
    let (left, right) = (program.list(&left), program.list(&right));
    program.product(left, right, masks[0], masks[1])
}

/// a_0 to a_127: the first coefficients of the weighted sum of the s_b(X) s_b(1/X).
fn correlation(program: &mut Program, products: Wires) -> Wires {
    let mut inputs = Vec::with_capacity(POLYNOMIALS);
    for b in 0..POLYNOMIALS {
        let weight = Fp::from_i64(if b < FIRST_PART { 1 } else { SECOND_WEIGHT });
        let wires = products.slice(GAMMA * b, GAMMA * (b + 1));
        inputs.push(Input { wires, factor: Factor::number(weight) });
    }
    let (half, mut slots) = (program.lanes(&inputs), Vec::with_capacity(ROW));
    for k in 0..ROW {
        slots.push(program.at(half, if k < GAMMA { k } else { ROW - 1 - k }));
    }
    let slots = program.list(&slots);
    program.map(slots, Map::InverseNtt).slice(0, GAMMA)
}

/// Two hidden bits [x <= cap]. Each opens o = x + r under a candidate r below P, and x <= cap just if r lies in the
/// cyclic interval [o - cap, o].
struct Tests {
    candidates: Vec<Wires>,
    pairs: Vec<Wires>,
    ranges: Comparisons,
    in_range: Opened,
    chosen: [usize; 2],
    masked: Opened,
    ends: Comparisons,
}

impl Tests {
    fn new(program: &mut Program, sources: Wires, sound: &mut bool) -> Self {
        let candidates = runs(bits(program, sources, sound), CANDIDATE_BITS);
        let (ranges, ends) = (Comparisons::new(), Comparisons::new());
        let (in_range, masked) = (Opened::NOWHERE, Opened::NOWHERE);
        Self { candidates, pairs: Vec::new(), ranges, in_range, chosen: [0; 2], masked, ends }
    }

    fn pairs(&mut self, program: &mut Program, masks: &mut Masks) {
        for c in 0..CANDIDATES {
            let taken = masks.take(CANDIDATE_BITS / 2);
            self.pairs.push(bit_pairs(program, self.candidates[c], taken));
        }
    }

    fn compare_with_p(&mut self, program: &mut Program) {
        for c in 0..CANDIDATES {
            self.ranges.push(program, self.candidates[c], self.pairs[c], P);
        }
    }

    fn open_ranges(&mut self, program: &mut Program) {
        let mut results = Vec::with_capacity(CANDIDATES);
        for c in 0..CANDIDATES {
            results.push(self.ranges.result(c));
        }
        let results = program.list(&results);
        self.in_range = program.open(results);
    }

    /// Opens o = x + r on the first two candidates below P.
    fn open_masked(&mut self, program: &mut Program, x: Wires) -> Result<(), Abort> {
        let (mut sound, opened) = (true, program.opened_run(self.in_range.first, CANDIDATES).to_vec());
        let first = first_one(&opened, 0, &mut sound);
        let second = first_one(&opened, first + 1, &mut sound);
        formed(sound)?;
        if second >= CANDIDATES {
            return Err(Abort::FewCandidates);
        }
        self.chosen = [first, second];
        let r0 = numbers(program, self.candidates[first], CANDIDATE_BITS);
        let r1 = numbers(program, self.candidates[second], CANDIDATE_BITS);
        let r = program.concat(&[r0, r1]);
        let masked = program.combine(x, Fp::ONE, r, Fp::ONE);
        self.masked = program.open(masked);
        Ok(())
    }

    fn compare_with_ends(&mut self, program: &mut Program) {
        for i in 0..2 {
            let (c, o) = (self.chosen[i], program.opened(self.masked.first + i));
            self.ends.push(program, self.candidates[c], self.pairs[c], o.value() + 1);
            self.ends.push(program, self.candidates[c], self.pairs[c], (o - Fp::reduce(CAPS[i])).value());
        }
    }

    /// The bits [r < o + 1] - [r < (o - cap) mod P] + [o < cap].
    fn bits(&self, program: &mut Program) -> Wires {
        let mut passed = Vec::with_capacity(2);
        for i in 0..2 {
            let wraps = program.opened(self.masked.first + i).value() < CAPS[i];
            let (up, down) = (self.ends.result(2 * i), self.ends.result(2 * i + 1));
            let last = program.one().times(if wraps { Fp::ONE } else { Fp::ZERO });
            passed.push(program.sum(&[up.times(Fp::ONE), down.times(-Fp::ONE), last]));
        }
        program.list(&passed)
    }
}

/// The program between its rounds.
pub struct Secrets {
    /// The rounds that have left, from 1 for round 4 of the session.
    round: usize,
    sets: Vec<Placed>,
    maps: Maps,
    /// The masks of squares in the order of their use, and the masks of products.
    squares: Masks,
    products: [Wires; 2],
    thinning: [Thinning; 3],
    trit_twins: [Wires; 2],
    trits: Trits,
    /// The main key as far as it is thinned, the opening key and the lock keys.
    sk: Wires,
    ok: Wires,
    g: Wires,
    /// Products that wait for their round: g_j ok and sk^2 at the points, and those of a.
    lock_products: Vec<Wires>,
    square_points: Wires,
    correlation: Wires,
    /// a, the squares of a_1 to a_127, and the squares of the coefficients of sk^2.
    a: Wires,
    a_squares: Wires,
    norm_squares: Wires,
    tests: Tests,
}

impl Secrets {
    /// The program on the engine's values. It reads the opened squares of the signs' sources, which lie in this
    /// order: both signs of sk, of ok and of the lock keys, and the candidates' bits.
    pub fn new(program: &mut Program, placement: &Placement) -> Result<Self, Abort> {
        let (mut sound, locks) = (true, LOCK_KEYS * LOCK_KEY);
        let sources = placement.free(program, SOURCES, 0, 2 * MAIN);
        let sk = half_sums(program, sources, &mut sound);
        let sources = placement.free(program, SOURCES, 2 * MAIN, 2 * OPENING);
        let ok = half_sums(program, sources, &mut sound);
        let sources = placement.free(program, SOURCES, 2 * (MAIN + OPENING), 2 * locks);
        let g = half_sums(program, sources, &mut sound);
        let sources =
            placement.free(program, SOURCES, 2 * (MAIN + OPENING + locks), CANDIDATES * CANDIDATE_BITS);
        let tests = Tests::new(program, sources, &mut sound);
        let first = Thinning::new(program, placement, 0, &mut sound);
        let second = Thinning::new(program, placement, 1, &mut sound);
        let third = Thinning::new(program, placement, 2, &mut sound);
        formed(sound)?;
        let count = LOCK_KEYS * LOCK_PRODUCTS + POLYNOMIALS * GAMMA;
        Ok(Self {
            round: 0,
            sets: placement.rows(),
            maps: maps(),
            squares: Masks::new(placement.free(program, SQUARES, 0, SQUARE_MASKS)),
            products: placement.twins(program, PRODUCTS, 0, count),
            thinning: [first, second, third],
            trit_twins: placement.twins(program, TRITS, 0, TRIT_TWINS),
            trits: Trits::NONE,
            sk,
            ok,
            g,
            lock_products: Vec::new(),
            square_points: Wires::NONE,
            correlation: Wires::NONE,
            a: Wires::NONE,
            a_squares: Wires::NONE,
            norm_squares: Wires::NONE,
            tests,
        })
    }

    /// Lets the masks of the long row from number first on carry these values.
    fn tie(&mut self, program: &mut Program, first: usize, values: Wires) {
        self.sets[LONG].carry_in_row(program, first, values);
    }

    /// count masks of products, from twin first on.
    fn product_masks(&self, first: usize, count: usize) -> [Wires; 2] {
        [self.products[0].slice(first, first + count), self.products[1].slice(first, first + count)]
    }

    /// Round 4: ok and the lock keys are tied, and each g_j meets ok at the points.
    fn multiply_locks(&mut self, program: &mut Program) {
        let (ok, g) = (self.ok, self.g);
        self.tie(program, OK.start, ok);
        self.tie(program, G.start, g);
        let points = points_small(program, &self.maps, ok);
        let ok_points = program.concat(&points);
        for j in 0..LOCK_KEYS {
            let key = spread(program, g.slice(LOCK_KEY * j, LOCK_KEY * (j + 1)));
            let points = points_small(program, &self.maps, key);
            let (points, masks) =
                (program.concat(&points), self.product_masks(LOCK_PRODUCTS * j, LOCK_PRODUCTS));
            self.lock_products.push(program.product(points, ok_points, masks[0], masks[1]));
        }
    }

    /// Round 5: each g_j ok comes back from the points and is tied.
    fn tie_locks(&mut self, program: &mut Program) {
        for j in 0..LOCK_KEYS {
            let product = from_points_small(program, &self.maps, &runs(self.lock_products[j], ROW));
            self.tie(program, G_OK.start + OPENING * j, product);
        }
    }

    /// Round 6: s is tied, and the products of a start.
    fn tie_signing_key(&mut self, program: &mut Program) -> Result<(), Abort> {
        let trits = self.trits.trits(program)?;
        let s = fips_key(program, trits);
        self.tie(program, S.start, s);
        let masks = self.product_masks(LOCK_KEYS * LOCK_PRODUCTS, POLYNOMIALS * GAMMA);
        self.correlation = correlation_products(program, s, masks);
        Ok(())
    }

    /// Round 7: sk is tied and squared at the points, and a is tied, with squares of a_1 to a_127.
    fn square_keys(&mut self, program: &mut Program) {
        let sk = self.sk;
        self.tie(program, SK.start, sk);
        let points = points_main(program, &self.maps, sk);
        let points = program.concat(&points);
        let masks = self.squares.take(points.len());
        self.square_points = program.square(points, masks);
        let a = correlation(program, self.correlation);
        self.tie(program, A.start, a);
        let masks = self.squares.take(GAMMA - 1);
        (self.a, self.a_squares) = (a, program.square(a.slice(1, GAMMA), masks));
    }

    /// Round 8: sk^2 comes back from the points, is tied, and its coefficients are squared for its norm.
    fn tie_square(&mut self, program: &mut Program) {
        let points = runs(self.square_points, self.square_points.len() / POINTS);
        let square = from_points_main(program, &self.maps, &points);
        self.tie(program, SK2.start, square);
        let masks = self.squares.take(MAIN);
        self.norm_squares = program.square(square, masks);
    }

    /// The squared norm of sk^2, and 171,500 a_0 plus the squares of a_1 to a_127.
    fn tested(&self, program: &mut Program) -> Wires {
        let mut terms = Vec::with_capacity(MAIN);
        for i in 0..MAIN {
            terms.push(program.at(self.norm_squares, i).times(Fp::ONE));
        }
        let norm = program.sum(&terms);
        let mut terms = vec![program.at(self.a, 0).times(Fp::from_i64(FIRST_WEIGHT))];
        for i in 0..GAMMA - 1 {
            terms.push(program.at(self.a_squares, i).times(Fp::ONE));
        }
        let key = program.sum(&terms);
        program.list(&[norm, key])
    }

    /// The steps on the keys in this round.
    fn key_steps(&mut self, program: &mut Program) -> Result<(), Abort> {
        match self.round {
            1 => {
                link_keys(program, &mut self.sets);
                self.trits = Trits::new(program, self.trit_twins[1], self.trit_twins[0]);
            }
            2 => self.trits.open(program),
            _ => {}
        }
        if self.round <= 3 {
            self.sk = self.thinning[self.round - 1].apply(program, self.sk);
        }
        match self.round {
            1 => self.multiply_locks(program),
            2 => self.tie_locks(program),
            3 => self.tie_signing_key(program)?,
            4 => self.square_keys(program),
            5 => self.tie_square(program),
            _ => {}
        }
        Ok(())
    }

    /// Puts the next round of openings into the program, and says whether there was one.
    pub fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        self.round += 1;
        self.key_steps(program)?;
        match self.round {
            1 => self.tests.pairs(program, &mut self.squares),
            2..=6 => {
                if self.round == 2 {
                    self.tests.compare_with_p(program);
                }
                self.tests.ranges.round(program, &mut self.squares);
            }
            7 => self.tests.open_ranges(program),
            8 => {
                let tested = self.tested(program);
                self.tests.open_masked(program, tested)?;
            }
            9..=13 => {
                if self.round == 9 {
                    self.tests.compare_with_ends(program);
                }
                self.tests.ends.round(program, &mut self.squares);
            }
            14 => {
                assert!(self.squares.spent(), "the program takes each of its masks");
                let bits = self.tests.bits(program);
                self.tie(program, SECRETS, bits);
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// What a party keeps after the final check: the long row and the small rows.
    pub fn keep(self, program: &Program) -> (Rows, Rows) {
        (self.sets[LONG].keep(program), self.sets[SMALL].keep(program))
    }
}

#[cfg(test)]
mod tests;
