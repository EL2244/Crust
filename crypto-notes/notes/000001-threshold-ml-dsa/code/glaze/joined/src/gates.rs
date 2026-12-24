//! The pool's program on the engine: for each attempt k the exponential E_k = K_k ln 2 + e_(J_k) in score units, and
//! for each quartet g the link mu_g + sum_p lambda'_p E_(4g + p). Each call of [Gates::stage] adds one round of
//! openings, and [Gates::links] adds the last.
//!
//! K counts the leading ones of n fair bits b_i = (1 + s_i)/2 of secret signs s_i: K = b_0 (1 + b_1 (1 + ...
//! b_(n-1) (1 + top))). The last two bits meet through the engine's product of their sources, and each other bit
//! multiplies by its sign once, one round after another. The constant top sends the case of n ones to far + e_J.
//!
//! e_J is a polynomial in the signs of the bits of J. The first three signs give their eight monomials by three
//! products of sources and one product by a sign. Forms in these monomials merge by the other signs in a tree. Sign 3
//! stands at the root. Where it is out, the leaves split by sign 5 and the level under the root by sign 4, and where it
//! is in these two change places. With 128 points sign 6 has the level between them.
use crate::listing::Shares;
use crate::place::{Placement, Sign};
use glaze::params::UNITS_PER_LN2;
use glaze::tables::COMB;
use moulin_core::field::Fp;
use moulin_mpc::error::{Abort, check};
use moulin_mpc::program::{Factor, HALF, Input, Program, Stored, Wire, Wires};

/// The comb of 64 points, in score units.
#[rustfmt::skip]
pub const COMB_64: [u64; 64] = [
    3927599708, 5595215979, 12514039749, 16092576927, 21287963256, 26442310687,
    30651793590, 36192126143, 40822341555, 45770255273, 51165414621, 55795028112,
    61254744501, 66345627256, 71396116803, 76988152972, 81948559695, 87545822628,
    92902238229, 98225135647, 104002659922, 109240124282, 115135851100, 120618759588,
    126386346587, 132254029521, 137876483739, 144058564421, 149668864465, 156025111199,
    161763337717, 168193232056, 174135333480, 180606126440, 186768261392, 193293010640,
    199662070964, 206270417459, 212828097776, 219548891480, 226282457750, 233138147200,
    240042357285, 247049431230, 254124962263, 261296086854, 268547495021, 275893429296,
    283327671593, 290858528207, 298484119827, 306210092729, 314036704317, 321968475312,
    330006782045, 338155764558, 346417425720, 354795942030, 363293637968, 371915102266,
    380662532120, 389541882352, 398552782642, 407713757321,
];

/// The comb whose index has this many bits. of_index keeps the same rule.
pub fn comb(index: usize) -> &'static [u64] {
    if index == 6 { &COMB_64 } else { &COMB }
}

/// The coefficients of a comb as a polynomial in the signs of J's bits: entry S is the coefficient of the product of
/// the signs of the bits in S.
pub fn coefficients(table: &[u64]) -> Vec<Fp> {
    let inverse = Fp::from_i64(table.len() as i64).inv();
    let mut out = Vec::with_capacity(table.len());
    for s in 0..table.len() {
        let mut sum = Fp::ZERO;
        for j in 0..table.len() {
            let odd = ((!j & s) as u64).count_ones() % 2 == 1;
            let x = Fp::from_i64(table[j] as i64);
            sum = if odd { sum - x } else { sum + x };
        }
        out.push(sum * inverse);
    }
    out
}

/// The coefficients of the comb whose index has this many bits, by the rule of comb.
fn of_index(index: usize) -> Vec<Fp> {
    if index == 6 { coefficients(&COMB_64) } else { coefficients(&COMB) }
}

/// The constant top, such that the case of n ones gives E = far + e_J.
pub fn top(chain: usize, far: u64) -> Fp {
    let unit = Fp::from_i64(UNITS_PER_LN2 as i64);
    Fp::from_i64(far as i64) * unit.inv() - Fp::from_i64(chain as i64)
}

/// The program's state between rounds, alike at each party and at the coordinator.
pub struct Gates {
    place: Placement,
    far: u64,
    stage: usize,
    coefficients: Vec<Fp>,
    /// The inverse roots of the opened squares, by sign and then attempt, and where the program stores them.
    inverses: Vec<Vec<Fp>>,
    stored: Vec<Stored>,
    /// The chain's next bit to multiply by its sign, counting down, and its value so far.
    next_bit: Option<usize>,
    chain: Wires,
    /// The products of the first three signs, and the product of all three.
    pairs: Vec<(Wires, Stored)>,
    triple: Wires,
    /// The values of the tree's current level.
    level: Vec<Wires>,
    e: Wires,
}

impl Gates {
    /// The program of a placement, with far the value of a chain of ones, before the engine's products.
    pub fn new(place: &Placement, far: u64) -> Self {
        Self {
            place: place.clone(),
            far,
            stage: 0,
            coefficients: of_index(place.index),
            inverses: Vec::new(),
            stored: Vec::new(),
            next_bit: None,
            chain: Wires::NONE,
            pairs: Vec::new(),
            triple: Wires::NONE,
            level: Vec::new(),
            e: Wires::NONE,
        }
    }

    /// The rounds of openings under twins.
    pub fn rounds(&self) -> usize {
        (self.place.chain - 2).max(self.place.index - 2)
    }

    /// E, once the last stage has run.
    #[cfg(feature = "lab")]
    pub fn e(&self) -> Wires {
        self.e
    }

    /// The number of a sign among all signs of an attempt.
    fn number(&self, s: Sign) -> usize {
        match s {
            Sign::Chain(i) => i,
            Sign::Index(i) => self.place.chain + i,
        }
    }

    fn sources(&self, program: &mut Program, s: Sign) -> Wires {
        let mut w = Vec::with_capacity(self.place.coins);
        for k in 0..self.place.coins {
            w.push(Wire::slot(self.place.sign(s, k)));
        }
        program.list(&w)
    }

    fn twin(&self, program: &mut Program, s: Sign, j: usize) -> Wires {
        let mut w = Vec::with_capacity(self.place.coins);
        for k in 0..self.place.coins {
            w.push(Wire::slot(self.place.twin(s, j, k)));
        }
        program.list(&w)
    }

    /// The sign s times y, lane by lane, under twin j: it opens y less the twin in this stage's round.
    fn by_sign(&self, program: &mut Program, s: Sign, j: usize, y: Wires) -> Wires {
        let (a, r) = (self.sources(program, s), self.twin(program, s, j));
        program.times_sign(a, self.stored[self.number(s)], y, r)
    }

    /// The sign s times a number, as an input of a sum.
    fn signed(&self, program: &mut Program, s: Sign, scale: Fp) -> Input {
        let a = self.sources(program, s);
        Input { wires: a, factor: Factor::stored(scale, self.stored[self.number(s)]) }
    }

    /// The engine's products of the sources of two signs, and the products of their inverse roots.
    fn product(&self, program: &mut Program, s: Sign, t: Sign) -> (Wires, Stored) {
        let (a, b) = (self.sources(program, s), self.sources(program, t));
        let wires = program.products_of(a, b);
        let (x, y) = (&self.inverses[self.number(s)], &self.inverses[self.number(t)]);
        let mut both = Vec::with_capacity(x.len());
        for k in 0..x.len() {
            both.push(x[k] * y[k]);
        }
        (wires, program.store(&both))
    }

    /// Adds the next round of openings under twins and says whether there is one. The round's sums come back to
    /// [Program::receive] before the next call. The call after the last round forms E.
    pub fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        let (s, wide) = (self.stage, self.place.index - 6);
        check(Abort::OutOfTurn, s <= self.rounds())?;
        self.stage += 1;
        if s == 0 {
            self.start(program)?;
        } else if s == self.rounds() {
            let unit = Fp::from_i64(UNITS_PER_LN2 as i64);
            self.e = program.combine(self.chain, unit, self.level[0], Fp::ONE);
        } else {
            self.chain_step(program);
            if s == 1 {
                self.leaves(program);
            } else if s == 2 + wide {
                self.second(program);
            } else if s == 3 + wide {
                self.level = vec![self.merge(program, 0, Sign::Index(3), 0)];
            } else if s == 2 {
                self.third(program);
            }
        }
        Ok(s < self.rounds())
    }

    /// The inverse roots of the opened squares of one sign, and whether each square has a root other than zero.
    fn roots(&mut self, program: &mut Program, s: Sign) -> bool {
        let mut squares = Vec::with_capacity(self.place.coins);
        for k in 0..self.place.coins {
            squares.push(program.opened_product(program.layout.square(self.place.sign(s, k))));
        }
        let (inverses, mut sound) = (Fp::inverse_roots(&squares), true);
        for k in 0..inverses.len() {
            sound = sound && inverses[k] != Fp::ZERO;
        }
        self.stored.push(program.store(&inverses));
        self.inverses.push(inverses);
        sound
    }

    /// Stage 0: the signs from their opened squares, the chain's last two bits and its first product by a sign, and the
    /// products of the comb's first three signs.
    fn start(&mut self, program: &mut Program) -> Result<(), Abort> {
        let (n, mut sound) = (self.place.chain, true);
        for i in 0..n {
            sound &= self.roots(program, Sign::Chain(i));
        }
        for i in 0..self.place.index {
            sound &= self.roots(program, Sign::Index(i));
        }
        check(Abort::OpenedValue, sound)?;
        // v = b_(n-2) (1 + b_(n-1) (1 + top)), with q = (1 + top)/4 and b_(n-2) b_(n-1) = (1 + s + s' + s s')/4.
        let q = (Fp::ONE + top(n, self.far)) * HALF * HALF;
        let (a, b) = (Sign::Chain(n - 2), Sign::Chain(n - 1));
        let (both, inverses) = self.product(program, a, b);
        let ones = program.ones(self.place.coins);
        let inputs = [
            Input { wires: ones, factor: Factor::number(HALF + q) },
            self.signed(program, a, HALF + q),
            self.signed(program, b, q),
            Input { wires: both, factor: Factor::stored(q, inverses) },
        ];
        self.chain = program.lanes(&inputs);
        self.next_bit = Some(n - 3);
        self.chain_step(program);
        let t = [Sign::Index(0), Sign::Index(1), Sign::Index(2)];
        self.pairs = vec![
            self.product(program, t[0], t[1]),
            self.product(program, t[0], t[2]),
            self.product(program, t[1], t[2]),
        ];
        let (w01, i01) = self.pairs[0];
        let s01 = program.lanes(&[Input { wires: w01, factor: Factor::stored(Fp::ONE, i01) }]);
        self.triple = self.by_sign(program, t[2], 0, s01);
        self.inverses = Vec::new();
        Ok(())
    }

    /// One bit of the chain: v becomes b_i (1 + v) = (y + s_i y)/2 with y = 1 + v.
    fn chain_step(&mut self, program: &mut Program) {
        if let Some(i) = self.next_bit {
            let ones = program.ones(self.place.coins);
            let y = program.combine(self.chain, Fp::ONE, ones, Fp::ONE);
            let w = self.by_sign(program, Sign::Chain(i), 0, y);
            self.chain = program.combine(y, HALF, w, HALF);
            self.next_bit = i.checked_sub(1);
        }
    }

    /// The form F_T for a set T of the signs from 3 on (a mask over the bits of J): the sum over the monomials of the
    /// first three signs with their coefficients.
    fn form(&self, program: &mut Program, t: usize) -> Wires {
        let c = &self.coefficients;
        let ones = program.ones(self.place.coins);
        let mut inputs = vec![Input { wires: ones, factor: Factor::number(c[t]) }];
        for i in 0..3 {
            inputs.push(self.signed(program, Sign::Index(i), c[t | 1 << i]));
        }
        let masks = [0b011, 0b101, 0b110];
        for p in 0..3 {
            let (w, inv) = self.pairs[p];
            inputs.push(Input { wires: w, factor: Factor::stored(c[t | masks[p]], inv) });
        }
        inputs.push(Input { wires: self.triple, factor: Factor::number(c[t | 0b111]) });
        program.lanes(&inputs)
    }

    /// Value at of the level, plus the sign s times the next value, under twin j.
    fn merge(&self, program: &mut Program, at: usize, s: Sign, j: usize) -> Wires {
        let w = self.by_sign(program, s, j, self.level[at + 1]);
        program.combine(self.level[at], Fp::ONE, w, Fp::ONE)
    }

    /// Stage 1: the leaves. Leaf j of branch b has the other upper sign if j >> wide is 1, and sign 6 if j & wide is 1.
    fn leaves(&mut self, program: &mut Program) {
        let wide = self.place.index - 6;
        let mut level = Vec::with_capacity(4 << wide);
        for b in 0..2 {
            for j in 0..2 << wide {
                let given = b << 3 | (j >> wide) << (4 + b) | (j & wide) << 6;
                self.level = vec![self.form(program, given), self.form(program, given | 1 << (5 - b))];
                level.push(self.merge(program, 0, Sign::Index(5 - b), j));
            }
        }
        self.level = level;
    }

    /// With 128 points each two leaves merge by sign 6.
    fn third(&mut self, program: &mut Program) {
        let mut level = Vec::with_capacity(4);
        for j in 0..4 {
            level.push(self.merge(program, 2 * j, Sign::Index(6), j));
        }
        self.level = level;
    }

    /// The two values of a branch merge by sign 4 where sign 3 is out and by sign 5 where it is in, under the last twin.
    fn second(&mut self, program: &mut Program) {
        let last = self.place.twins(Sign::Index(4)) - 1;
        let out = self.merge(program, 0, Sign::Index(4), last);
        self.level = vec![out, self.merge(program, 2, Sign::Index(5), last)];
    }

    fn masks(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.place.coins);
        for k in 0..self.place.coins {
            out.push(self.place.mask(k / 4, k % 4));
        }
        out
    }

    /// This party's shares of E and mu, with no pad.
    pub fn keep(&self, program: &Program) -> Shares {
        kept(program, self.e, &self.masks())
    }

    /// The last round.
    pub fn links(&self, program: &mut Program, lambda: &[[glaze_proof::Fp; 4]; 4]) {
        linked(program, self.e, &self.masks(), lambda)
    }
}

/// A party's shares of E and mu. mu_(g, j) is the negative of the mask at entry 4 g + j of the places.
pub fn kept(program: &Program, e: Wires, masks: &[usize]) -> Shares {
    let coins = masks.len();
    let mut out = Shares { e: Vec::with_capacity(coins), mu: Vec::with_capacity(coins / 4) };
    for k in 0..coins {
        out.e.push(glaze_proof::Fp::new(program.share(program.at(e, k)).value()));
    }
    for g in 0..coins / 4 {
        let mut mu = [glaze_proof::Fp::ZERO; 4];
        for j in 0..4 {
            mu[j] = -glaze_proof::Fp::new(program.share(Wire::slot(masks[4 * g + j])).value());
        }
        out.mu.push(mu);
    }
    out
}

/// Link j of quartet g opens at place 4 g + j, as sum_p lambda'_(p, j) E_(4g + p) less its mask.
pub fn linked(program: &mut Program, e: Wires, places: &[usize], lambda: &[[glaze_proof::Fp; 4]; 4]) {
    let quartets = places.len() / 4;
    let (mut by_place, mut masked) = (Vec::with_capacity(4), Vec::with_capacity(4));
    for p in 0..4 {
        by_place.push(program.stride(e, p, 4, quartets));
    }
    for j in 0..4 {
        let (mut inputs, mut masks) = (Vec::with_capacity(4), Vec::with_capacity(quartets));
        for p in 0..4 {
            let factor = Factor::number(Fp::from_i64(lambda[p][j].to_u64() as i64));
            inputs.push(Input { wires: by_place[p], factor });
        }
        for g in 0..quartets {
            masks.push(Wire::slot(places[4 * g + j]));
        }
        let (sum, masks) = (program.lanes(&inputs), program.list(&masks));
        masked.push(program.less_masks(sum, masks));
    }
    program.open_zipped(&masked);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_coefficients_give_the_comb_at_every_index() {
        for index in [6, 7] {
            let (table, c) = (comb(index), coefficients(comb(index)));
            for j in 0..table.len() {
                let mut x = Fp::ZERO;
                for s in 0..table.len() {
                    x = if (!j & s).count_ones() % 2 == 1 { x - c[s] } else { x + c[s] };
                }
                assert!(x == Fp::from_i64(table[j] as i64), "{j}");
            }
        }
    }

    #[test]
    fn top_sends_all_ones_to_far() {
        let (n, far) = (13, 9_123_456_789_012);
        let k = Fp::from_i64(n) + top(n as usize, far);
        assert_eq!((k * Fp::from_i64(UNITS_PER_LN2 as i64)).value(), far);
    }
}
