//! The pool's program on the engine (proofs/glaze.md, The exponential, and Protocol, step 1): for each attempt k, the
//! exponential E_k = K_k ln 2 + e_(J_k) in score units, four masks mu_k, and MACs on these five values under a key of
//! the attempt's own. Each call of [Gates::stage] adds one round of openings.
//!
//! K counts the leading ones of n fair bits b_i = (1 + s_i)/2 of secret signs s_i: K = b_0 (1 + b_1 (1 + ...
//! b_(n-1) (1 + top))). The last two bits meet through the engine's product of their sources, and each other bit
//! multiplies by its sign once, one round after another. The constant top sends the case of n ones to far + e_J,
//! half of P from the middle of the window up to e_J < ln 2.
//!
//! e_J is COMB[J] for the seven bits of J, a polynomial of 128 coefficients in their signs. The first three signs give
//! their eight monomials by three products of sources and one product by a sign. The other four merge the sixteen forms
//! in these monomials by fifteen products by a sign, in a tree whose order of signs differs by branch, so that no sign
//! takes more than five: nineteen products in five rounds.
use glaze::params::UNITS_PER_LN2;
use glaze::session::Coin;
use glaze::tables::COMB;
use moulin_core::field::Fp;
use moulin_mpc::error::{Abort, check};
use moulin_mpc::program::{Factor, HALF, Input, Opened, Program, Stored, Wire, Wires};

use crate::place::{INDEX, Placement, ROW, Sign};

/// The stage at which the table's last product has returned.
const TABLE_DONE: usize = 5;

/// The coefficients of COMB[J] as a polynomial in the signs of J's bits: entry S is the coefficient of the product of
/// the signs of the bits in S.
pub fn table_coefficients() -> [Fp; 128] {
    let inverse = Fp::from_i64(128).inv();
    let mut out = [Fp::ZERO; 128];
    for s in 0..128usize {
        let mut sum = Fp::ZERO;
        for j in 0..128usize {
            let odd = ((!j & s) as u64).count_ones() % 2 == 1;
            let x = Fp::from_i64(COMB[j] as i64);
            sum = if odd { sum - x } else { sum + x };
        }
        out[s] = sum * inverse;
    }
    out
}

/// The constant top, such that the case of n ones gives E = far + e_J, with far half of P from the middle of the
/// window (glaze's comb::far), and so E at least P/2 - ln 2 from it.
pub fn top(chain: usize, far: u64) -> Fp {
    let unit = Fp::from_i64(UNITS_PER_LN2 as i64);
    Fp::from_i64(far as i64) * unit.inv() - Fp::from_i64(chain as i64)
}

/// The program's state between rounds, alike at each party and at the coordinator.
pub struct Gates {
    place: Placement,
    far: u64,
    stage: usize,
    coefficients: [Fp; 128],
    /// The inverse roots of the opened squares, by sign and then attempt, and where the program stores them.
    inverses: Vec<Vec<Fp>>,
    stored: Vec<Stored>,
    /// The chain's next bit to multiply by its sign, counting down, and its value so far.
    next_bit: Option<usize>,
    chain: Wires,
    /// The products of the first three signs, and the product of all three.
    pairs: Vec<(Wires, Stored)>,
    triple: Wires,
    /// The values of the table's current level.
    level: Vec<Wires>,
    /// Where the differences of a row's two keys opened, where E less its mask opened (its tie), and E.
    links: [Opened; 3],
    tie: Opened,
    e: Wires,
}

impl Gates {
    /// The program of a placement, with far the value of a chain of ones, before the engine's products.
    pub fn new(place: &Placement, far: u64) -> Self {
        Self {
            place: place.clone(),
            far,
            stage: 0,
            coefficients: table_coefficients(),
            inverses: Vec::new(),
            stored: Vec::new(),
            next_bit: None,
            chain: Wires::NONE,
            pairs: Vec::new(),
            triple: Wires::NONE,
            level: Vec::new(),
            links: [Opened::NOWHERE; 3],
            tie: Opened::NOWHERE,
            e: Wires::NONE,
        }
    }

    /// The stage at which E opens less its mask.
    fn last(&self) -> usize {
        (self.place.chain - 2).max(TABLE_DONE)
    }

    /// The number of a sign among all signs of an attempt.
    fn number(&self, s: Sign) -> usize {
        match s {
            Sign::Chain(i) => i,
            Sign::Index(i) => self.place.chain + i,
        }
    }

    /// The sign with this number.
    fn sign_at(&self, i: usize) -> Sign {
        if i < self.place.chain { Sign::Chain(i) } else { Sign::Index(i - self.place.chain) }
    }

    /// Coordinate l of the first or the later key of each row.
    fn keys(&self, program: &mut Program, later: bool, l: usize) -> Wires {
        let mut w = Vec::with_capacity(self.place.attempts);
        for k in 0..self.place.attempts {
            w.push(Wire::slot(self.place.key(k, later, l)));
        }
        program.list(&w)
    }

    fn sources(&self, program: &mut Program, s: Sign) -> Wires {
        let mut w = Vec::with_capacity(self.place.attempts);
        for k in 0..self.place.attempts {
            w.push(Wire::slot(self.place.sign(s, k)));
        }
        program.list(&w)
    }

    fn twin(&self, program: &mut Program, s: Sign, j: usize) -> Wires {
        let mut w = Vec::with_capacity(self.place.attempts);
        for k in 0..self.place.attempts {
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

    /// Adds the next round of openings, and says whether there is one. The round's sums come back to
    /// [Program::receive] before the next call.
    pub fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        let s = self.stage;
        self.stage += 1;
        if s == 0 {
            self.start(program)?;
            return Ok(true);
        }
        self.chain_step(program);
        match s {
            1 => self.leaves(program),
            2 => self.third(program),
            3 => self.second(program),
            4 => self.root(program),
            _ => {}
        }
        if s == self.last() {
            self.open_e(program);
        }
        Ok(s <= self.last())
    }

    /// Stage 0: the signs from their opened squares, the links of the MAC keys, the chain's last two bits and its
    /// first product by a sign, and the table's products of its first three signs.
    fn start(&mut self, program: &mut Program) -> Result<(), Abort> {
        let (n, attempts) = (self.place.chain, self.place.attempts);
        let mut sound = true;
        for i in 0..n + INDEX {
            sound &= self.roots(program, self.sign_at(i));
        }
        check(Abort::OpenedValue, sound)?;
        for l in 0..3 {
            let (first, later) = (self.keys(program, false, l), self.keys(program, true, l));
            self.links[l] = program.open_masked(first, later);
        }
        // v = b_(n-2) (1 + b_(n-1) (1 + top)), with q = (1 + top)/4 and b_(n-2) b_(n-1) = (1 + s + s' + s s')/4.
        let q = (Fp::ONE + top(n, self.far)) * HALF * HALF;
        let (a, b) = (Sign::Chain(n - 2), Sign::Chain(n - 1));
        let (both, inverses) = self.product(program, a, b);
        let ones = program.ones(attempts);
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
        let (w01, i01) = self.product(program, t[0], t[1]);
        self.pairs = vec![(w01, i01), self.product(program, t[0], t[2]), self.product(program, t[1], t[2])];
        let s01 = program.lanes(&[Input { wires: w01, factor: Factor::stored(Fp::ONE, i01) }]);
        self.triple = self.by_sign(program, t[2], 0, s01);
        Ok(())
    }

    /// Stores the inverse roots of a sign's opened squares, and says whether each square has a root that is not 0.
    fn roots(&mut self, program: &mut Program, s: Sign) -> bool {
        let attempts = self.place.attempts;
        let mut squares = Vec::with_capacity(attempts);
        for k in 0..attempts {
            squares.push(program.opened_product(program.layout.square(self.place.sign(s, k))));
        }
        let (inverses, mut sound) = (Fp::inverse_roots(&squares), true);
        for k in 0..attempts {
            sound &= inverses[k] != Fp::ZERO;
        }
        self.stored.push(program.store(&inverses));
        self.inverses.push(inverses);
        sound
    }

    /// One bit of the chain: v becomes b_i (1 + v) = (y + s_i y)/2 with y = 1 + v.
    fn chain_step(&mut self, program: &mut Program) {
        if let Some(i) = self.next_bit {
            let ones = program.ones(self.place.attempts);
            let y = program.combine(self.chain, Fp::ONE, ones, Fp::ONE);
            let w = self.by_sign(program, Sign::Chain(i), 0, y);
            self.chain = program.combine(y, HALF, w, HALF);
            self.next_bit = i.checked_sub(1);
        }
    }

    /// The form F_T of the table for a set T of the signs 3 to 6 (a mask over bits 3 to 6 of seven): the sum over the
    /// monomials of the first three signs with their coefficients.
    fn form(&self, program: &mut Program, t: usize) -> Wires {
        let (c, ones) = (&self.coefficients, program.ones(self.place.attempts));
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

    /// x plus the sign s times y, under twin j.
    fn merge(&self, program: &mut Program, x: Wires, s: Sign, j: usize, y: Wires) -> Wires {
        let w = self.by_sign(program, s, j, y);
        program.combine(x, Fp::ONE, w, Fp::ONE)
    }

    /// Stage 1: the eight leaves. Where sign 3 is out, a leaf splits by sign 5 for given signs 4 and 6; where it is in,
    /// by sign 4 for given signs 5 and 6. Leaf (b, x, z) lies at 4b + 2x + z.
    fn leaves(&mut self, program: &mut Program) {
        let mut level = Vec::with_capacity(8);
        for i in 0..8 {
            level.push(self.leaf(program, i / 4, i / 2 % 2, i % 2));
        }
        self.level = level;
    }

    fn leaf(&self, program: &mut Program, b: usize, x: usize, z: usize) -> Wires {
        let (given, var) = if b == 0 { (x << 4 | z << 6, 5) } else { (1 << 3 | x << 5 | z << 6, 4) };
        let low = self.form(program, given);
        let high = self.form(program, given | 1 << var);
        self.merge(program, low, Sign::Index(var), 2 * x + z, high)
    }

    /// Stage 2: the leaves (b, x, 0) and (b, x, 1) merge by sign 6, under twin 2b + x.
    fn third(&mut self, program: &mut Program) {
        let mut level = Vec::with_capacity(4);
        for i in 0..4 {
            let (low, high) = (self.level[2 * i], self.level[2 * i + 1]);
            level.push(self.merge(program, low, Sign::Index(6), i, high));
        }
        self.level = level;
    }

    /// Stage 3: where sign 3 is out the two nodes merge by sign 4, and where it is in by sign 5, under twin 4.
    fn second(&mut self, program: &mut Program) {
        let out = self.merge(program, self.level[0], Sign::Index(4), 4, self.level[1]);
        let inside = self.merge(program, self.level[2], Sign::Index(5), 4, self.level[3]);
        self.level = vec![out, inside];
    }

    /// Stage 4: the root merges by sign 3.
    fn root(&mut self, program: &mut Program) {
        let root = self.merge(program, self.level[0], Sign::Index(3), 0, self.level[1]);
        self.level = vec![root];
    }

    /// The last stage: E = K units + e_J, which opens less mask 0 of its MAC row.
    fn open_e(&mut self, program: &mut Program) {
        let unit = Fp::from_i64(UNITS_PER_LN2 as i64);
        self.e = program.combine(self.chain, unit, self.level[0], Fp::ONE);
        let mut masks = Vec::with_capacity(self.place.attempts);
        for k in 0..self.place.attempts {
            masks.push(Wire::slot(self.place.mask(k, 0).0));
        }
        let masks = program.list(&masks);
        self.tie = program.open_masked(self.e, masks);
    }

    /// Coordinate l of the MAC of mask v of row k: the engine's product with the key at its place, plus the opened
    /// difference of the keys times the mask at the row's second place.
    fn mac(&self, program: &Program, k: usize, v: usize, l: usize) -> Fp {
        let (m, later) = self.place.mask(k, v);
        let held = program.share(Wire::slot(program.layout.product(self.place.key(k, later, l), m)));
        let link = if later { program.opened(self.links[l].first + k) } else { Fp::ZERO };
        held + link * program.share(Wire::slot(m))
    }

    /// This party's coins, once the last stage's sums have returned and before the final check sheds the shares.
    pub fn keep(&self, program: &Program) -> Vec<Coin> {
        let mut coins = Vec::with_capacity(self.place.attempts);
        for k in 0..self.place.attempts {
            coins.push(self.coin(program, k));
        }
        coins
    }

    /// The coin of attempt k.
    fn coin(&self, program: &Program, k: usize) -> Coin {
        let mut key = [glaze_proof::Fp::new(0); 3];
        let mut macs = [[glaze_proof::Fp::new(0); 3]; ROW];
        let tie = program.opened(self.tie.first + k);
        for l in 0..3 {
            let delta = program.share(Wire::slot(self.place.key(k, false, l)));
            key[l] = moved(delta);
            macs[0][l] = moved(self.mac(program, k, 0, l) + tie * delta);
            for v in 1..ROW {
                macs[v][l] = moved(self.mac(program, k, v, l));
            }
        }
        let mut mu = [glaze_proof::Fp::new(0); 4];
        for j in 0..4 {
            mu[j] = moved(program.share(Wire::slot(self.place.mask(k, j + 1).0)));
        }
        let e = moved(program.share(program.at(self.e, k)));
        Coin { e, mu, key, macs }
    }
}

/// The same value modulo P, in the form that glaze reads.
fn moved(x: Fp) -> glaze_proof::Fp {
    glaze_proof::Fp::new(x.value())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_coefficients_give_the_table_at_every_index() {
        let c = table_coefficients();
        for j in 0..128usize {
            let mut x = Fp::ZERO;
            for s in 0..128usize {
                let minus = (!j & s).count_ones() % 2 == 1;
                x = if minus { x - c[s] } else { x + c[s] };
            }
            assert!(x == Fp::from_i64(COMB[j] as i64), "{j}");
        }
    }

    #[test]
    fn top_sends_all_ones_to_far() {
        let (n, far) = (13, 9_123_456_789_012);
        let unit = Fp::from_i64(UNITS_PER_LN2 as i64);
        let k = Fp::from_i64(n) + top(n as usize, far);
        assert_eq!((k * unit).value(), far);
    }
}
