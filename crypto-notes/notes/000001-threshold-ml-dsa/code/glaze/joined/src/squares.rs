//! The pool's program on squares: the E_k and links of [crate::gates], with a square or a cross per product.
//!
//! Times(x, y) = ((x + y)^2 - x^2 - y^2) / 2 serves wherever both squares are known as forms. The chain is formed in
//! two halves, and one product joins them. The comb is a sum of eight terms, each a product of low bits times a form
//! in the products of the high bits. A set of bits is written as a number, with the digit e for bit e.
use crate::gates;
use crate::listing::Shares;
use crate::slots::Slots;
use glaze::params::UNITS_PER_LN2;
use moulin_core::field::Fp;
use moulin_mpc::error::{Abort, check};
use moulin_mpc::program::{Factor, HALF, Input, Opened, Program, Wire, Wires};

/// The products of three and four high bits, each with its two factors. No factor is the pair of bits 2 and 3.
const JOINS: [[usize; 3]; 5] = [[7, 4, 3], [11, 8, 3], [13, 8, 5], [14, 8, 6], [15, 5, 10]];
/// The pairs of bits, rising. The first three lie among three bits, and the last is never crossed.
const PAIRS: [usize; 6] = [3, 5, 6, 9, 10, 12];

/// From the values of a function on all sets to its coefficients on the products of bits.
fn on_products(values: &mut [Fp]) {
    let mut bit = 1;
    while bit < values.len() {
        for s in 0..values.len() {
            if s & bit != 0 {
                values[s] = values[s] - values[s ^ bit];
            }
        }
        bit *= 2;
    }
}

/// For each set I of low bits, the coefficients of F_I and of its square on the products of the high bits.
pub fn forms(table: &[u64]) -> Vec<[Vec<Fp>; 2]> {
    let mut out = vec![[Vec::new(), Vec::new()]; 8];
    for h in 0..table.len() / 8 {
        let mut c = [Fp::ZERO; 8];
        for l in 0..8 {
            c[l] = Fp::from_i64(table[l + 8 * h] as i64);
        }
        on_products(&mut c);
        for set in 0..8 {
            out[set][0].push(c[set]);
            out[set][1].push(c[set] * c[set]);
        }
    }
    for set in 0..8 {
        on_products(&mut out[set][0]);
        on_products(&mut out[set][1]);
    }
    out
}

/// The coefficients of U, the value of the upper half, and of its square on the products of this half.
pub fn upper(chain: usize, far: u64) -> [Vec<Fp>; 2] {
    let (unit, low) = (Fp::from_i64(UNITS_PER_LN2 as i64), chain.div_ceil(2));
    let (mut out, mut before) = ([Vec::new(), Vec::new()], Fp::ZERO);
    for i in 1..chain - low + 1 {
        let last = Fp::from_i64(far as i64) - unit * Fp::from_i64(low as i64);
        let value = if low + i == chain { last } else { unit * Fp::from_i64(i as i64) };
        out[0].push(value - before);
        out[1].push(value * value - before * before);
        before = value;
    }
    out
}

/// Where the result of a product goes.
#[derive(Clone, Copy)]
enum Target {
    Chain(usize),
    Low(usize),
    High(usize),
    Term,
}

/// A product that opens in this round: x + y less its mask, the mask, and the forms of both squares.
struct Asked {
    masked: Wires,
    mask: Wires,
    squares: [Wires; 2],
    target: Target,
}

/// The program's state between rounds, alike at each party and at the coordinator.
pub struct Squares {
    slots: Slots,
    far: u64,
    stage: usize,
    /// The masks of each coin that have served.
    used: usize,
    asked: Vec<Asked>,
    /// The bits of the chain, which become the products of each half from its first bit on.
    chain: Vec<Wires>,
    /// The products of low bits and of high bits, by set.
    low: [Wires; 8],
    high: [Wires; 16],
    /// The join of the halves and the seven products of the comb.
    terms: Vec<Wires>,
    e: Wires,
}

impl Squares {
    /// The program on these places, with far the value of a chain of ones, before the engine's products.
    pub fn new(slots: Slots, far: u64) -> Self {
        let (low, high, e) = ([Wires::NONE; 8], [Wires::NONE; 16], Wires::NONE);
        let (asked, chain, terms) = (Vec::new(), Vec::new(), Vec::new());
        Self { slots, far, stage: 0, used: 0, asked, chain, low, high, terms, e }
    }

    /// The round of the join.
    fn join_round(&self) -> usize {
        let (half, shape) = (self.slots.chain.div_ceil(2), self.slots.shape);
        if shape.tree == 1 { (half - 1).ilog2() as usize + 2 } else { half - shape.cross[0] }
    }

    /// The rounds of openings under square masks.
    pub fn rounds(&self) -> usize {
        let cross = self.slots.shape.cross;
        self.join_round().max(3 - cross[1] * cross[2])
    }

    /// The places, E, and the products of each half of the chain.
    #[cfg(feature = "lab")]
    pub fn view(&self) -> (&Slots, Wires, &[Wires]) {
        (&self.slots, self.e, &self.chain)
    }

    /// Adds the next round of openings and says whether there is one. The round's sums come back to
    /// [Program::receive] before the next call. The call after the last round forms E.
    pub fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        let s = self.stage;
        check(Abort::OutOfTurn, s <= self.rounds())?;
        self.stage += 1;
        if s == 0 {
            self.start(program)?;
        }
        if s == self.rounds() {
            self.finish(program);
            return Ok(false);
        }
        self.halves(program, s + 1);
        self.comb(program, s + 1);
        self.open(program);
        Ok(true)
    }

    /// The bits from their opened squares, and the products that pairs of ciphertexts give.
    fn start(&mut self, program: &mut Program) -> Result<(), Abort> {
        let (coins, n, index, cross) =
            (self.slots.coins, self.slots.chain, self.slots.index, self.slots.shape.cross);
        let (ones, mut sound) = (program.ones(coins), true);
        let (mut sources, mut inverses, mut bits) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..n + index {
            let (mut wires, mut squares) = (Vec::with_capacity(coins), Vec::with_capacity(coins));
            for k in 0..coins {
                wires.push(Wire::slot(self.slots.source(k, i)));
                squares.push(program.opened_product(program.layout.square(self.slots.source(k, i))));
            }
            let (a, roots) = (program.list(&wires), Fp::inverse_roots(&squares));
            for k in 0..coins {
                sound = sound && roots[k] != Fp::ZERO;
            }
            let factor = Factor::stored(HALF, program.store(&roots));
            bits.push(program.lanes(&[times(ones, HALF), Input { wires: a, factor }]));
            sources.push(a);
            inverses.push(roots);
        }
        check(Abort::OpenedValue, sound)?;
        self.chain = bits[..n].to_vec();
        (self.low[0], self.high[0]) = (ones, ones);
        for e in 0..index {
            if e < 3 {
                self.low[1 << e] = bits[n + e];
            } else {
                self.high[1 << (e - 3)] = bits[n + e];
            }
        }
        // The crossed products: the first source of the unit, the pair as a set, and where the product goes.
        let mut crossed = Vec::new();
        for h in 0..2 * cross[0] {
            crossed.push((h * n.div_ceil(2), 3, Target::Chain(h * n.div_ceil(2) + 1)));
        }
        for p in 0..3 * cross[1] {
            crossed.push((n, PAIRS[p], Target::Low(PAIRS[p])));
        }
        for p in 0..(if index == 7 { 5 } else { 3 }) * cross[2] {
            crossed.push((n + 3, PAIRS[p], Target::High(PAIRS[p])));
        }
        for j in 0..crossed.len() {
            let (from, pair, target) = crossed[j];
            let (a, b) = (from + pair.trailing_zeros() as usize, from + pair.ilog2() as usize);
            let mut both = Vec::with_capacity(coins);
            for k in 0..coins {
                both.push(inverses[a][k] * inverses[b][k]);
            }
            // With s = 2 x - 1 and t = 2 y - 1, x y = (s t - 1)/4 + (x + y)/2.
            let (wires, quarter) = (program.products_of(sources[a], sources[b]), HALF * HALF);
            let product = Input { wires, factor: Factor::stored(quarter, program.store(&both)) };
            let inputs = [product, times(ones, -quarter), times(bits[a], HALF), times(bits[b], HALF)];
            let made = program.lanes(&inputs);
            self.put(target, made);
        }
        Ok(())
    }

    fn put(&mut self, target: Target, made: Wires) {
        match target {
            Target::Chain(i) => self.chain[i] = made,
            Target::Low(set) => self.low[set] = made,
            Target::High(set) => self.high[set] = made,
            Target::Term => self.terms.push(made),
        }
    }

    /// Times(x, y), under the next mask of each coin.
    fn ask(&mut self, program: &mut Program, x: Wires, y: Wires, squares: [Wires; 2], target: Target) {
        let mut masks = Vec::with_capacity(self.slots.coins);
        for k in 0..self.slots.coins {
            masks.push(Wire::slot(self.slots.mask(k, self.used)));
        }
        self.used += 1;
        let (sum, mask) = (program.combine(x, Fp::ONE, y, Fp::ONE), program.list(&masks));
        self.asked.push(Asked { masked: program.less_masks(sum, mask), mask, squares, target });
    }

    /// The products of this round in both halves, and their join.
    fn halves(&mut self, program: &mut Program, round: usize) {
        let (n, shape) = (self.slots.chain, self.slots.shape);
        let half = n.div_ceil(2);
        for h in 0..2 {
            let (from, len) = if h == 0 { (0, half) } else { (half, n - half) };
            for i in 1..len {
                let d = round - 1;
                let (now, partner) = if shape.tree == 1 {
                    (i >> d & 1 == 1, (i >> d << d).max(1) - 1)
                } else {
                    (i == round + shape.cross[0], i - 1)
                };
                if now {
                    let (x, y) = (self.chain[from + partner], self.chain[from + i]);
                    self.ask(program, x, y, [x, y], Target::Chain(from + i));
                }
            }
        }
        if round == self.join_round() {
            let c = upper(n, self.far);
            let (g, square) =
                (form(program, &self.chain[half..], &c[0]), form(program, &self.chain[half..], &c[1]));
            let all = self.chain[half - 1];
            self.ask(program, all, g, [all, square], Target::Term);
        }
    }

    /// The products of this round in the comb.
    fn comb(&mut self, program: &mut Program, round: usize) {
        let (cross, wide) = (self.slots.shape.cross, self.slots.index - 6);
        for p in 0..3 {
            if round == 1 && cross[1] == 0 {
                let (x, y) = (self.low[PAIRS[p] & (PAIRS[p] - 1)], self.low[1 << PAIRS[p].trailing_zeros()]);
                self.ask(program, x, y, [x, y], Target::Low(PAIRS[p]));
            }
        }
        if round == 2 - cross[1] {
            let (x, y) = (self.low[3], self.low[4]);
            self.ask(program, x, y, [x, y], Target::Low(7));
        }
        for p in 0..3 + 3 * wide {
            if round == 1 && (cross[2] == 0 || p == 5) {
                let (x, y) =
                    (self.high[PAIRS[p] & (PAIRS[p] - 1)], self.high[1 << PAIRS[p].trailing_zeros()]);
                self.ask(program, x, y, [x, y], Target::High(PAIRS[p]));
            }
        }
        for j in 0..1 + 4 * wide {
            if round == 2 - cross[2] {
                let (x, y) = (self.high[JOINS[j][1]], self.high[JOINS[j][2]]);
                self.ask(program, x, y, [x, y], Target::High(JOINS[j][0]));
            }
        }
        if round == 3 - cross[1] * cross[2] {
            let c = forms(gates::comb(self.slots.index));
            for set in 1..8 {
                let (f, square) =
                    (form(program, &self.high, &c[set][0]), form(program, &self.high, &c[set][1]));
                let m = self.low[set];
                self.ask(program, m, f, [m, square], Target::Term);
            }
        }
    }

    /// Opens what this round asked, coin by coin, and forms the products, which wait for the sums. The engine's Square
    /// opens each vector alone, so it does not give this order.
    fn open(&mut self, program: &mut Program) {
        let (asked, mut masked) = (core::mem::take(&mut self.asked), Vec::new());
        for j in 0..asked.len() {
            masked.push(asked[j].masked);
        }
        let at = program.open_zipped(&masked);
        let ones = program.ones(self.slots.coins);
        let halves = program.lanes(&[times(ones, HALF)]);
        for j in 0..asked.len() {
            let (t, a) = (Opened { first: at.first + j, step: at.step }, &asked[j]);
            let inputs = [
                times(program.products_of(a.mask, a.mask), HALF),
                Input { wires: a.mask, factor: Factor::opened(Fp::ONE, t) },
                Input { wires: halves, factor: Factor::both_opened(t, t) },
                times(a.squares[0], -HALF),
                times(a.squares[1], -HALF),
            ];
            let made = program.lanes(&inputs);
            self.put(a.target, made);
        }
    }

    /// E = ln 2 times the sum of the lower products, plus the terms and the form of the empty set.
    fn finish(&mut self, program: &mut Program) {
        assert!(self.used == self.slots.masks() && self.terms.len() == 8, "each mask has served");
        let c = forms(gates::comb(self.slots.index));
        let mut inputs = vec![times(form(program, &self.high, &c[0][0]), Fp::ONE)];
        for i in 0..self.slots.chain.div_ceil(2) {
            inputs.push(times(self.chain[i], Fp::from_i64(UNITS_PER_LN2 as i64)));
        }
        for j in 0..self.terms.len() {
            inputs.push(times(self.terms[j], Fp::ONE));
        }
        self.e = program.lanes(&inputs);
    }

    fn plains(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.slots.coins);
        for k in 0..self.slots.coins {
            out.push(self.slots.plain(k));
        }
        out
    }

    /// This party's shares of E and mu, with no pad.
    pub fn keep(&self, program: &Program) -> Shares {
        gates::kept(program, self.e, &self.plains())
    }

    /// The last round, as in the program by kinds.
    pub fn links(&self, program: &mut Program, lambda: &[[glaze_proof::Fp; 4]; 4]) {
        gates::linked(program, self.e, &self.plains(), lambda)
    }
}

fn times(wires: Wires, x: Fp) -> Input {
    Input { wires, factor: Factor::number(x) }
}

/// The sum of the first vectors with these coefficients.
fn form(program: &mut Program, wires: &[Wires], c: &[Fp]) -> Wires {
    let mut inputs = Vec::with_capacity(c.len());
    for i in 0..c.len() {
        inputs.push(times(wires[i], c[i]));
    }
    program.lanes(&inputs)
}
