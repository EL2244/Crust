//! Gadgets on a program: secret signs, bits and trits, comparisons with public numbers, the nonce, the exponential
//! noise with the mask, and the key. A step that opens values puts them into the program's next round and gives wires
//! that wait for it. Masks come from the caller in the order in which they open.
use moulin_core::dist::{
    BITS, CANDIDATE_BITS, CANDIDATES, CELL_LOG, CELLS, M, NOISE_BITS, NOISE_PERIOD, NUMBERS, SIGNS,
    THRESHOLDS, TOP_BITS, V,
};
use moulin_core::field::{Fp, P};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::params::{WIDE_S1, WIDE_S2};

use crate::maps::{Map, SETS};
use crate::program::{Factor, HALF, Input, Opened, Program, Stored, Term, Wire, Wires};
use crate::{Abort, check};

/// Refuses an opened value of false form: a square or cube that is 0 or has no root, or a bit that is neither
/// 0 nor 1. Of these a true run can give only the zero, with chance about 1/P for each source.
pub fn formed(holds: bool) -> Result<(), Abort> {
    check(Abort::OpenedValue, holds)
}

/// Masks that the steps of a program take one run after another.
pub struct Masks {
    slots: Wires,
    used: usize,
}

impl Masks {
    /// Masks from these slots.
    pub fn new(slots: Wires) -> Self {
        Self { slots, used: 0 }
    }

    /// The next masks.
    pub fn take(&mut self, count: usize) -> Wires {
        self.used += count;
        self.slots.slice(self.used - count, self.used)
    }

    /// Whether all masks are taken.
    pub fn spent(&self) -> bool {
        self.used == self.slots.len()
    }
}

/// Sign: secret signs. For a source a whose square the engine opened, with s the root of a^2 below P/2, a/s is a uniform
/// sign that the square does not show.
#[derive(Clone, Copy)]
pub struct Signs {
    a: Wires,
    inverses: Stored,
}

impl Signs {
    /// The signs of these slots. It clears the flag unless each opened square is a square other than 0, and the caller
    /// then refuses the run.
    pub fn new(program: &mut Program, a: Wires, sound: &mut bool) -> Self {
        let mut squares = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            let square = program.layout.square(program.at(a, i).0 as usize);
            squares.push(program.opened_product(square));
        }
        let inverses = Fp::inverse_roots(&squares);
        for i in 0..inverses.len() {
            *sound = *sound && inverses[i] != Fp::ZERO;
        }
        Self { a, inverses: program.store(&inverses) }
    }

    /// The bits (1 + a/s)/2.
    pub fn bits(&self, program: &mut Program) -> Wires {
        let ones = program.ones(self.a.len());
        program.lanes(&[Input { wires: ones, factor: Factor::number(HALF) }, self.times(HALF)])
    }

    /// The signs times a number, as an input of a sum.
    fn times(&self, factor: Fp) -> Input {
        Input { wires: self.a, factor: Factor::stored(factor, self.inverses) }
    }
}

/// Uniform bits from these slots.
pub fn bits(program: &mut Program, a: Wires, sound: &mut bool) -> Wires {
    Signs::new(program, a, sound).bits(program)
}

/// Numbers of width bits each, low bit first, as one wire a number.
pub fn numbers(program: &mut Program, bits: Wires, width: usize) -> Wires {
    let (count, mut inputs) = (bits.len() / width, Vec::with_capacity(width));
    for j in 0..width {
        let column = program.stride(bits, j, width, count);
        inputs.push(Input { wires: column, factor: Factor::number(Fp::from_i64(1 << j)) });
    }
    program.lanes(&inputs)
}

/// The products b_(2i + 1) b_(2i) of a number's bits, with i rising, which a comparison reads as digits in base 4.
pub fn bit_pairs(program: &mut Program, bits: Wires, masks: Wires) -> Wires {
    program.and(bits.slice(1, bits.len()).every_other(), bits.every_other(), masks)
}

/// A wire that no step reads.
const MISSING: Wire = Wire(u32::MAX);

/// [2h + l = x] as its coefficients on 1, h, l and h l.
const fn digit_is(x: u64) -> [i64; 4] {
    match x {
        3 => [0, 0, 0, 1],
        2 => [0, 1, 0, -1],
        1 => [0, 0, 1, -1],
        _ => [1, -1, -1, 1],
    }
}

/// [2h + l < x] in the same form.
const fn digit_below(x: u64) -> [i64; 4] {
    match x {
        3 => [1, 0, 0, -1],
        2 => [1, -1, 0, 0],
        1 => [1, -1, -1, 1],
        _ => [0, 0, 0, 0],
    }
}

fn form(program: &mut Program, coefficients: [i64; 4], wires: [Wire; 4]) -> Wire {
    let mut terms = Vec::with_capacity(4);
    for j in 0..4 {
        terms.push(wires[j].times(Fp::from_i64(coefficients[j])));
    }
    program.sum(&terms)
}

/// The products of one round on n segments: eq lt' for each join, and eq eq' unless the right segment is the last.
const fn round_products(n: usize) -> usize {
    if n >= 2 && n & 1 == 0 { n - 1 } else { n / 2 * 2 }
}

/// A run of digits of a hidden number beside those of a public one: [below] and [equal].
#[derive(Clone, Copy)]
struct Segment {
    below: Wire,
    equal: Wire,
}

/// Appends the factors of a round's products on one list.
fn factors(list: &[Segment], xs: &mut Vec<Wire>, ys: &mut Vec<Wire>) {
    for j in 0..list.len() / 2 {
        xs.push(list[2 * j].equal);
        ys.push(list[2 * j + 1].below);
        if 2 * j + 2 != list.len() {
            xs.push(list[2 * j].equal);
            ys.push(list[2 * j + 1].equal);
        }
    }
}

/// The list after a round, from the round's products on it, two for each join but the last of an even list.
fn joined(program: &mut Program, list: &[Segment], products: Wires) -> Vec<Segment> {
    let n = list.len();
    let mut joined = Vec::with_capacity(n.div_ceil(2));
    for j in 0..n / 2 {
        let below =
            program.sum(&[list[2 * j].below.times(Fp::ONE), program.at(products, 2 * j).times(Fp::ONE)]);
        let equal = if 2 * j + 2 != n { program.at(products, 2 * j + 1) } else { MISSING };
        joined.push(Segment { below, equal });
    }
    if n % 2 == 1 {
        joined.push(list[n - 1]);
    }
    joined
}

/// Less: comparisons [b < k] of numbers b held as bits with public numbers k. Each starts from its digits in base 4, high
/// digit first, and each round joins neighbours: below + equal below', equal equal'. All run in lockstep.
pub struct Comparisons {
    lists: Vec<Vec<Segment>>,
}

impl Comparisons {
    /// No comparison yet.
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self { lists: Vec::new() }
    }

    /// Adds [b < k] for a number b of 2g bits with its g products of pairs, which have returned.
    pub fn push(&mut self, program: &mut Program, bits: Wires, pairs: Wires, k: u64) {
        let g = pairs.len();
        assert!(bits.len() == 2 * g && g < 32 && k < 1 << (2 * g), "a number of 2g bits meets a k below 4^g");
        let mut list = Vec::with_capacity(g);
        for high_first in 0..g {
            let i = g - 1 - high_first;
            let wires =
                [program.one(), program.at(bits, 2 * i + 1), program.at(bits, 2 * i), program.at(pairs, i)];
            let digit = k >> (2 * i) & 3;
            let below = form(program, digit_below(digit), wires);
            let equal = form(program, digit_is(digit), wires);
            list.push(Segment { below, equal });
        }
        self.lists.push(list);
    }

    /// One round of all comparisons. The [equal] of a list's last segment is never read, so it is not made.
    pub fn round(&mut self, program: &mut Program, masks: &mut Masks) {
        let (mut xs, mut ys) = (Vec::new(), Vec::new());
        for c in 0..self.lists.len() {
            factors(&self.lists[c], &mut xs, &mut ys);
        }
        let (taken, x, y) = (masks.take(xs.len()), program.list(&xs), program.list(&ys));
        let products = program.and(x, y, taken);
        let mut next = 0;
        for c in 0..self.lists.len() {
            let count = round_products(self.lists[c].len());
            self.lists[c] = joined(program, &self.lists[c], products.slice(next, next + count));
            next += count;
        }
    }

    /// The bit [b < k] of comparison c, once its last round has returned.
    pub fn result(&self, c: usize) -> Wire {
        assert!(self.lists[c].len() == 1, "a comparison gives its bit after its last round");
        self.lists[c][0].below
    }
}

/// The place of the first of these opened bits from place from on that is 1, or their count if there is none. It
/// clears the flag unless each value is a bit.
pub fn first_one(bits: &[Fp], from: usize, sound: &mut bool) -> usize {
    let mut first = bits.len();
    for i in 0..bits.len() {
        *sound = *sound && (bits[i] == Fp::ZERO || bits[i] == Fp::ONE);
        if first == bits.len() && i >= from && bits[i] == Fp::ONE {
            first = i;
        }
    }
    first
}

/// Block: the nonces of four attempts. Each of the 11,264 entries is la + lb lc, for two weighted sums la and lb of its 14
/// signs and the count lc of ones among its 7 bits. A Hadamard matrix mixes the entries, and one more sign multiplies
/// each result.
pub struct NonceBlock {
    sign: Signs,
    sign_masks: Wires,
    product_masks: [Wires; 2],
    sums: [Wires; 3],
    product: Wires,
    nonces: Wires,
}

fn half(x: i64) -> Fp {
    Fp::from_i64(x) * HALF
}

impl NonceBlock {
    /// A block on the sources of its 21 runs of signs, the sources of the last signs with their masks, and the two
    /// masks of the product lb lc.
    pub fn new(
        program: &mut Program,
        runs: &[Wires],
        last: [Wires; 2],
        product_masks: [Wires; 2],
        sound: &mut bool,
    ) -> Self {
        let mut signs = Vec::with_capacity(SIGNS + BITS);
        for j in 0..SIGNS + BITS {
            signs.push(Signs::new(program, runs[j], sound));
        }
        let sign = Signs::new(program, last[0], sound);
        // The sum of seven bits (1 + e)/2 is 7/2 plus half of the sum of their signs.
        let ones = Input { wires: program.ones(last[0].len()), factor: Factor::number(half(BITS as i64)) };
        let (mut la, mut lb, mut lc) = (Vec::new(), Vec::new(), vec![ones]);
        for j in 0..SIGNS {
            la.push(signs[j].times(half(M[j])));
            lb.push(signs[j].times(half(V[j])));
        }
        for j in SIGNS..SIGNS + BITS {
            lc.push(signs[j].times(HALF));
        }
        let sums = [program.lanes(&la), program.lanes(&lb), program.lanes(&lc)];
        Self { sign, sign_masks: last[1], product_masks, sums, product: Wires::NONE, nonces: Wires::NONE }
    }

    /// First round: the product lb lc.
    pub fn multiply(&mut self, program: &mut Program) {
        self.product =
            program.product(self.sums[1], self.sums[2], self.product_masks[0], self.product_masks[1]);
    }

    /// Second round: the mixing, and the product with the last signs.
    pub fn mix(&mut self, program: &mut Program) {
        let entries = program.combine(self.sums[0], Fp::ONE, self.product, Fp::ONE);
        let mixed = program.map(entries, Map::Hadamard);
        self.nonces = program.times_sign(self.sign.a, self.sign.inverses, mixed, self.sign_masks);
    }

    /// The block's 11,264 coordinates, once the second round has returned.
    pub fn nonces(&self) -> Wires {
        self.nonces
    }
}

/// The masks that the noise and the candidates of one attempt take.
pub const NOISE_MASKS: usize = 1_165;

/// The exponential noise E of one attempt (by Less), and its two candidates for the mask r, with OneHot on their top
/// bits. Each binary digit of E is a
/// comparison of a uniform number with a threshold. A candidate has 44 bits and serves if it lies below P. The products
/// of all sets of its seven top bits give the indicators of its cell.
pub struct Noise {
    /// The bits of the twelve numbers and then of the two candidates, and their products of pairs.
    numbers: Vec<Wires>,
    pairs: Vec<Wires>,
    low_bits: Wires,
    masks: Masks,
    comparisons: Comparisons,
    /// For each candidate, the product of each set of its top bits.
    sets: Vec<Wire>,
    in_range: Opened,
}

/// The joins of sets of top bits after the first and the second round of comparisons.
const FIRST_JOINS: [[usize; 2]; 2] = [[96, 24], [6, 1]];
const SECOND_JOINS: [[usize; 2]; 1] = [[120, 7]];

impl Noise {
    /// The gadget on the sources of the numbers' bits, of the low bits and of the candidates' bits, with its masks.
    pub fn new(
        program: &mut Program,
        numbers: &[Wires],
        low_bits: Wires,
        candidates: &[Wires],
        masks: Wires,
        sound: &mut bool,
    ) -> Self {
        assert!(masks.len() == NOISE_MASKS, "an attempt's noise takes 1,165 masks");
        let mut all = Vec::with_capacity(NUMBERS + CANDIDATES);
        for u in 0..NUMBERS {
            all.push(bits(program, numbers[u], sound));
        }
        let low_bits = bits(program, low_bits, sound);
        for c in 0..CANDIDATES {
            all.push(bits(program, candidates[c], sound));
        }
        Self {
            numbers: all,
            pairs: Vec::new(),
            low_bits,
            masks: Masks::new(masks),
            comparisons: Comparisons::new(),
            sets: vec![MISSING; CANDIDATES * SETS],
            in_range: Opened::NOWHERE,
        }
    }

    /// The next masks of the run, for a step of the design beside the noise's own.
    pub fn take(&mut self, count: usize) -> Wires {
        self.masks.take(count)
    }

    /// The bits of candidate c, low bit first.
    pub fn candidate_bits(&self, c: usize) -> Wires {
        self.numbers[NUMBERS + c]
    }

    /// First round: the products of pairs of bits, of the numbers and then of the candidates.
    pub fn pairs(&mut self, program: &mut Program) {
        let (mut high, mut low) = (Vec::new(), Vec::new());
        for u in 0..self.numbers.len() {
            let bits = self.numbers[u];
            high.push(bits.slice(1, bits.len()).every_other());
            low.push(bits.every_other());
        }
        let (high, low) = (program.concat(&high), program.concat(&low));
        let masks = self.masks.take(high.len());
        let products = program.and(high, low, masks);
        let mut at = 0;
        for u in 0..self.numbers.len() {
            let count = self.numbers[u].len() / 2;
            self.pairs.push(products.slice(at, at + count));
            at += count;
        }
    }

    /// Starts the comparisons: those of E's digits with their thresholds, and then each candidate's with P.
    pub fn compare(&mut self, program: &mut Program) {
        for row in 0..THRESHOLDS.len() {
            let (u, threshold, _) = THRESHOLDS[row];
            self.comparisons.push(program, self.numbers[u], self.pairs[u], threshold);
        }
        for c in NUMBERS..NUMBERS + CANDIDATES {
            self.comparisons.push(program, self.numbers[c], self.pairs[c], P);
        }
    }

    /// One of the five rounds of the comparisons.
    pub fn round(&mut self, program: &mut Program) {
        self.comparisons.round(program, &mut self.masks);
    }

    /// Beside the first round of comparisons: products within the top bits 3 to 6 and within 0 to 2. Bits 38 and 39,
    /// 40 and 41, and 42 and 43 of a candidate have their products among its pairs.
    pub fn first_joins(&mut self, program: &mut Program) {
        for c in 0..CANDIDATES {
            for bit in 0..TOP_BITS {
                self.sets[SETS * c + (1 << bit)] =
                    program.at(self.numbers[NUMBERS + c], CELL_LOG as usize + bit);
            }
            self.sets[SETS * c + 6] = program.at(self.pairs[NUMBERS + c], 19);
            self.sets[SETS * c + 24] = program.at(self.pairs[NUMBERS + c], 20);
            self.sets[SETS * c + 96] = program.at(self.pairs[NUMBERS + c], 21);
        }
        self.join(program, &FIRST_JOINS);
    }

    /// Beside the second round: products across the two groups.
    pub fn second_joins(&mut self, program: &mut Program) {
        self.join(program, &SECOND_JOINS);
    }

    /// For each join, the product of each nonempty subset of its left set with each of its right set.
    fn join(&mut self, program: &mut Program, joins: &[[usize; 2]]) {
        let (mut xs, mut ys, mut joined) = (Vec::new(), Vec::new(), Vec::new());
        for c in 0..CANDIDATES {
            for j in 0..joins.len() {
                let (left, right) = (joins[j][0], joins[j][1]);
                for xy in 0..SETS * SETS {
                    let (x, y) = (xy / SETS, xy % SETS);
                    if x != 0 && y != 0 && x & !left == 0 && y & !right == 0 {
                        xs.push(self.sets[SETS * c + x]);
                        ys.push(self.sets[SETS * c + y]);
                        joined.push(SETS * c + (x | y));
                    }
                }
            }
        }
        let (x, y, masks) = (program.list(&xs), program.list(&ys), self.masks.take(joined.len()));
        let products = program.and(x, y, masks);
        for i in 0..joined.len() {
            self.sets[joined[i]] = program.at(products, i);
        }
    }

    /// After the last round: opens each candidate's bit [r < P].
    pub fn open_ranges(&mut self, program: &mut Program) {
        let mut results = Vec::with_capacity(CANDIDATES);
        for c in 0..CANDIDATES {
            results.push(self.comparisons.result(THRESHOLDS.len() + c));
        }
        let results = program.list(&results);
        self.in_range = program.open(results);
        assert!(self.masks.spent(), "the noise takes each of its masks");
    }

    /// The first candidate below P, or the count of candidates if the attempt is void.
    pub fn candidate(&self, program: &Program, sound: &mut bool) -> usize {
        first_one(program.opened_run(self.in_range.first, CANDIDATES), 0, sound)
    }

    /// E + r, with this candidate as r.
    pub fn masked_noise(&self, program: &mut Program, candidate: usize) -> Wire {
        let mut terms: Vec<Term> = Vec::new();
        for row in 0..THRESHOLDS.len() {
            terms.push(self.comparisons.result(row).times(Fp::from_i64(1 << THRESHOLDS[row].2)));
        }
        for j in 0..NOISE_BITS {
            terms.push(program.at(self.low_bits, j).times(Fp::from_i64(1 << (j % NOISE_PERIOD))));
        }
        for j in 0..CANDIDATE_BITS {
            terms.push(program.at(self.numbers[NUMBERS + candidate], j).times(Fp::from_i64(1 << j)));
        }
        program.sum(&terms)
    }

    /// The indicators [floor(r / 2^37) = j] for j below 120.
    pub fn cell_bits(&self, program: &mut Program, candidate: usize) -> Wires {
        let mut sets = vec![program.one()];
        for set in 1..SETS {
            sets.push(self.sets[SETS * candidate + set]);
        }
        let sets = program.list(&sets);
        program.map(sets, Map::OneHot).slice(0, CELLS)
    }
}

/// Half the weighted sum of runs of signs, from the run that starts at first.
fn weighted_signs(
    program: &mut Program,
    a: Wires,
    first: usize,
    run: usize,
    weights: &[i64],
    sound: &mut bool,
) -> Wires {
    let mut inputs = Vec::with_capacity(weights.len());
    for k in 0..weights.len() {
        let signs = Signs::new(program, a.slice(first + run * k, first + run * (k + 1)), sound);
        inputs.push(signs.times(half(weights[k])));
    }
    program.lanes(&inputs)
}

/// A key of the wide distribution (the lopsided key of the specification), s1 and then s2, from the sources of 12,544
/// signs.
pub fn wide_key(program: &mut Program, a: Wires, sound: &mut bool) -> Wires {
    let s1 = weighted_signs(program, a, 0, LEN_L, &WIDE_S1, sound);
    let s2 = weighted_signs(program, a, WIDE_S1.len() * LEN_L, LEN_K, &WIDE_S2, sound);
    program.concat(&[s1, s2])
}

/// The order of the group of cubes mod P. It is prime to 3, so each cube has one cube root that is itself a cube.
const CUBES: u64 = (P - 1) / 3;
/// The inverse of 3 mod that order, so that y^e is a cube root of a cube y.
const CUBE_ROOT: u64 = if CUBES % 3 == 1 { (2 * CUBES + 1) / 3 } else { (CUBES + 1) / 3 };

/// Trit: secret trits. For a source a whose cube y is opened, u = a y^-e is a uniform cube root of unity that y does not
/// show, and (u - u^2)/(w - w^2) reads u = 1, w, w^2 as 0, 1, -1, for w = 7^((P - 1)/3). The trit is linear in a and
/// a^2.
#[derive(Clone, Copy)]
pub struct Trits {
    a: Wires,
    squares: Wires,
    cubes: Wires,
    opened: Opened,
}

impl Trits {
    /// No trits, for a key of the wide distribution.
    pub const NONE: Self =
        Self { a: Wires::NONE, squares: Wires::NONE, cubes: Wires::NONE, opened: Opened::NOWHERE };

    /// First round: opens a^2 under masks whose products with a the engine gave, which gives a^3.
    pub fn new(program: &mut Program, a: Wires, masks: Wires) -> Self {
        let squares = program.products_of(a, a);
        let masked = program.open_masked(squares, masks);
        let products = program.products_of(a, masks);
        let cubes = program.lanes(&[
            Input { wires: a, factor: Factor::opened(Fp::ONE, masked) },
            Input { wires: products, factor: Factor::ONE },
        ]);
        Self { a, squares, cubes, opened: Opened::NOWHERE }
    }

    /// Second round: opens the cubes.
    pub fn open(&mut self, program: &mut Program) {
        self.opened = program.open(self.cubes);
    }

    /// The trits, if each opened value is a cube other than 0.
    pub fn trits(&self, program: &mut Program) -> Result<Wires, Abort> {
        let w = Fp::from_i64(7).pow(CUBES);
        let scale = (w - w * w).inv();
        let (mut first, mut second, mut all) = (Vec::new(), Vec::new(), true);
        for i in 0..self.a.len() {
            let y = program.opened(self.opened.first + i);
            // A cube other than 0 has y^order = 1, and then y^-e = y^(order - e).
            let inverse = y.pow(CUBES - CUBE_ROOT);
            all = all && y.pow(CUBES) == Fp::ONE;
            first.push(inverse);
            second.push(inverse * inverse);
        }
        formed(all)?;
        let (first, second) = (program.store(&first), program.store(&second));
        Ok(program.lanes(&[
            Input { wires: self.a, factor: Factor::stored(scale, first) },
            Input { wires: self.squares, factor: Factor::stored(-scale, second) },
        ]))
    }
}

/// A key of FIPS 204's distribution, s1 and then s2: coefficient i is trit i plus 3 times trit 2,816 + i, which is
/// uniform on [-4, 4].
pub fn fips_key(program: &mut Program, trits: Wires) -> Wires {
    let count = LEN_L + LEN_K;
    program.combine(trits.slice(0, count), Fp::ONE, trits.slice(count, 2 * count), Fp::from_i64(3))
}

mod long;
#[cfg(test)]
mod tests;
