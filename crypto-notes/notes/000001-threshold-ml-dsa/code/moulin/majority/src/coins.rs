//! The hidden coin of the rejection test, as a program on shared bits: the exponential noise E, the mask r, and the
//! one-hot bits of r's cell. The program runs on a party's points alike for plain and for packed sharings.
use moulin_core::dist::{
    CANDIDATE_BITS, CELL_LOG, CELLS, NOISE_BITS, NOISE_PERIOD, NUMBER_BITS, NUMBERS, THRESHOLDS, TOP_BITS,
};
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;

use crate::relations::Relations;

/// The bits of one coin: twelve numbers, the fine noise, and two candidates for the mask.
pub const COIN_BITS: usize = 764;
const NOISE: usize = NUMBERS * NUMBER_BITS;
const MASKS: usize = NOISE + NOISE_BITS;
/// The products of neighbouring bits in one coin, and the first of those that belong to the candidates.
const PAIRS: usize = 320;
const MASK_PAIRS: usize = NUMBERS * NUMBER_BITS / 2;
/// The comparisons of one coin: thirteen thresholds of the noise, and r < P for each candidate.
const TESTS: usize = 15;
/// The values that a candidate leaves: E + r, and the bits of 120 cells.
pub const TIED: usize = 1 + CELLS;
/// The products that one coin opens in each of the six steps before its results.
pub const STEPS: [usize; 6] = [320, 352, 373, 75, 30, 15];

/// A party's plain points, of which the next unused one masks the next product, and the relations so far.
#[derive(Default)]
pub struct Work {
    /// The points of the plain values.
    pub plain: Secret<Vec<Fp>>,
    /// The place of the next mask.
    pub next: usize,
    /// The relations.
    pub relations: Relations,
}

impl Work {
    /// Ends a relation with the linear part v, less the next plain mask.
    pub fn masked(&mut self, v: Fp) {
        self.relations.close(v, self.plain[self.next]);
        self.next += 1;
    }

    /// Opens x y less the next plain mask.
    pub fn times(&mut self, x: Fp, y: Fp) {
        self.relations.product(x, y);
        self.masked(Fp::ZERO);
    }

    /// Opens the product of each two neighbouring bits.
    pub fn pairs(&mut self, bits: &[Fp]) {
        for i in 0..bits.len() / 2 {
            self.times(bits[2 * i + 1], bits[2 * i]);
        }
    }
}

/// The number with these bits, low bit first, where the weights repeat with the period.
pub fn number(bits: &[Fp], period: usize) -> Fp {
    let mut sum = Fp::ZERO;
    for j in 0..bits.len() {
        sum = sum + bits[j] * Fp::from_i64(1 << (j % period));
    }
    sum
}

/// The function f of a digit of two bits, from the bits and their product.
fn on_digit(f: [i64; 4], low: Fp, high: Fp, pair: Fp) -> Fp {
    let (a, b, c) =
        (Fp::from_i64(f[1] - f[0]), Fp::from_i64(f[2] - f[0]), Fp::from_i64(f[0] - f[1] - f[2] + f[3]));
    Fp::from_i64(f[0]) + a * low + b * high + c * pair
}

/// The most digits of a number.
const DIGITS: usize = 23;

/// Comparisons of shared numbers with public constants. Each is a list of segments, top digit first, with the bits
/// "less" and "equal", and each step joins neighbouring segments.
#[derive(Default)]
pub struct Comparisons {
    less: Secret<Vec<Fp>>,
    equal: Secret<Vec<Fp>>,
    lengths: Vec<usize>,
}

impl Comparisons {
    /// Adds [x < k] for the number x with these bits and pair products.
    pub fn push(&mut self, bits: &[Fp], pairs: &[Fp], k: u64) {
        for n in 0..DIGITS {
            let i = pairs.len() - 1 - n.min(pairs.len() - 1);
            let d = (k >> (2 * i) & 3) as i64;
            let (low, high) = (bits[2 * i], bits[2 * i + 1]);
            self.less.push(on_digit(
                [(0 < d) as i64, (1 < d) as i64, (2 < d) as i64, 0],
                low,
                high,
                pairs[i],
            ));
            self.equal.push(on_digit(
                [(d == 0) as i64, (d == 1) as i64, (d == 2) as i64, (d == 3) as i64],
                low,
                high,
                pairs[i],
            ));
        }
        self.lengths.push(pairs.len());
    }

    /// Opens the products of one step. No step reads the bit "equal" of a last segment.
    pub fn open(&self, work: &mut Work) {
        for c in 0..self.lengths.len() {
            for j in 0..self.lengths[c] / 2 {
                let at = DIGITS * c + 2 * j;
                work.times(self.equal[at], self.less[at + 1]);
                if 2 * j + 2 != self.lengths[c] {
                    work.times(self.equal[at], self.equal[at + 1]);
                }
            }
        }
    }

    /// Joins the segments by these products, and gives the count that it took.
    pub fn join(&mut self, products: &[Fp]) -> usize {
        let mut next = 0;
        for c in 0..self.lengths.len() {
            let (n, at) = (self.lengths[c], DIGITS * c);
            for j in 0..n / 2 {
                let last = 2 * j + 2 == n;
                self.less[at + j] = self.less[at + 2 * j] + products[next];
                self.equal[at + j] = if last { Fp::ZERO } else { products[next + 1] };
                next += if last { 1 } else { 2 };
            }
            if n % 2 == 1 {
                (self.less[at + n / 2], self.equal[at + n / 2]) =
                    (self.less[at + n - 1], self.equal[at + n - 1]);
            }
            let left = n - n / 2;
            self.lengths[c] = left;
        }
        next
    }

    /// The bits "less" and "equal" of segment j of comparison c. After the last step, segment 0 holds the result.
    pub fn segment(&self, c: usize, j: usize) -> [Fp; 2] {
        [self.less[DIGITS * c + j], self.equal[DIGITS * c + j]]
    }
}

/// The sets of seven bits.
const SETS: usize = 1 << TOP_BITS;

/// Turns the products of all sets of seven bits into the bits [the seven bits read j], by inclusion and exclusion.
fn one_hot(values: &mut [Fp]) {
    for n in 0..TOP_BITS * SETS {
        let (bit, set) = (1 << (n / SETS), n % SETS);
        if set & bit == 0 {
            values[set] = values[set] - values[set | bit];
        }
    }
}

/// Each nonempty subset of a with each nonempty subset of b.
fn subsets(a: usize, b: usize, out: &mut Vec<[usize; 2]>) {
    for x in 1..a + 1 {
        for y in 1..if x & a == x { b + 1 } else { 1 } {
            if y & b == y {
                out.push([x, y]);
            }
        }
    }
}

/// The sets of top bits whose products this step multiplies. Two steps give the products of all sets of seven bits.
fn joins(step: usize) -> Vec<[usize; 2]> {
    let mut out = Vec::new();
    if step == 1 {
        subsets(96, 24, &mut out);
        subsets(6, 1, &mut out);
    } else if step == 2 {
        subsets(120, 7, &mut out);
    }
    out
}

/// The coins of a batch.
#[derive(Default)]
pub struct Coins {
    bits: Secret<Vec<Fp>>,
    /// The thresholds of the noise, which follow the variance of the nonce.
    bounds: [u64; THRESHOLDS.len()],
    tests: Comparisons,
    /// For each candidate, the product of each set of its seven top bits.
    sets: Secret<Vec<Fp>>,
}

impl Coins {
    /// The coins on these shared bits, 764 for each.
    pub fn new(bits: Secret<Vec<Fp>>) -> Self {
        let mut bounds = [0; THRESHOLDS.len()];
        for u in 0..bounds.len() {
            bounds[u] = THRESHOLDS[u].1;
        }
        Self::under(bits, bounds)
    }

    /// The same with the thresholds for a nonce of another variance.
    pub fn under(bits: Secret<Vec<Fp>>, bounds: [u64; THRESHOLDS.len()]) -> Self {
        Self { bits, bounds, tests: Comparisons::default(), sets: Secret::new(Vec::new()) }
    }

    /// The bits of candidate k, two for each coin.
    fn candidate(&self, k: usize) -> &[Fp] {
        let at = COIN_BITS * (k / 2) + MASKS + CANDIDATE_BITS * (k % 2);
        &self.bits[at..at + CANDIDATE_BITS]
    }

    /// Opens the products of step 0 to 5.
    pub fn open(&self, step: usize, work: &mut Work) {
        for i in 0..if step == 0 { self.bits.len() / COIN_BITS } else { 0 } {
            work.pairs(&self.bits[COIN_BITS * i..COIN_BITS * i + NOISE]);
            work.pairs(&self.bits[COIN_BITS * i + MASKS..COIN_BITS * (i + 1)]);
        }
        self.tests.open(work);
        let joins = joins(step);
        for k in 0..self.sets.len() / SETS {
            for j in 0..joins.len() {
                work.times(self.sets[SETS * k + joins[j][0]], self.sets[SETS * k + joins[j][1]]);
            }
        }
    }

    /// The comparisons of coin i and the first products of top bits, from its pair products.
    fn start(&mut self, i: usize, pairs: &[Fp]) {
        for u in 0..THRESHOLDS.len() {
            let (n, bound) = (THRESHOLDS[u].0, self.bounds[u]);
            let bits = &self.bits[COIN_BITS * i + NUMBER_BITS * n..COIN_BITS * i + NUMBER_BITS * (n + 1)];
            self.tests.push(bits, &pairs[DIGITS * n..DIGITS * (n + 1)], bound);
        }
        for c in 0..2 {
            let (at, pairs) = (
                COIN_BITS * i + MASKS + CANDIDATE_BITS * c,
                &pairs[MASK_PAIRS + 22 * c..MASK_PAIRS + 22 * (c + 1)],
            );
            self.tests.push(&self.bits[at..at + CANDIDATE_BITS], pairs, P);
            let mut sets = Secret::new([Fp::ZERO; SETS]);
            for bit in 0..TOP_BITS {
                sets[1 << bit] = self.bits[at + CELL_LOG as usize + bit];
            }
            (sets[0], sets[6], sets[24], sets[96]) = (Fp::ONE, pairs[19], pairs[20], pairs[21]);
            self.sets.extend_from_slice(&sets[..]);
        }
    }

    /// Takes the products of a step.
    pub fn land(&mut self, step: usize, products: &[Fp]) {
        for i in 0..if step == 0 { products.len() / PAIRS } else { 0 } {
            self.start(i, &products[PAIRS * i..PAIRS * (i + 1)]);
        }
        if step > 0 {
            let (first, joins) = (self.tests.join(products), joins(step));
            for n in 0..products.len() - first {
                let (k, [x, y]) = (n / joins.len(), joins[n % joins.len()]);
                self.sets[SETS * k + (x | y)] = products[first + n];
            }
        }
    }

    /// The bit [r < P] of candidate k.
    pub fn in_range(&self, k: usize) -> Fp {
        self.tests.segment(TESTS * (k / 2) + THRESHOLDS.len() + k % 2, 0)[0]
    }

    /// E + r and the one-hot bits of r's cell, for candidate k.
    pub fn tied(&self, k: usize) -> Secret<Vec<Fp>> {
        let at = COIN_BITS * (k / 2);
        let mut sum = number(&self.bits[at + NOISE..at + MASKS], NOISE_PERIOD)
            + number(self.candidate(k), CANDIDATE_BITS);
        for u in 0..THRESHOLDS.len() {
            sum = sum + Fp::from_i64(1 << THRESHOLDS[u].2) * self.tests.segment(TESTS * (k / 2) + u, 0)[0];
        }
        let (mut hot, mut out) =
            (Secret::new(self.sets[SETS * k..SETS * (k + 1)].to_vec()), Secret::new(Vec::new()));
        one_hot(&mut hot);
        out.push(sum);
        out.extend_from_slice(&hot[..CELLS]);
        out
    }
}

/// The first place from a to b that holds 1, or b.
pub fn first_one(bits: &[Fp], a: usize, b: usize) -> usize {
    let mut first = b;
    for back in 0..b - a {
        if bits[b - 1 - back] == Fp::ONE {
            first = b - 1 - back;
        }
    }
    first
}

/// Whether each opened value is 0 or 1.
pub fn are_bits(values: &[Fp]) -> bool {
    let mut bits = true;
    for i in 0..values.len() {
        bits = bits && (values[i] == Fp::ZERO || values[i] == Fp::ONE);
    }
    bits
}
