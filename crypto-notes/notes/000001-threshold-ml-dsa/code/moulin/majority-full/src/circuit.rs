//! Gadgets that build the preprocessing circuit on a program: signs and bits from revealed squares,
//! comparisons with public bounds in rounds (Less in section 3 of specs/moulin-majority.md), the nonces of a block
//! (section 4.1 of the signing layer), an attempt's noise E with its mask candidates and cell bits (section
//! 5), and the key's coefficients.
//!
//! Each step that reveals values schedules them on the program's next round, in that round's fixed order, and
//! returns wires that wait for that round. Each product but those of `nonces` takes the next working mask.
use core::ops::Range;

use crate::dist::{
    BITS, CANDIDATE_BITS, CANDIDATES, CELL_LOG, CELLS, M, NOISE_BITS, NOISE_PERIOD, NUMBER_BITS, NUMBERS,
    SIGNS, THRESHOLDS, TOP_BITS, V,
};
use crate::field::{Fp, P};
use crate::params::KEY_TRITS;
use crate::program::{By, HALF, Kept, Mapping, Program, Term, Wire, Wires};
use crate::{End, Test, check};

pub mod hot;
use hot::SETS;

/// The test that each revealed bit `[r < P]` is 0 or 1. Key generation also fails it on a cube of 0.
pub(crate) fn check_bits(holds: bool) -> Result<(), End> {
    check(Test::SquareOrBit, holds)
}

/// Whether each value is 0 or 1.
pub(crate) fn are_bits(values: &[Fp]) -> bool {
    for i in 0..values.len() {
        if values[i] != Fp::ZERO && values[i] != Fp::ONE {
            return false;
        }
    }
    true
}

/// The sources `a` of signs whose squares round 3 revealed, with 1/s for each, which the program keeps. A
/// sign is a/s for the root s of a^2 below P/2, and its bit is (1 + a/s)/2.
pub struct Signs {
    a: Wires,
    inverses: Kept,
}

impl Signs {
    pub fn new(program: &Program, a: Wires) -> Self {
        Self { a, inverses: program.roots(a) }
    }

    pub fn len(&self) -> usize {
        self.a.len()
    }

    /// The bits (1 + a/s)/2.
    pub fn bits(&self, program: &mut Program) -> Wires {
        let one = Wires::repeat(program.one(), self.len());
        program.lanes(&[(one, By::number(HALF)), self.term(HALF)])
    }

    /// One input of a lane-by-lane sum: factor times each sign.
    pub fn term(&self, factor: Fp) -> (Wires, By) {
        (self.a, By::kept(factor, self.inverses))
    }
}

/// The products b_(2i + 1) b_(2i) of a number's bits, for rising i. They wait for the next round.
pub fn pairs(program: &mut Program, bits: Wires) -> Wires {
    program.times(bits.slice(1..bits.len()).every(2), bits.every(2))
}

/// A wire that is not made. An Option would leave unused bytes in the vectors and structures that hold it,
/// where they could pick up what a secret step left on the stack.
const MISSING: Wire = Wire(u32::MAX);

fn made(wire: Wire) -> Wire {
    assert!(wire.0 != MISSING.0, "a step reads only wires that are made");
    wire
}

/// `[2h + l = x]` as its coefficients on 1, h, l and h l.
const fn digit(x: u64) -> [i64; 4] {
    match x {
        3 => [0, 0, 0, 1],
        2 => [0, 1, 0, -1],
        1 => [0, 0, 1, -1],
        _ => [1, -1, -1, 1],
    }
}

/// `[2h + l < x]` in the same form, which is the sum of the digits below x.
const fn below(x: u64) -> [i64; 4] {
    match x {
        3 => [1, 0, 0, -1],
        2 => [1, -1, 0, 0],
        1 => [1, -1, -1, 1],
        _ => [0, 0, 0, 0],
    }
}

/// A new wire for the sum of four wires with these coefficients.
fn form(program: &mut Program, wires: &[Wire; 4], by: &[i64; 4]) -> Wire {
    program.sum(&[
        Term(wires[0], Fp::from_i64(by[0])),
        Term(wires[1], Fp::from_i64(by[1])),
        Term(wires[2], Fp::from_i64(by[2])),
        Term(wires[3], Fp::from_i64(by[3])),
    ])
}

/// The rounds that reduce a list of this many segments to one.
fn halvings(segments: usize) -> usize {
    let (mut left, mut count) = (segments, 0);
    while left > 1 {
        left -= left / 2;
        count += 1;
    }
    count
}

/// Appends the factors of one round's products on a list.
fn factors(list: &[(Wire, Wire)], xs: &mut Vec<Wire>, ys: &mut Vec<Wire>) {
    let n = list.len();
    for j in 0..n / 2 {
        let ((_, eq), (lt, eq2)) = (list[2 * j], list[2 * j + 1]);
        xs.push(made(eq));
        ys.push(lt);
        if 2 * j + 2 != n {
            xs.push(eq);
            ys.push(made(eq2));
        }
    }
}

/// The list after one round whose products start at place `first`, and the place after them.
fn joined(
    program: &mut Program,
    list: &[(Wire, Wire)],
    products: Wires,
    first: usize,
) -> (Vec<(Wire, Wire)>, usize) {
    let (n, mut next) = (list.len(), first);
    let mut out = Vec::with_capacity(n - n / 2);
    for j in 0..n / 2 {
        let eq_lt = program.at(products, next);
        let mut eq_eq = MISSING;
        next += 1;
        if 2 * j + 2 != n {
            eq_eq = program.at(products, next);
            next += 1;
        }
        out.push((program.sum(&[Term(list[2 * j].0, Fp::ONE), Term(eq_lt, Fp::ONE)]), eq_eq));
    }
    if n % 2 == 1 {
        out.push(list[n - 1]);
    }
    (out, next)
}

/// Comparisons `less(b, k)` of numbers held as bits with public constants (Less in section 3 of
/// specs/moulin-majority.md), made in rounds in lockstep. A round makes the products of each comparison in turn, in
/// the order pushed, by j, with eq lt' before eq eq'.
#[derive(Default)]
pub struct Comparisons {
    /// Each comparison's segments (lt, eq). The eq of a list's last segment is never read and may be missing.
    lists: Vec<Vec<(Wire, Wire)>>,
}

impl Comparisons {
    /// Pushes `less(b, k)` on a number of 2g bits and its g pairs, which have been received, and returns the
    /// comparison's number.
    pub fn push(&mut self, program: &mut Program, bits: Wires, pairs: Wires, k: u64) -> usize {
        let g = pairs.len();
        assert!(
            bits.len() == 2 * g && g < 32 && k < 1 << (2 * g),
            "a number of 2g bits is compared with k below 4^g"
        );
        let one = program.one();
        let mut list = Vec::with_capacity(g);
        for n in 0..g {
            let i = g - 1 - n;
            let wires = [one, program.at(bits, 2 * i + 1), program.at(bits, 2 * i), program.at(pairs, i)];
            let d = k >> (2 * i) & 3;
            let lt = form(program, &wires, &below(d));
            let eq = form(program, &wires, &digit(d));
            list.push((lt, eq));
        }
        self.lists.push(list);
        self.lists.len() - 1
    }

    /// The rounds left, which the longest list sets.
    pub fn levels(&self) -> usize {
        let mut most = 0;
        for c in 0..self.lists.len() {
            let levels = halvings(self.lists[c].len());
            if levels > most {
                most = levels;
            }
        }
        most
    }

    /// One round of all comparisons.
    pub fn level(&mut self, program: &mut Program) {
        let (mut xs, mut ys) = (Vec::new(), Vec::new());
        for c in 0..self.lists.len() {
            factors(&self.lists[c], &mut xs, &mut ys);
        }
        if xs.is_empty() {
            return;
        }
        let (xs, ys) = (program.list(&xs), program.list(&ys));
        let products = program.times(xs, ys);
        let (mut lists, mut next) = (Vec::with_capacity(self.lists.len()), 0);
        for c in 0..self.lists.len() {
            let (list, after) = joined(program, &self.lists[c], products, next);
            lists.push(list);
            next = after;
        }
        self.lists = lists;
    }

    /// The segments (lt, eq) that a comparison has left. The eq of the last one must not be read.
    pub fn segments(&self, comparison: usize) -> &[(Wire, Wire)] {
        &self.lists[comparison]
    }

    /// The result `less(b, k)` of a comparison, once its last round has been received.
    pub fn result(&self, comparison: usize) -> Wire {
        let list = &self.lists[comparison];
        assert!(list.len() == 1, "a comparison gives its result after its last level");
        list[0].0
    }
}

/// A block of four nonces (section 4.1 of the signing layer): nx = sg (H ly) for its 11,264 coordinates, with
/// ly = la + lb lc and H the Hadamard mix.
pub struct Block {
    sg: Wires,
    /// la, lb and lc.
    sums: [Wires; 3],
    /// lb lc, which stays empty until round 4 schedules it.
    product: Wires,
}

/// Half of x mod P.
fn half(x: i64) -> Fp {
    Fp::from_i64(x) * HALF
}

/// Half of the sum of the weights times the signs of the first runs.
fn weighed(program: &mut Program, runs: &[Wires; SIGNS + BITS + 1], weights: &[i64; SIGNS]) -> Wires {
    let mut inputs = Vec::with_capacity(SIGNS);
    for i in 0..SIGNS {
        inputs.push(Signs::new(program, runs[i]).term(half(weights[i])));
    }
    program.lanes(&inputs)
}

/// The sum of seven bits (1 + e)/2, which is 7/2 plus half of the sum of their signs.
fn counted(program: &mut Program, runs: &[Wires; SIGNS + BITS + 1]) -> Wires {
    let mut inputs = Vec::with_capacity(BITS + 1);
    inputs.push((Wires::repeat(program.one(), runs[SIGNS + BITS].len()), By::number(half(BITS as i64))));
    for i in SIGNS..SIGNS + BITS {
        inputs.push(Signs::new(program, runs[i]).term(HALF));
    }
    program.lanes(&inputs)
}

impl Block {
    /// la, lb, lc and sg from the sources of the block's 22 runs of signs: e_0 to e_13, the seven bits, and
    /// sg.
    pub fn new(program: &mut Program, runs: [Wires; SIGNS + BITS + 1]) -> Self {
        let la = weighed(program, &runs, &M);
        let lb = weighed(program, &runs, &V);
        let lc = counted(program, &runs);
        let sg = Signs::new(program, runs[SIGNS + BITS]).term(Fp::ONE);
        Self { sg: program.lanes(&[sg]), sums: [la, lb, lc], product: Wires::dealt(0..0) }
    }

    /// Round 4: schedules lb lc, which waits for this round.
    pub fn lb_lc(&mut self, program: &mut Program) {
        self.product = program.times(self.sums[1], self.sums[2]);
    }

    /// Round 5: reveals sg (H ly) less these masks, one for each coordinate. Returns the places of the
    /// revealed values and nx, which waits for this round. Attempt t of the block takes the 2,816 coordinates
    /// from 2,816 t on.
    pub fn nonces(&self, program: &mut Program, masks: Wires) -> (Range<usize>, Wires) {
        assert!(!self.product.is_empty(), "lb lc comes in round 4");
        let ly = program.combine(self.sums[0], Fp::ONE, self.product, Fp::ONE);
        let mixed = program.map(ly, Mapping::Mixer);
        let revealed = program.reveal_less([self.sg, mixed], None, masks);
        let nx = program.unmasked(masks, &revealed);
        (revealed, nx)
    }
}

/// The rows of the thresholds.
const ROWS: usize = 13;
const _: () = assert!(ROWS == THRESHOLDS.len());

/// An attempt's noise E from its numbers and bits, and its mask candidates, each with the products of its top
/// bits (section 5 of the signing layer).
pub struct Coin {
    numbers: [Wires; NUMBERS],
    noise: Wires,
    candidates: [Wires; CANDIDATES],
    /// The pairs of each number, then of each candidate.
    pairs: Vec<Wires>,
    comparisons: Comparisons,
    /// For each candidate, the product of each set of its seven top bits, indexed by the set as a number.
    sets: [[Wire; SETS]; CANDIDATES],
    /// The place of the revealed bits `[r < P]`, and usize::MAX until round 10 of a plain batch (round 11 of
    /// a packed batch).
    bounds: usize,
}

/// The nonempty subsets of a set, rising.
fn subsets(set: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for x in 1..set + 1 {
        if x & set == x {
            out.push(x);
        }
    }
    out
}

/// Appends the pairs of sets that a join multiplies: each nonempty subset of left with each one of right.
fn join(left: usize, right: usize, out: &mut Vec<(usize, usize)>) {
    let (xs, ys) = (subsets(left), subsets(right));
    for i in 0..xs.len() {
        beside(xs[i], &ys, out);
    }
}

fn beside(x: usize, ys: &[usize], out: &mut Vec<(usize, usize)>) {
    for j in 0..ys.len() {
        out.push((x, ys[j]));
    }
}

/// The pairs of sets joined after this comparison round.
fn stage(level: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    if level == 1 {
        join(96, 24, &mut out);
        join(6, 1, &mut out);
    } else {
        assert!(level == 2, "joins follow levels 1 and 2");
        join(120, 7, &mut out);
    }
    out
}

/// The products of a candidate's top bits that need no join: each bit alone, and its pairs 19, 20 and 21,
/// which are the products of its bits 38 and 39, 40 and 41, and 42 and 43.
fn first_sets(program: &Program, bits: Wires, pairs: Wires, sets: &mut [Wire; SETS]) {
    for bit in 0..TOP_BITS {
        sets[1 << bit] = program.at(bits, CELL_LOG as usize + bit);
    }
    sets[6] = program.at(pairs, 19);
    sets[24] = program.at(pairs, 20);
    sets[96] = program.at(pairs, 21);
}

/// Appends the factors of a stage of joins on one candidate.
fn join_factors(sets: &[Wire; SETS], stage: &[(usize, usize)], xs: &mut Vec<Wire>, ys: &mut Vec<Wire>) {
    for i in 0..stage.len() {
        let (x, y) = stage[i];
        xs.push(made(sets[x]));
        ys.push(made(sets[y]));
    }
}

/// Stores the products of a stage of joins on one candidate, which start at place `first`.
fn join_products(
    program: &Program,
    products: Wires,
    first: usize,
    stage: &[(usize, usize)],
    sets: &mut [Wire; SETS],
) {
    for i in 0..stage.len() {
        let (x, y) = stage[i];
        sets[x | y] = program.at(products, first + i);
    }
}

/// C parts of this width, from place `first` of a vector on.
fn parts<const C: usize>(wires: Wires, first: usize, width: usize) -> [Wires; C] {
    let mut out = [wires; C];
    for i in 0..C {
        out[i] = wires.slice(first + width * i..first + width * (i + 1));
    }
    out
}

/// 2^e mod P.
fn power(e: usize) -> Fp {
    Fp::from_i64(1 << e)
}

/// Appends the terms 2^(j mod period) times bit j.
fn add_bits(program: &Program, bits: Wires, count: usize, period: usize, terms: &mut Vec<Term>) {
    for j in 0..count {
        terms.push(Term(program.at(bits, j), power(j % period)));
    }
}

/// The first place that holds 1.
fn first_one(values: &[Fp]) -> Option<usize> {
    for i in 0..values.len() {
        if values[i] == Fp::ONE {
            return Some(i);
        }
    }
    None
}

impl Coin {
    /// The attempt's bits, from the sources of each number's 46 bits, of the 124 bits of V_0 to V_3 and of
    /// each candidate's 44 bits.
    pub fn new(program: &mut Program, a: Wires) -> Self {
        let bits = Signs::new(program, a).bits(program);
        Self::of_bits(bits)
    }

    /// The same from bits already formed, in the order of `new`. A packed batch forms the bits by revealed
    /// products.
    pub fn of_bits(bits: Wires) -> Self {
        let (noise, candidates) = (NUMBERS * NUMBER_BITS, NUMBERS * NUMBER_BITS + NOISE_BITS);
        Self {
            numbers: parts(bits, 0, NUMBER_BITS),
            noise: bits.slice(noise..candidates),
            candidates: parts(bits, candidates, CANDIDATE_BITS),
            pairs: Vec::new(),
            comparisons: Comparisons::default(),
            sets: [[MISSING; SETS]; CANDIDATES],
            bounds: usize::MAX,
        }
    }

    /// The bits of U_0 to U_11, and then those of the two candidates.
    fn number(&self, i: usize) -> Wires {
        if i < NUMBERS { self.numbers[i] } else { self.candidates[i - NUMBERS] }
    }

    /// Round 4: the pairs of U_0 to U_11, then of the two candidates, i rising in each.
    pub fn pairs(&mut self, program: &mut Program) {
        let (mut high, mut low) = (Vec::new(), Vec::new());
        for i in 0..NUMBERS + CANDIDATES {
            let bits = self.number(i);
            high.push(bits.slice(1..bits.len()).every(2));
            low.push(bits.every(2));
        }
        let (high, low) = (program.concat(&high), program.concat(&low));
        let products = program.times(high, low);
        let mut at = 0;
        for i in 0..NUMBERS + CANDIDATES {
            let count = self.number(i).len() / 2;
            self.pairs.push(products.slice(at..at + count));
            at += count;
        }
    }

    /// Pushes the attempt's comparisons: those of the noise E, one for each threshold row, and then each
    /// candidate's `less(r, P)`.
    fn compare(&mut self, program: &mut Program) {
        let rows = &THRESHOLDS;
        for row in 0..ROWS {
            let (i, th, _) = rows[row];
            self.comparisons.push(program, self.numbers[i], self.pairs[i], th);
        }
        for c in 0..CANDIDATES {
            self.comparisons.push(program, self.candidates[c], self.pairs[NUMBERS + c], P);
        }
    }

    /// Round r (1 to 5) of the attempt's comparisons.
    pub fn level(&mut self, program: &mut Program, r: usize) {
        if r == 1 {
            self.compare(program);
        }
        self.comparisons.level(program);
    }

    /// The joins of the candidates' top bits that lead to the cell bits, candidate by candidate. After
    /// comparison round 1 each candidate makes join(96, 24) and then join(6, 1), and after round 2 join(120,
    /// 7). Comparison rounds 1 and 2 are rounds 5 and 6 of a plain batch, and a packed batch runs each one
    /// round later.
    pub fn joins(&mut self, program: &mut Program, level: usize) {
        let stage = stage(level);
        if level == 1 {
            for c in 0..CANDIDATES {
                first_sets(program, self.candidates[c], self.pairs[NUMBERS + c], &mut self.sets[c]);
            }
        }
        let (mut xs, mut ys) = (Vec::new(), Vec::new());
        for c in 0..CANDIDATES {
            join_factors(&self.sets[c], &stage, &mut xs, &mut ys);
        }
        let (xs, ys) = (program.list(&xs), program.list(&ys));
        let products = program.times(xs, ys);
        for c in 0..CANDIDATES {
            join_products(program, products, stage.len() * c, &stage, &mut self.sets[c]);
        }
    }

    /// Round 10 of a plain batch (11 of a packed batch): reveals each candidate's bit `[r < P]` as it is.
    pub fn bounds(&mut self, program: &mut Program) {
        let mut results = Vec::with_capacity(CANDIDATES);
        for c in 0..CANDIDATES {
            results.push(self.comparisons.result(ROWS + c));
        }
        let results = program.list(&results);
        self.bounds = program.reveal(results).start;
    }

    /// Once round 10 of a plain batch has been received: runs Test::SquareOrBit on the revealed bits `[r <
    /// P]` and returns the first good candidate, or None if the attempt is void. A packed batch reads its
    /// bits slot by slot through `good_in` instead.
    pub fn good(&self, program: &Program) -> Result<Option<usize>, End> {
        assert!(self.bounds != usize::MAX, "the bounds come in round 10");
        let revealed = program.revealed(self.bounds..self.bounds + CANDIDATES);
        Self::good_in(revealed)
    }

    /// The place of the revealed bits among the program's revealed values, and usize::MAX until their round
    /// (10 of a plain batch, 11 of a packed batch).
    pub fn revealed_at(&self) -> usize {
        self.bounds
    }

    /// Runs Test::SquareOrBit on an attempt's revealed bits `[r < P]`, one for each candidate, and returns
    /// the first good candidate, or None if the attempt is void. A packed batch calls it slot by slot.
    pub fn good_in(revealed: &[Fp]) -> Result<Option<usize>, End> {
        check_bits(are_bits(revealed))?;
        Ok(first_one(revealed))
    }

    /// E + r, with this candidate's r.
    pub fn gn_gr(&self, program: &mut Program, candidate: usize) -> Wire {
        let (rows, mut terms) = (&THRESHOLDS, Vec::with_capacity(ROWS + NOISE_BITS + CANDIDATE_BITS));
        for row in 0..ROWS {
            terms.push(Term(self.comparisons.result(row), power(rows[row].2 as usize)));
        }
        add_bits(program, self.noise, NOISE_BITS, NOISE_PERIOD, &mut terms);
        add_bits(program, self.candidates[candidate], CANDIDATE_BITS, CANDIDATE_BITS, &mut terms);
        program.sum(&terms)
    }

    /// The cell bits `floor(r / 2^37) = j` for j < 120 of this candidate, once its joins have been received.
    pub fn hot(&self, program: &mut Program, candidate: usize) -> Wires {
        let mut sets = Vec::with_capacity(SETS);
        sets.push(program.one());
        for set in 1..SETS {
            sets.push(made(self.sets[candidate][set]));
        }
        let sets = program.list(&sets);
        program.map(sets, Mapping::OneHot).slice(0..CELLS)
    }
}

/// The exponent that takes a nonzero y to the inverse of y^e, where 3 e = 1 + 2 (P - 1)/3. For a cube y, y^e is the
/// cube root that all parties take.
const OVER_ROOT: u64 = P - 1 - 3_661_460_056_747;
/// 1/(w - w^2) for the cube root of unity w = 15,615,747,618,011.
pub(crate) const OVER_GAP: Fp = Fp::from_i64(573_881_758_233);

/// The inverse cube roots of every second revealed cube from place `first` on, and their squares.
fn over_roots(cubes: &[Fp], first: usize) -> (Vec<Fp>, Vec<Fp>) {
    let (mut once, mut twice) = (Vec::with_capacity(cubes.len() / 2), Vec::with_capacity(cubes.len() / 2));
    for i in 0..cubes.len() / 2 {
        let over = cubes[2 * i + first].pow(OVER_ROOT);
        once.push(over);
        twice.push(over * over);
    }
    (once, twice)
}

/// The key vector s, s1 and then s2 (2,816 values), from sources a with their squares and their revealed cubes,
/// none of which is 0. With u = a over the cube root, (u - u^2)/(w - w^2) is a uniform trit t, and coefficient i is
/// 3 t_(2i) + t_(2i + 1), uniform on -4 to 4.
pub fn key_of(program: &mut Program, a: Wires, squares: Wires, cubes: &[Fp]) -> Wires {
    assert!(a.len() == KEY_TRITS && cubes.len() == KEY_TRITS, "a key takes 5,632 trits");
    let ((high, high2), (low, low2)) = (over_roots(cubes, 0), over_roots(cubes, 1));
    let (high, high2) = (program.keep(&high), program.keep(&high2));
    let (low, low2) = (program.keep(&low), program.keep(&low2));
    let thrice = Fp::from_i64(3) * OVER_GAP;
    program.lanes(&[
        (a.every(2), By::kept(thrice, high)),
        (squares.every(2), By::kept(-thrice, high2)),
        (a.slice(1..KEY_TRITS).every(2), By::kept(OVER_GAP, low)),
        (squares.slice(1..KEY_TRITS).every(2), By::kept(-OVER_GAP, low2)),
    ])
}
