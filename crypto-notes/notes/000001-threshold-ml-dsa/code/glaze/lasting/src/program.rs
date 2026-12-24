//! The coin on squares with no cross, and its last opening under a plain slot. The same steps run on shares and, for
//! the late check, on the forms of one coin.
//!
//! A coin is a list of cells. The first cells are its atoms: sources, masks, u, the constant 1 and the squares of the
//! masks. The others hold what the program forms. On shares a cell is one value, on forms it holds the factor of each
//! atom, and at the coordinator it is empty. A set of bits is written as a number, with the digit e for bit e.
use crate::claims::{LANES, weight};
use crate::error::{Abort, check};
use crate::layout::Layout;
use glaze::params::UNITS_PER_LN2;
use glaze::tables::COMB;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::program::HALF;

/// The comb of 64 points, in score units.
#[rustfmt::skip]
const COMB_64: [u64; 64] = [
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
/// The products of three and four high bits, each with its two factors.
const JOINS: [[usize; 3]; 5] = [[7, 4, 3], [11, 8, 3], [13, 8, 5], [14, 8, 6], [15, 5, 10]];
/// The pairs of bits, rising. The first three lie among three bits.
const PAIRS: [usize; 6] = [3, 5, 6, 9, 10, 12];
/// The formed cells, counted from the first one after the atoms: the entries of both halves, the products of low and
/// of high bits by set, and the join with the seven terms.
const LOW: usize = 23;
const HIGH: usize = LOW + 8;
const TERMS: usize = HIGH + 16;
const FORMED: usize = TERMS + 8;

/// For tests: the comb whose index has this many bits.
#[cfg(feature = "lab")]
pub fn comb(index: usize) -> &'static [u64] {
    if index == 6 { &COMB_64 } else { &COMB }
}

/// The forms of the comb whose index has this many bits.
fn forms_of(index: usize) -> Vec<[Vec<Fp>; 2]> {
    if index == 6 { forms(&COMB_64) } else { forms(&COMB) }
}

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

/// The coefficients of U, the value of the upper half, and of its square on the entries of this half.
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

/// A sum of formed cells with public factors.
type Sum = Vec<(usize, Fp)>;

/// Times(x, y; x2, y2): the sum x + y, the sum x2 + y2, and the cell of the result.
struct Times {
    sum: Sum,
    squares: Sum,
    target: usize,
}

fn and(x: usize, y: usize, target: usize) -> Times {
    Times { sum: vec![(x, Fp::ONE), (y, Fp::ONE)], squares: vec![(x, Fp::ONE), (y, Fp::ONE)], target }
}

/// The cell x, and the cells from first on with these factors.
fn with(x: usize, first: usize, factors: &[Fp]) -> Sum {
    let mut out = vec![(x, Fp::ONE)];
    for i in 0..factors.len() {
        out.push((first + i, factors[i]));
    }
    out
}

/// The products of a round, from 1, in both halves, and their join.
fn halves(chain: usize, tree: bool, far: u64, round: usize, out: &mut Vec<Times>) {
    let (half, d) = (chain.div_ceil(2), round - 1);
    for h in 0..2 {
        let (from, len) = if h == 0 { (0, half) } else { (half, chain - half) };
        for i in 1..len {
            if tree && i >> d & 1 == 1 {
                out.push(and(from + (i >> d << d) - 1, from + i, from + i));
            }
            if !tree && i == round {
                out.push(and(from + i - 1, from + i, from + i));
            }
        }
    }
    if round == join_round(chain, tree) {
        let c = upper(chain, far);
        out.push(Times {
            sum: with(half - 1, half, &c[0]),
            squares: with(half - 1, half, &c[1]),
            target: TERMS,
        });
    }
}

fn join_round(chain: usize, tree: bool) -> usize {
    let half = chain.div_ceil(2);
    if tree { (half - 1).ilog2() as usize + 2 } else { half }
}

/// The product of the two bits of a pair, among the cells from first on.
fn pair(first: usize, set: usize) -> Times {
    and(first + (set & (set - 1)), first + (1 << set.trailing_zeros()), first + set)
}

/// The products of a round in the comb.
fn points(index: usize, round: usize, out: &mut Vec<Times>) {
    let wide = index - 6;
    if round == 1 {
        for p in 0..3 {
            out.push(pair(LOW, PAIRS[p]));
        }
        for p in 0..3 + 3 * wide {
            out.push(pair(HIGH, PAIRS[p]));
        }
    }
    if round == 2 {
        out.push(and(LOW + 3, LOW + 4, LOW + 7));
        for j in 0..1 + 4 * wide {
            out.push(and(HIGH + JOINS[j][1], HIGH + JOINS[j][2], HIGH + JOINS[j][0]));
        }
    }
    if round == 3 {
        let c = forms_of(index);
        for set in 1..8 {
            let (sum, squares) = (with(LOW + set, HIGH, &c[set][0]), with(LOW + set, HIGH, &c[set][1]));
            out.push(Times { sum, squares, target: TERMS + set });
        }
    }
}

/// The products by round.
fn rounds(chain: usize, index: usize, tree: bool, far: u64) -> Vec<Vec<Times>> {
    let (join, mut out) = (join_round(chain, tree), Vec::new());
    for round in 1..if join > 3 { join + 1 } else { 4 } {
        let mut now = Vec::new();
        halves(chain, tree, far, round, &mut now);
        points(index, round, &mut now);
        out.push(now);
    }
    out
}

/// The count of masks that each round takes from a coin.
pub(crate) fn asked(chain: usize, index: usize, tree: bool) -> Vec<usize> {
    let (all, mut out) = (rounds(chain, index, tree, 0), Vec::new());
    for r in 0..all.len() {
        out.push(all[r].len());
    }
    out
}

/// The steps of a coin, which all coins of a pool share.
struct Tape {
    chain: usize,
    sources: usize,
    masks: usize,
    rounds: Vec<Vec<Times>>,
    /// E.
    end: Sum,
}

impl Tape {
    fn new(layout: &Layout, far: u64) -> Tape {
        let mut end = with(TERMS, HIGH, &forms_of(layout.index)[0][0]);
        for i in 0..layout.chain.div_ceil(2) {
            end.push((i, Fp::from_i64(UNITS_PER_LN2 as i64)));
        }
        for set in 1..8 {
            end.push((TERMS + set, Fp::ONE));
        }
        let rounds = rounds(layout.chain, layout.index, layout.tree, far);
        Tape { chain: layout.chain, sources: layout.sources(), masks: layout.masks(), rounds, end }
    }

    fn plain(&self) -> usize {
        self.sources + self.masks
    }

    fn one(&self) -> usize {
        self.plain() + 1
    }

    fn atoms(&self) -> usize {
        self.one() + 1 + self.masks
    }

    /// Adds c times a cell to out, whose length is the width of a cell.
    fn add(cells: &[Fp], cell: usize, c: Fp, out: &mut [Fp]) {
        for i in 0..out.len() {
            out[i] = out[i] + c * cells[cell * out.len() + i];
        }
    }

    fn add_sum(&self, cells: &[Fp], sum: &Sum, c: Fp, out: &mut [Fp]) {
        for j in 0..sum.len() {
            Tape::add(cells, self.atoms() + sum[j].0, c * sum[j].1, out);
        }
    }

    fn put(&self, cells: &mut [Fp], formed: usize, value: &[Fp]) {
        let at = (self.atoms() + formed) * value.len();
        cells[at..at + value.len()].copy_from_slice(value);
    }

    /// The bits, from the inverses of the roots of the opened squares.
    fn start(&self, cells: &mut [Fp], width: usize, inverses: &[Fp]) {
        for i in 0..self.sources + 2 {
            let mut value = Secret::new(vec![Fp::ZERO; width]);
            if i < self.sources {
                Tape::add(cells, i, HALF * inverses[i], &mut value);
                Tape::add(cells, self.one(), HALF, &mut value);
            } else {
                Tape::add(cells, self.one(), Fp::ONE, &mut value);
            }
            let formed = if i < self.chain {
                i
            } else if i < self.chain + 3 {
                LOW + (1 << (i - self.chain))
            } else if i < self.sources {
                HIGH + (1 << (i - self.chain - 3))
            } else if i == self.sources {
                LOW
            } else {
                HIGH
            };
            self.put(cells, formed, &value);
        }
    }

    /// Appends what a coin opens in round r, whose first mask has the number used.
    fn open(&self, cells: &[Fp], width: usize, r: usize, used: usize, out: &mut Secret<Vec<Fp>>) {
        for j in 0..if r < self.rounds.len() { self.rounds[r].len() } else { 1 } {
            let mut value = Secret::new(vec![Fp::ZERO; width]);
            let sum = if r < self.rounds.len() { &self.rounds[r][j].sum } else { &self.end };
            self.add_sum(cells, sum, Fp::ONE, &mut value);
            // After the last mask comes u.
            Tape::add(cells, self.sources + used + j, -Fp::ONE, &mut value);
            out.extend_from_slice(&value);
        }
    }

    /// The products of round r from its opened values. No product reads the result of another one of its round.
    fn take(&self, cells: &mut [Fp], width: usize, r: usize, used: usize, opened: &[Fp]) {
        for j in 0..self.rounds[r].len() {
            let (mut value, t) = (Secret::new(vec![Fp::ZERO; width]), opened[j]);
            Tape::add(cells, self.one(), HALF * t * t, &mut value);
            Tape::add(cells, self.sources + used + j, t, &mut value);
            Tape::add(cells, self.one() + 1 + used + j, HALF, &mut value);
            self.add_sum(cells, &self.rounds[r][j].squares, -HALF, &mut value);
            self.put(cells, self.rounds[r][j].target, &value);
        }
    }
}

/// The public values of a pool.
pub struct Record {
    /// The opened squares of the sources, coin by coin.
    pub squares: Vec<Fp>,
    /// The values opened under masks, coin by coin in the order of the masks, and then the last opening of the coin.
    pub opened: Vec<Fp>,
    /// The spare sums, by group and lane.
    pub spare: Vec<Fp>,
}

impl Record {
    /// The last opening of coin k.
    pub fn last(&self, layout: &Layout, k: usize) -> Fp {
        self.opened[k * (layout.masks() + 1) + layout.masks()]
    }
}

/// The formula of each value that coin k opened under a mask, and of its last opening. Each holds the factors of the
/// sources, the masks, u, the constant 1 and the squares of the masks.
pub(crate) fn formulas(layout: &Layout, far: u64, record: &Record, k: usize) -> Vec<Fp> {
    let tape = Tape::new(layout, far);
    let (width, mut used, mut out) = (tape.atoms(), 0, Secret::new(Vec::new()));
    let mut cells = vec![Fp::ZERO; (width + FORMED) * width];
    for i in 0..width {
        cells[i * width + i] = Fp::ONE;
    }
    let (squares, opened) = (&record.squares[k * tape.sources..], &record.opened[k * (tape.masks + 1)..]);
    tape.start(&mut cells, width, &Fp::inverse_roots(&squares[..tape.sources]));
    for r in 0..tape.rounds.len() {
        tape.open(&cells, width, r, used, &mut out);
        tape.take(&mut cells, width, r, used, &opened[used..]);
        used += tape.rounds[r].len();
    }
    tape.open(&cells, width, tape.rounds.len(), used, &mut out);
    out.to_vec()
}

/// The program at a party, or with no shares at the coordinator.
pub struct Program {
    tape: Tape,
    coins: usize,
    /// 1 at a party, and 0 at the coordinator.
    width: usize,
    cells: Secret<Vec<Fp>>,
    /// The shares of the spare sums.
    spare: Secret<Vec<Fp>>,
    /// The round whose sums come next, and the masks of each coin that have served.
    round: usize,
    used: usize,
    record: Record,
}

/// The shares of the spare sums.
fn spare_sums(layout: &Layout, slots: &[Fp], squares: &[Fp]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(vec![Fp::ZERO; LANES * layout.groups]);
    for x in 0..out.len() {
        let (group, lane) = (x / LANES, x % LANES);
        out[x] = -slots[layout.spare_plain(group, lane)];
        for i in 0..layout.squares() {
            out[x] = out[x] + weight(layout, i) * squares[layout.spare(group, lane, i)];
        }
    }
    out
}

impl Program {
    /// C7 on the opened squares, and the bits. A party gives its shares of slots and squares, and least holds at the
    /// least member. The coordinator gives empty lists.
    pub fn start(
        layout: &Layout,
        far: u64,
        slots: &[Fp],
        squares: &[Fp],
        least: bool,
        opened: Vec<Fp>,
    ) -> Result<Program, Abort> {
        let (tape, coins, width) = (Tape::new(layout, far), layout.coins(), !slots.is_empty() as usize);
        check(Abort::Form, opened.len() == coins * tape.sources)?;
        let (inverses, mut sound) = (Fp::inverse_roots(&opened), true);
        for i in 0..inverses.len() {
            sound &= inverses[i] != Fp::ZERO;
        }
        check(Abort::Square, sound)?;
        let size = (tape.atoms() + FORMED) * width;
        let mut cells = Secret::new(vec![Fp::ZERO; coins * size]);
        for k in 0..coins * width {
            let own = &mut cells[k * size..(k + 1) * size];
            own[..tape.one()].copy_from_slice(&slots[layout.source(k, 0)..layout.plain(k) + 1]);
            own[tape.one()] = if least { Fp::ONE } else { Fp::ZERO };
            own[tape.one() + 1..tape.atoms()].copy_from_slice(&squares[layout.mask(k, 0)..layout.plain(k)]);
            tape.start(own, width, &inverses[k * tape.sources..]);
        }
        let spare = if width == 1 { spare_sums(layout, slots, squares) } else { Secret::new(Vec::new()) };
        let (all, sums) = (vec![Fp::ZERO; coins * (tape.masks + 1)], vec![Fp::ZERO; LANES * layout.groups]);
        let record = Record { squares: opened, opened: all, spare: sums };
        Ok(Program { tape, coins, width, cells, spare, round: 0, used: 0, record })
    }

    /// The shares of the values that open next, with no pad, or None after the last round.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<Secret<Vec<Fp>>> {
        if self.round > self.tape.rounds.len() {
            return None;
        }
        let size = (self.tape.atoms() + FORMED) * self.width;
        let mut out = Secret::new(Vec::with_capacity(self.coins * self.tape.masks + self.spare.len()));
        for k in 0..self.coins {
            self.tape.open(
                &self.cells[k * size..(k + 1) * size],
                self.width,
                self.round,
                self.used,
                &mut out,
            );
        }
        if self.round == 0 {
            out.extend_from_slice(&self.spare);
        }
        Some(out)
    }

    /// The sums of that round, in the count that the layout names.
    pub fn take(&mut self, sums: &[Fp]) {
        let (tape, r) = (&self.tape, self.round);
        let (size, last) = ((tape.atoms() + FORMED) * self.width, r == tape.rounds.len());
        let each = if last { 1 } else { tape.rounds[r].len() };
        for k in 0..self.coins {
            let (own, at) = (&sums[k * each..(k + 1) * each], k * (tape.masks + 1) + self.used);
            self.record.opened[at..at + each].copy_from_slice(own);
            if !last {
                tape.take(&mut self.cells[k * size..(k + 1) * size], self.width, r, self.used, own);
            }
        }
        if r == 0 {
            self.record.spare.copy_from_slice(&sums[self.coins * each..]);
            self.spare = Secret::new(Vec::new());
        }
        (self.round, self.used) = (r + 1, self.used + each);
    }

    /// The public values, after the last round.
    pub fn record(self) -> Record {
        self.record
    }
}
