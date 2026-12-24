//! The rows (Tables 2 and 3 of proofs/glaze-helpers-whole.md), the head of a description, and the lists that a party
//! forms from it: the level of the seeds, the holders and carriers of pieces, and the sets that can be active.
use crate::Abort;
use Kind::Ramp;
use Kind::Teams;
use Kind::Triangle;
use pingo::memory::space;
use pingo::params;
use pingo::ramp;
use pingo::ramp::GRID;
use pingo::wire::Reader;

/// The version of the rules with helpers online.
const ONLINE: u8 = 4;
/// The version of the rules with helpers ahead.
const AHEAD: u8 = 5;
/// The form that takes its masks from seeds.
const SEEDS: u8 = 1;
/// The form in which provers deal their masks.
const DEALT: u8 = 2;
/// The most receivers on a key of the dealt form that the code takes.
const MOST_RECEIVERS: usize = 6;
/// Added to the form if no holder approves from outside the signer set.
const CLOSED: u8 = 128;
/// lcm(1, ..., k), as far as the rows read it.
const LCM: [i64; 8] = [1, 1, 2, 6, 12, 60, 60, 420];
/// Bits of a cell.
const CELL_BITS: u32 = 10;
/// Bytes of a head before its lists.
const FIXED: usize = 10 + 72 + 8 * 34;

/// Who holds the pieces of a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Each group of N - T' + 1 parties holds a piece. At T' = N each party holds one.
    Ramp,
    /// Each of T' teams holds a piece.
    Teams,
    /// Each of f - 1 pairs and each side of a triangle holds a piece.
    Triangle,
}

/// The estimates of the groups of one size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Estimate {
    /// The size of the groups, or zero if the slot is empty.
    pub size: usize,
    /// The variances of a noise in its two parts, in squared steps of the grid.
    pub noise: [u64; 2],
    /// The weights, in units of 2^-20, by the count of other members in the active set.
    pub beta: [i64; 7],
}

/// One supported setting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    /// The numbers of signing.
    pub base: params::Row,
    /// The kind of key.
    pub kind: Kind,
    /// Whether pieces are drawn as FIPS 204 draws a key, and not from a Gaussian on the grid.
    pub stock: bool,
    /// The variances of a Gaussian piece in its two parts.
    pub piece: [u64; 2],
    /// The estimates, on a ramp.
    pub estimates: [Estimate; 3],
    /// Bits of a cell.
    pub cell: u32,
    /// Whether the row serves dealt masks, and not masks from seeds.
    pub dealt: bool,
}

const NONE: Estimate = Estimate { size: 0, noise: [0; 2], beta: [0; 7] };

const fn estimate(size: usize, noise: [u64; 2], beta: [i64; 7]) -> Estimate {
    Estimate { size, noise, beta }
}

const fn row(kind: Kind, stock: bool, x: [i64; 9], piece: [u64; 2], estimates: [Estimate; 3]) -> Row {
    let base = params::Row {
        t: x[0] as usize,
        n: x[1] as usize,
        f: x[2] as usize,
        active: x[3] as usize,
        dev1: x[4],
        dev2: x[5],
        b: x[6],
        level: x[7],
        chain: x[8] as usize,
    };
    Row { base, kind, stock, piece, estimates, cell: CELL_BITS, dealt: false }
}

const fn dealt(x: [i64; 9], piece: [u64; 2], cell: u32) -> Row {
    let mut out = row(Ramp, false, x, piece, [NONE, NONE, NONE]);
    out.cell = cell;
    out.dealt = true;
    out
}

/// The rows: kind, law, then T, N, f, T', both deviations, 10^4 B, 100 Lambda and n_E, then piece and estimates.
#[rustfmt::skip]
pub const ROWS: [Row; 20] = [
    row(Ramp, false, [5, 5, 2, 3, 115_000, 20_250, 658, 107, 12], [198_298_641, 8_322_213],
        [estimate(2, [224_716_716, 9_430_928], [356_553, 133_444, 0, 0, 0, 0, 0]), NONE, NONE]),
    row(Triangle, false, [5, 5, 2, 3, 115_000, 20_000, 597, 97, 12], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Triangle, true, [5, 5, 2, 3, 100_000, 21_250, 822, 134, 13], [0, 0],
        [NONE, NONE, NONE]),
    row(Ramp, false, [7, 7, 3, 4, 117_500, 20_500, 803, 152, 13], [182_480_410, 7_658_352],
        [estimate(2, [464_599_364, 19_498_341], [217_641, 64_269, 0, 0, 0, 0, 0]), NONE, NONE]),
    row(Triangle, false, [7, 7, 3, 4, 115_000, 20_500, 682, 129, 13], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Triangle, true, [7, 7, 3, 4, 105_000, 21_750, 935, 177, 14], [0, 0],
        [NONE, NONE, NONE]),
    row(Ramp, false, [9, 9, 4, 5, 120_000, 21_500, 908, 192, 15], [251_569_657, 10_557_895],
        [estimate(2, [1_484_521_892, 62_302_526], [77_583, 28_739, 0, 0, 0, 0, 0]), estimate(3, [1_301_878_408, 54_637_331], [72_595, 11_905, 16_898, 0, 0, 0, 0]), NONE]),
    row(Ramp, false, [9, 9, 4, 7, 115_000, 20_500, 564, 141, 13], [20_906_156, 877_392],
        [estimate(2, [66_153_905, 2_776_353], [297_691, 145_132, 0, 0, 0, 0, 0]), NONE, NONE]),
    row(Ramp, false, [9, 9, 4, 9, 115_000, 20_500, 425, 120, 13], [10_871_636, 456_262],
        [NONE, NONE, NONE]),
    row(Triangle, false, [9, 9, 4, 5, 117_500, 20_750, 756, 160, 14], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Triangle, true, [9, 9, 4, 5, 107_500, 22_250, 1_027, 217, 15], [0, 0],
        [NONE, NONE, NONE]),
    row(Ramp, false, [11, 11, 5, 9, 115_000, 20_750, 546, 155, 14], [11_746_803, 492_991],
        [estimate(2, [42_437_432, 1_781_018], [298_289, 147_796, 0, 0, 0, 0, 0]), NONE, NONE]),
    row(Triangle, false, [11, 11, 5, 6, 117_500, 21_000, 826, 192, 15], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Ramp, false, [13, 13, 6, 13, 115_000, 20_750, 441, 151, 13], [7_765_455, 325_902],
        [NONE, NONE, NONE]),
    row(Triangle, false, [13, 13, 6, 7, 120_000, 21_750, 868, 218, 15], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Triangle, true, [13, 13, 6, 7, 112_500, 23_250, 1_177, 295, 17], [0, 0],
        [NONE, NONE, NONE]),
    row(Ramp, false, [17, 17, 8, 17, 114_000, 21_250, 451, 177, 14], [6_039_798, 253_479],
        [NONE, NONE, NONE]),
    row(Teams, false, [9, 25, 4, 6, 115_000, 20_350, 539, 125, 13], [27_179_090, 1_140_655],
        [NONE, NONE, NONE]),
    row(Teams, false, [13, 19, 6, 9, 115_000, 20_750, 543, 155, 14], [18_119_394, 760_437],
        [NONE, NONE, NONE]),
    row(Teams, false, [17, 25, 8, 12, 117_500, 21_000, 547, 180, 14], [13_589_545, 570_328],
        [NONE, NONE, NONE]),
];

/// The rows on dealt masks, with one piece for each holder, and the bits of a cell last.
#[cfg(not(feature = "dealer"))]
pub const DEALT_ROWS: [Row; 2] = [TEN, ELEVEN];
/// The same, and two small rows that no proof lists, for tests.
#[cfg(feature = "dealer")]
pub const DEALT_ROWS: [Row; 4] = [
    TEN,
    ELEVEN,
    dealt([5, 5, 2, 5, 115_000, 20_250, 410, 87, 12], [18_119_394, 760_437], 11),
    dealt([7, 7, 3, 7, 115_000, 20_250, 420, 105, 12], [13_589_545, 570_328], 10),
];
const TEN: Row = dealt([25, 25, 12, 25, 115_000, 22_250, 463, 222, 15], [4_181_399, 175_486], 10);
const ELEVEN: Row = dealt([25, 25, 12, 25, 120_000, 21_250, 430, 206, 15], [4_181_399, 175_486], 11);

/// The row on dealt masks for N holders and cells of these bits, if there is one.
pub fn find_dealt(n: usize, cell: u32) -> Option<Row> {
    let mut found = None;
    for i in 0..DEALT_ROWS.len() {
        if DEALT_ROWS[i].base.n == n && DEALT_ROWS[i].cell == cell {
            found = Some(DEALT_ROWS[i]);
        }
    }
    found
}

/// The rows that serve helpers ahead only.
#[rustfmt::skip]
pub const LATER: [Row; 5] = [
    row(Ramp, false, [11, 11, 5, 6, 122_500, 21_750, 1_024, 238, 16], [324_735_767, 13_628_535],
        [estimate(2, [1_739_461_755, 73_001_862], [75_852, 25_292, 0, 0, 0, 0, 0]), estimate(4, [2_242_274_919, 94_103_962], [42_491, 3_363, 3_084, 3_735, 0, 0, 0]), NONE]),
    row(Ramp, false, [9, 13, 4, 5, 120_000, 21_500, 966, 205, 15], [608_811_615, 25_550_652],
        [estimate(3, [7_892_807_713, 331_245_945], [17_257, 4_530, 3_713, 0, 0, 0, 0]), estimate(7, [5_897_862_513, 247_521_936], [15_443, 970, 337, 254, 802, 0, 0]), NONE]),
    row(Ramp, false, [13, 13, 6, 7, 123_500, 22_350, 1_120, 281, 17], [385_290_779, 16_169_913],
        [estimate(2, [3_418_042_349, 143_448_658], [42_580, 14_738, 0, 0, 0, 0, 0]), estimate(3, [8_023_267_345, 336_721_085], [14_774, 2_805, 2_913, 0, 0, 0, 0]), estimate(5, [3_967_059_965, 166_489_870], [24_121, 1_038, 644, 757, 1_256, 0, 0])]),
    row(Triangle, false, [17, 17, 8, 9, 122_500, 22_250, 973, 278, 17], [54_358_180, 2_281_309],
        [NONE, NONE, NONE]),
    row(Triangle, true, [17, 17, 8, 9, 115_000, 24_250, 1_294, 368, 19], [0, 0],
        [NONE, NONE, NONE]),
];

/// All rows that serve helpers ahead: those above, and those of ROWS with f + 1 active signers.
pub fn ahead() -> Vec<Row> {
    let mut out = LATER.to_vec();
    for i in 0..ROWS.len() {
        if ROWS[i].base.active == ROWS[i].base.f + 1 {
            out.push(ROWS[i]);
        }
    }
    out
}

/// The row of this kind and law for N holders and T' active signers, if there is one.
pub fn find(kind: Kind, stock: bool, n: usize, active: usize) -> Option<Row> {
    let mut found = None;
    for i in 0..ROWS.len() {
        let r = ROWS[i];
        if r.kind == kind && r.stock == stock && r.base.n == n && r.base.active == active {
            found = Some(r);
        }
    }
    found
}

impl Row {
    /// The count of sets that a description lists.
    pub fn lists(&self) -> usize {
        match self.kind {
            Ramp => 0,
            Teams => self.base.active,
            Triangle => self.base.f,
        }
    }

    /// Whether the request of Name names the active signers of a pool.
    pub fn named(&self) -> bool {
        self.kind != Ramp
    }

    /// The active sets of a pool, called turns: one if the request names it or all signers are active, and else T.
    pub fn turns(&self) -> usize {
        if self.named() { 1 } else { self.base.turns() }
    }

    /// L, the least common multiple of the counts of a piece's holders in an active set.
    pub fn lcm(&self) -> i64 {
        match self.kind {
            Ramp => {
                LCM[(self.base.n + 1)
                    .saturating_sub(self.base.active)
                    .min(self.base.active)
                    .min(LCM.len() - 1)]
            }
            Teams => 1,
            Triangle => 2,
        }
    }

    /// D, the scale of shares and rests.
    pub fn scale(&self) -> i64 {
        if self.stock { self.lcm() } else { self.lcm() << GRID }
    }

    /// The numbers as the key check and the sampler of nonces read them. These take cells of 10 bits, so another row
    /// is given as one whose two quotients are its variances.
    pub fn shaping(&self) -> params::Derived {
        let (mut out, b) = (params::derive(&self.base), &self.base);
        if self.cell != CELL_BITS {
            let more = ((1i64 << 26) + 11) / 12 - ((1i64 << (46 - 2 * self.cell)) + 11) / 12;
            let second = b.dev2 * b.dev2 / b.active as i64 + more;
            out.row.active = b.active << 28;
            out.row.dev1 = b.dev1 << 14;
            out.row.dev2 = (second * out.row.active as i64 - 1).isqrt() + 1;
        }
        out
    }

    /// The numbers of the key: piece, centre (which no row has), and the three slots of estimates.
    fn numbers(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.piece[0].to_le_bytes());
        out.extend_from_slice(&self.piece[1].to_le_bytes());
        out.extend_from_slice(&[0; 16]);
        for s in 0..3 {
            let e = self.estimates[s];
            out.extend_from_slice(&(e.size as u64).to_le_bytes());
            out.extend_from_slice(&e.noise[0].to_le_bytes());
            out.extend_from_slice(&e.noise[1].to_le_bytes());
            for a in 0..7 {
                out.extend_from_slice(&(e.beta[a] as u64).to_le_bytes());
            }
        }
    }
}

/// What the head of a description fixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    row: Row,
    approvers: usize,
    closed: bool,
    lists: Vec<u64>,
    /// a on dealt masks, and else zero.
    receivers: usize,
    /// The forms with helpers ahead (1 plain, 2 with a secret coin, 3 both), or zero with helpers online.
    forms: u8,
    /// Makes the draws of pieces (1) or of noises (2) fail, which a stream does with chance under 2^-100, or lowers
    /// the level by one (3).
    #[cfg(test)]
    pub(crate) spoil: u8,
}

/// The set without its least member.
fn tail(set: u64) -> u64 {
    set & set.wrapping_sub(1)
}

/// The least member of a set, as a set.
fn least(set: u64) -> u64 {
    set ^ tail(set)
}

/// The count of members.
fn size(set: u64) -> usize {
    set.count_ones() as usize
}

/// The most members of a group whose seed a key for signing holds.
fn keyed(dealt: bool, t: usize, f: usize, a: usize) -> usize {
    if dealt { a + 1 } else { t - f }
}

/// Reads sets of 8 bytes each.
fn words(sets: &[u8], count: usize) -> Vec<u64> {
    let mut lists = Vec::with_capacity(count);
    for m in 0..count {
        let mut x = 0;
        for b in 0..8 {
            x |= (sets[8 * m + b] as u64) << (8 * b);
        }
        lists.push(x);
    }
    lists
}

impl Plan {
    /// For a row of the table, the count T_0 of approvers, and the teams, or the pairs and then the triangle.
    pub fn new(row: &Row, approvers: usize, lists: &[u64]) -> Result<Plan, Abort> {
        let plan = Plan::bare(row, approvers, lists);
        let b = &row.base;
        let listed = find(row.kind, row.stock, b.n, b.active) == Some(*row);
        if listed && b.f < approvers && approvers <= b.n && plan.parted() {
            Ok(plan)
        } else {
            Err(Abort::Refused)
        }
    }

    /// For a row on dealt masks, the count T_0 of approvers, and the count a of receivers on a key.
    pub fn dealt(row: &Row, approvers: usize, receivers: usize) -> Result<Plan, Abort> {
        let b = &row.base;
        let listed = find_dealt(b.n, row.cell) == Some(*row) && b.f < approvers && approvers <= b.n;
        if listed && 1 <= receivers && receivers <= b.f && receivers <= MOST_RECEIVERS {
            let mut plan = Plan::bare(row, approvers, &[]);
            plan.receivers = receivers;
            Ok(plan)
        } else {
            Err(Abort::Refused)
        }
    }

    /// a on dealt masks, and else zero.
    pub fn receivers(&self) -> usize {
        self.receivers
    }

    /// The same plan with no approval from outside, for N > T and T_0 <= T.
    pub fn close(mut self) -> Result<Plan, Abort> {
        let b = self.row.base;
        self.closed = true;
        if self.forms == 0 && b.t < b.n && self.approvers <= b.t { Ok(self) } else { Err(Abort::Refused) }
    }

    /// Whether a holder outside a signer set can approve.
    pub fn is_open(&self) -> bool {
        self.row.base.t < self.row.base.n && !self.closed
    }

    /// A plan that is not closed, with no test of its values.
    fn bare(row: &Row, approvers: usize, lists: &[u64]) -> Plan {
        Plan {
            row: *row,
            approvers,
            closed: false,
            lists: lists.to_vec(),
            receivers: 0,
            forms: 0,
            #[cfg(test)]
            spoil: 0,
        }
    }

    /// The row, for tests that change it.
    #[cfg(test)]
    pub(crate) fn row_mut(&mut self) -> &mut Row {
        &mut self.row
    }

    /// For helpers ahead: a row that serves them, the forms, and the pairs and then the triangle.
    pub fn ahead(row: &Row, forms: u8, lists: &[u64]) -> Result<Plan, Abort> {
        let (mut plan, all, mut listed) = (Plan::bare(row, 0, lists), ahead(), false);
        plan.forms = forms;
        for i in 0..all.len() {
            listed |= all[i] == *row;
        }
        if listed && 1 <= forms && forms <= 3 && plan.parted() { Ok(plan) } else { Err(Abort::Refused) }
    }

    /// The forms with helpers ahead, or zero.
    pub fn forms(&self) -> u8 {
        self.forms
    }

    /// Whether the request of Name names the active signers of a pool.
    pub fn named(&self) -> bool {
        self.forms != 0 || self.row.named()
    }

    /// The turns of a pool.
    pub fn turns(&self) -> usize {
        if self.named() { 1 } else { self.row.turns() }
    }

    /// Whether the lists have their count and sizes, and each holder stands in exactly one of them.
    fn parted(&self) -> bool {
        let (count, mut seen) = (self.lists.len(), 0u64);
        let mut fine = count == self.row.lists();
        for m in 0..count {
            let list = self.lists[m];
            fine &= list != 0 && list & seen == 0;
            fine &= self.row.kind != Triangle || size(list) == if m + 1 == count { 3 } else { 2 };
            seen |= list;
        }
        fine && (count == 0 || seen == self.all())
    }

    /// All holders.
    pub fn all(&self) -> u64 {
        (1 << self.row.base.n) - 1
    }

    /// The row.
    pub fn row(&self) -> &Row {
        &self.row
    }

    /// T_0.
    pub fn approvers(&self) -> usize {
        self.approvers
    }

    /// The version and the form.
    fn version(&self) -> (u8, u8) {
        if self.forms != 0 {
            (AHEAD, self.forms)
        } else if self.row.dealt {
            (ONLINE, DEALT)
        } else if self.closed {
            (ONLINE, SEEDS | CLOSED)
        } else {
            (ONLINE, SEEDS)
        }
    }

    /// The head as bytes.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(FIXED + 8 * self.lists.len());
        let (version, form) = self.version();
        out.extend_from_slice(&[version, form, self.row.kind as u8, self.row.stock as u8]);
        out.extend_from_slice(&(self.approvers as u16).to_le_bytes());
        out.extend_from_slice(&(self.receivers as u16).to_le_bytes());
        out.extend_from_slice(&(self.row.cell as u16).to_le_bytes());
        out.extend_from_slice(&self.row.base.bytes());
        self.row.numbers(&mut out);
        for m in 0..self.lists.len() {
            out.extend_from_slice(&self.lists[m].to_le_bytes());
        }
        out
    }

    /// Reads a head, which must be the one encoding of a plan on a row of the table.
    pub fn read(r: &mut Reader) -> Result<Plan, Abort> {
        let head = r.take(FIXED)?;
        let approvers = head[4] as usize | (head[5] as usize) << 8;
        let forms = if head[0] == AHEAD { head[1] } else { 0 };
        let closed = forms == 0 && head[1] & CLOSED != 0;
        let (all, mut found) = (if forms == 0 { ROWS.to_vec() } else { ahead() }, None);
        for i in 0..all.len() {
            let mut bare = Plan::bare(&all[i], if forms == 0 { approvers } else { 0 }, &[]);
            (bare.forms, bare.closed) = (forms, closed);
            if bare.bytes()[..] == head[..] {
                found = Some(all[i]);
            }
        }
        let receivers = head[6] as usize | (head[7] as usize) << 8;
        for i in 0..DEALT_ROWS.len() {
            let mut bare = Plan::bare(&DEALT_ROWS[i], approvers, &[]);
            bare.receivers = receivers;
            if bare.bytes()[..] == head[..] {
                found = Some(DEALT_ROWS[i]);
            }
        }
        let row = found.ok_or(Abort::Refused)?;
        if row.dealt {
            return Plan::dealt(&row, approvers, receivers);
        }
        let lists = words(r.take(8 * row.lists())?, row.lists());
        if forms != 0 {
            return Plan::ahead(&row, forms, &lists);
        }
        let plan = Plan::new(&row, approvers, &lists)?;
        if closed { plan.close() } else { Ok(plan) }
    }

    /// g', the most holders of a piece.
    pub fn widest(&self) -> usize {
        let mut out = 0;
        for m in 0..self.lists.len() {
            out = out.max(size(self.lists[m]));
        }
        match self.row.kind {
            Ramp => self.row.base.n - self.row.base.active + 1,
            Teams => out,
            Triangle => 2,
        }
    }

    /// The level g: each group of g parties has a seed.
    pub fn level(&self) -> usize {
        let g = self.widest().max(self.signing());
        #[cfg(test)]
        let g = g - usize::from(self.spoil == 3);
        g
    }

    /// The most members of a group whose seed serves signing.
    fn signing(&self) -> usize {
        if self.row.dealt { self.receivers + 1 } else { self.row.base.t - self.row.base.f }
    }

    /// The holders of each seed, in lexicographic order.
    pub fn seeded(&self) -> Result<Vec<u64>, Abort> {
        ramp::try_subsets(self.row.base.n, self.level())
    }

    /// The count of seeds that a party holds.
    pub fn held(&self) -> usize {
        params::choose(self.row.base.n - 1, self.level() - 1)
    }

    /// The holders of each piece.
    fn holders(&self) -> Result<Vec<u64>, Abort> {
        if self.row.kind == Ramp {
            return ramp::try_subsets(self.row.base.n, self.widest());
        }
        let mut sets = self.lists.clone();
        if self.row.kind == Triangle {
            let three = sets[sets.len() - 1];
            sets.truncate(sets.len() - 1);
            sets.push(three ^ tail(tail(three)));
            sets.push(three ^ least(tail(three)));
            sets.push(tail(three));
        }
        Ok(sets)
    }

    /// The same, each with the party that carries it into the key.
    pub fn pieces(&self) -> Result<Vec<(u64, usize)>, Abort> {
        let sets = self.holders()?;
        let mut out = space(sets.len())?;
        for m in 0..sets.len() {
            let rank = if self.row.kind == Ramp { m % self.widest() } else { 0 };
            out.push((sets[m], member(sets[m], rank)));
        }
        Ok(out)
    }

    /// The most members of a group whose root a step forms: a group for signing, a pair, the holders of a piece or a
    /// group of estimates. It does not call level, though the pieces of a ramp read g'.
    fn rooted(&self) -> Result<usize, Abort> {
        let signing = keyed(self.row.dealt, self.row.base.t, self.row.base.f, self.receivers);
        let (mut out, pieces) = (signing.max(2), self.pieces()?);
        for m in 0..pieces.len() {
            out = out.max(size(pieces[m].0));
        }
        for s in 0..3 {
            out = out.max(self.row.estimates[s].size);
        }
        Ok(out)
    }

    /// Whether no such group is larger than the seeded groups that a party holds, which have one size, and this size
    /// is at most N - f. The root of a larger group would hash no seed, and above N - f the cheaters hold all seeds.
    pub(crate) fn covered(&self, held: &[u64]) -> Result<bool, Abort> {
        let rooted = self.rooted()?;
        Ok(!held.is_empty() && rooted <= size(held[0]) && size(held[0]) + self.row.base.f <= self.row.base.n)
    }

    /// Whether a set of holders can be active.
    pub fn can_be_active(&self, set: u64) -> bool {
        let (count, mut fine) = (self.lists.len(), set & !self.all() == 0);
        for m in 0..count {
            let corners = self.row.kind == Triangle && m + 1 == count;
            fine &= size(set & self.lists[m]) == if corners { 2 } else { 1 };
        }
        fine && size(set) == self.row.base.active
    }

    /// Sets that can be active and hold the party, one for each rest that it can have, or none if it is no holder.
    pub fn rests(&self, party: usize) -> Result<Vec<u64>, Abort> {
        if party >= self.row.base.n {
            return Ok(Vec::new());
        }
        let (me, mut out) = (1u64 << party, Vec::new());
        if self.row.kind == Ramp {
            let all = ramp::try_subsets(self.row.base.n, self.row.base.active)?;
            out = space(all.len())?;
            for m in 0..all.len() {
                if all[m] & me != 0 {
                    out.push(all[m]);
                }
            }
            return Ok(out);
        }
        let (count, mut set) = (self.lists.len(), 0);
        for m in 0..count {
            set |= if self.lists[m] & me != 0 { me } else { least(self.lists[m]) };
        }
        if self.row.kind == Teams {
            out.push(set);
            return Ok(out);
        }
        let others = self.lists[count - 1] & !set;
        out.push(set | least(others));
        if self.lists[count - 1] & me != 0 {
            out.push(set | tail(others));
        }
        Ok(out)
    }

    /// Whether a set holds exactly T_0 holders of the key, all among the signers unless holders outside can approve.
    pub fn approving(&self, set: u64, signers: u64) -> bool {
        set & !(if self.is_open() { self.all() } else { signers }) == 0 && size(set) == self.approvers
    }
}

/// The member of a set with this rank, from 0.
pub(crate) fn member(set: u64, rank: usize) -> usize {
    let mut left = set;
    for _ in 0..rank {
        left = tail(left);
    }
    left.trailing_zeros() as usize
}
