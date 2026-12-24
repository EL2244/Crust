//! The rows of parameters of the two forms, Rime on a ramp and Rime with group estimates, and the lengths that a row
//! fixes. The format is that of ML-DSA-65. The ramp's variances and weights come from
//! code/calc/variants/rime_wider_ramp.py and its tables from tables.rs; the rows of Rime's own test come from
//! code/calc/variants/rime_wider_rime_rows.py.
use crate::labels;
use crate::tables;

/// Polynomials in the first part of a vector, which the matrix multiplies.
pub(crate) const L: usize = 5;
/// Polynomials in the second part.
pub(crate) const K: usize = 6;
/// Nonzero coefficients of a challenge.
pub(crate) const TAU: i128 = 49;
/// Bytes of a commitment hash.
pub(crate) const HASH: usize = 48;
/// The bound of the filter on challenges.
pub(crate) const FILTER: i128 = 1250;
/// The part of a nonce's variance that the key check leaves to the pad, 2 * 1183^2.
pub(crate) const RESERVE: u64 = 2_798_978;
/// Pieces of the ramp lie on the grid 2^-GRID Z; pieces with group estimates are integers.
pub(crate) const GRID: u32 = 10;
/// Weights of estimates count in units of 2^-WEIGHT.
pub(crate) const WEIGHT: u32 = 20;
/// Bytes of a response, at 23 bits a coefficient.
pub(crate) const RESPONSE: usize = 736 * L;
/// The most attempts of one session that a party answers.
pub(crate) const ANSWERS: usize = 2;

/// Bytes of an encapsulation key of ML-KEM-1024, and of a ciphertext.
pub(crate) const KEM: usize = 1568;

/// The local test of a row.
#[derive(Clone)]
pub(crate) enum Test {
    /// A table that matches moments: B = bound / over in deviations of the nonce, the cells of a unit, and 2^64 times
    /// the chance to accept below -10, in each cell and from 10 on.
    Matched { bound: u64, over: u64, cells: u64, table: Vec<u64> },
    /// Rime's own test and key check, with Z ln M and the integers of the key check.
    Own { ln_mz: u64, nom: u64, tilt: i64, off: i64, nb: u32 },
    /// No local test and no key check: a row for a crate that runs a test of its own on the rests (parts.rs). Its
    /// sessions refuse.
    None,
}

/// What a party subtracts from its share.
#[derive(Clone)]
pub(crate) enum Estimates {
    /// Every group of size parties: a piece that k signers hold, i among them, weighs the sum over a of beta[a] times
    /// the groups of the piece that hold i and a further signers.
    Every { size: u16, beta: [i64; 3] },
    /// Groups of one or more sizes, each size with its own noise: each piece less its mean given the party's own
    /// estimates, with the weights in units of 2^-fixed.
    Family { sizes: Vec<Size>, fixed: u32 },
}

/// The groups of one size in a family.
#[derive(Clone)]
pub(crate) struct Size {
    pub(crate) size: u16,
    /// Every group of the size if 0, else that many drawn by a hash.
    pub(crate) count: usize,
    /// The variances of the noise of a group's estimate, in units of the grid, as fractions.
    pub(crate) noise: [(u64, u64); 2],
}

impl Estimates {
    /// The variances of the noise of a family's group, by its number of members.
    pub(crate) fn noise_of(&self, members: u16) -> Option<[(u64, u64); 2]> {
        match self {
            Estimates::Family { sizes, .. } => noise_in(sizes, members),
            Estimates::Every { .. } => None,
        }
    }
}

/// The noise of the first entry of the list for groups of that many members.
fn noise_in(sizes: &[Size], members: u16) -> Option<[(u64, u64); 2]> {
    let mut found = None;
    for a in 0..sizes.len() {
        if found.is_none() && sizes[a].size == members {
            found = Some(sizes[a].noise);
        }
    }
    found
}

/// The parameters of one form at one size.
#[derive(Clone)]
pub struct Row {
    /// 1 for the ramp, 2 for group estimates, 3 for a row of Row::groups; bound sessions add 128.
    pub(crate) form: u8,
    pub(crate) t: u16,
    pub(crate) n: u16,
    /// The corrupt parties that the row is made for.
    pub(crate) f: u16,
    /// 0 if every set of g parties holds a piece, else the number of holder sets in the family.
    pub(crate) family: usize,
    /// Pieces lie on the grid 2^-grid Z.
    pub(crate) grid: u32,
    /// The variances of a piece's coefficient in its two parts, each a fraction (num, den) in units of the grid.
    pub(crate) piece: [(u64, u64); 2],
    /// The variances of an estimate's noise, in the same units.
    pub(crate) noise: [(u64, u64); 2],
    pub(crate) estimates: Estimates,
    pub(crate) test: Test,
    /// V, the variance of a nonce's second part. The first has 32 V.
    pub(crate) variance: u64,
    /// The bits of a coefficient of a commitment that travel.
    pub(crate) bits: u32,
    /// The deviation of what the summed commitment hides, which steering reads.
    pub(crate) hidden: u64,
    /// The attempts of a session.
    pub(crate) attempts: usize,
    /// Whether the row meets the conditions of its form's result: Theorem 2 for a ramp row, and the theorem on group
    /// estimates for such a row.
    pub(crate) proved: bool,
}

/// What covers a row: the theorem of its form, or nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cover {
    /// Theorem 2 of the proofs, for a ramp row.
    Theorem,
    /// Theorem 1 of proofs/rime-wider-groups.md, for a row of group estimates.
    Groups,
    /// Neither: the row meets no stated result's conditions.
    Outside,
}

/// Ramp rows on a matched table: T, N, f, family, group size, the piece's and the noise's variances in units of
/// 2^-20, three weights, V, B as a fraction, bits, hidden, attempts, the table (below), and 1 if proved. The script
/// rounds piece variances up, so that the hidden sum keeps its full variance, and scales the family row by 1.011, so
/// that every corrupt set keeps a hidden sum of variance 1 (code/calc/variants/rime_wider_checks.py lists them all).
#[rustfmt::skip]
const RAMP: [[i64; 21]; 5] = [
    [7, 10, 3, 0, 3, 8_738_330, 347_056, 28_620_558, 1_136_706, 231_694, 112_516, 77_813,
     66_500_000, 207, 5000, 10, 22_465, 6, 0, 1, 0],
    [9, 13, 4, 0, 3, 3_324_659, 132_044, 70_630_292, 2_805_182, 102_376, 48_276, 33_214,
     55_500_000, 83, 2000, 10, 23_449, 9, 1, 1, 0],
    [13, 19, 6, 0, 3, 359_523, 14_279, 243_070_389, 9_653_884, 33_003, 14_348, 9_865,
     41_600_000, 419, 10_000, 11, 23_643, 20, 2, 1, 0],
    [17, 25, 8, 0, 3, 29_849, 1_186, 580_856_828, 23_069_550, 14_840, 5_904, 4_184,
     33_200_000, 427, 10_000, 11, 24_253, 50, 3, 1, 0],
    [17, 25, 8, 30_000, 2, 968_439, 38_463, 627_030_159, 24_903_389, 36_602, 13_118, 0,
     34_500_000, 49, 1000, 11, 24_704, 103, 4, 1, 0],
];

/// Table number t, and its cells in a unit.
fn table(t: i64) -> (Vec<u64>, u64) {
    match t {
        0 => (tables::FOUR_7_10.to_vec(), 20),
        1 => (tables::RAMP_9_13.to_vec(), 10),
        2 => (tables::RAMP_13_19.to_vec(), 10),
        3 => (tables::RAMP_17_25.to_vec(), 10),
        _ => (tables::WIDE_17_25.to_vec(), 10),
    }
}

fn ramp(r: &[i64; 21]) -> Row {
    let (table, cells) = table(r[18]);
    Row {
        form: 1,
        t: r[0] as u16,
        n: r[1] as u16,
        f: r[2] as u16,
        family: r[3] as usize,
        grid: GRID,
        piece: [(r[5] as u64, 1), (r[6] as u64, 1)],
        noise: [(r[7] as u64, 1), (r[8] as u64, 1)],
        estimates: Estimates::Every { size: r[4] as u16, beta: [r[9], r[10], r[11]] },
        test: Test::Matched { bound: r[13] as u64, over: r[14] as u64, cells, table },
        variance: r[12] as u64,
        bits: r[15] as u32,
        hidden: r[16] as u64,
        attempts: r[17] as usize,
        proved: r[19] == 1,
    }
}

/// Rows of group estimates on Rime's own test: T, N, group size, groups in the family (0 for every group of the size),
/// two places unused, the piece's and the noise's variances times 256, then K, V, hid, lnMZ, nom, tilt, off, nb. A ramp
/// has no such row: its grid rests need Z near 2^59 at 7 of 10, and more above, past the 2^46 that Rime's test assumes.
#[rustfmt::skip]
const OWN_GROUPS: [[i64; 18]; 4] = [
    // The rows of code/calc/variants/rime_wider_rime_rows.py. The noise is v rho^2 with v = N_G / (1 - 1/gamma), rounded
    // up, and so is the piece, so that 1/gamma + N_G/v stays at most 1 in each part.
    [3, 10, 5, 0, 0, 1, 153_945, 6_461, 813_290, 34_133,
     11, 159_400_000, 22_248, 195_300_000_000, 568_700_000, 32, -37_083_821_376, 9],
    [3, 25, 12, 1725, 0, 1, 61_047, 2_563, 8_512_635, 357_259,
     16, 163_100_000, 22_496, 241_400_000_000, 827_400_000, 32, -37_754_910_016, 10],
    [3, 64, 32, 3906, 0, 1, 50_165, 2_106, 19_109_439, 801_987,
     19, 165_000_000, 22_622, 269_500_000_000, 964_000_000, 28, -34_337_189_790, 10],
    [5, 25, 9, 29_516, 0, 1, 61_047, 2_563, 76444140, 3208214,
     210, 109_600_000, 23_999, 21_830_000_000_000, 90_270_000_000, 26, -30_607_010_694, 13],
];

fn own_groups(r: &[i64; 18]) -> Row {
    Row {
        form: 2,
        t: r[0] as u16,
        n: r[1] as u16,
        f: r[0] as u16 - 1,
        family: 0,
        grid: 0,
        piece: [(r[6] as u64, 256), (r[7] as u64, 256)],
        noise: [(r[8] as u64, 256), (r[9] as u64, 256)],
        estimates: Estimates::Family {
            sizes: vec![Size {
                size: r[2] as u16,
                count: r[3] as usize,
                noise: [(r[8] as u64, 256), (r[9] as u64, 256)],
            }],
            fixed: 24,
        },
        test: Test::Own { ln_mz: r[13] as u64, nom: r[14] as u64, tilt: r[15], off: r[16], nb: r[17] as u32 },
        variance: r[11] as u64,
        bits: 10,
        hidden: r[12] as u64,
        attempts: r[10] as usize,
        proved: true,
    }
}

/// The least common multiple of 1 to m, for m up to 9.
fn lcm(m: u16) -> i64 {
    [1, 1, 2, 6, 12, 60, 60, 420, 840, 2520][usize::from(m)]
}

/// All rows.
fn rows() -> Vec<Row> {
    let mut out = Vec::new();
    for a in 0..RAMP.len() {
        out.push(ramp(&RAMP[a]));
    }
    for a in 0..OWN_GROUPS.len() {
        out.push(own_groups(&OWN_GROUPS[a]));
    }
    out
}

/// Whether each variance, over 256, lies where the sampler takes it: from 1/4, and at most 496 4^10 in the second part
/// (ten levels) and 496 4^12 in the first.
fn fits(v: [u64; 2]) -> bool {
    v[0] >= 64 && v[1] >= 64 && v[0] <= 256 * 496 * (1 << 24) && v[1] <= 256 * 496 * (1 << 20)
}

/// The sizes of a caller's row, and whether each lies in 1..n, has a noise that fits and comes once.
fn sizes_of(n: u16, sizes: &[(u16, usize, [u64; 2])]) -> (Vec<Size>, bool) {
    let (mut list, mut fine) = (Vec::new(), true);
    for a in 0..sizes.len() {
        let (size, count, noise) = sizes[a];
        fine &= size != 0 && size <= n && fits(noise) && noise_in(&list, size).is_none();
        list.push(Size { size, count, noise: [(noise[0], 256), (noise[1], 256)] });
    }
    (list, fine)
}

/// Appends a number in eight bytes.
fn put(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Appends two variances, each as its numerator and its denominator.
fn put_variances(out: &mut Vec<u8>, v: &[(u64, u64); 2]) {
    put(out, v[0].0);
    put(out, v[0].1);
    put(out, v[1].0);
    put(out, v[1].1);
}

fn put_sizes(out: &mut Vec<u8>, sizes: &[Size]) {
    for a in 0..sizes.len() {
        put(out, u64::from(sizes[a].size));
        put(out, sizes[a].count as u64);
        put_variances(out, &sizes[a].noise);
    }
}

fn put_estimates(out: &mut Vec<u8>, estimates: &Estimates) {
    match estimates {
        Estimates::Every { size, beta } => {
            put(out, 1);
            put(out, u64::from(*size));
            put(out, beta[0] as u64);
            put(out, beta[1] as u64);
            put(out, beta[2] as u64);
        }
        Estimates::Family { sizes, fixed } => {
            put(out, 2);
            put(out, u64::from(*fixed));
            put_sizes(out, sizes);
        }
    }
}

fn put_table(out: &mut Vec<u8>, table: &[u64]) {
    for a in 0..table.len() {
        put(out, table[a]);
    }
}

fn put_test(out: &mut Vec<u8>, test: &Test) {
    match test {
        Test::Matched { bound, over, cells, table } => {
            put(out, 1);
            put(out, *bound);
            put(out, *over);
            put(out, *cells);
            put_table(out, table);
        }
        Test::Own { ln_mz, nom, tilt, off, nb } => {
            put(out, 2);
            put(out, *ln_mz);
            put(out, *nom);
            put(out, *tilt as u64);
            put(out, *off as u64);
            put(out, u64::from(*nb));
        }
        Test::None => put(out, 3),
    }
}

impl Row {
    /// A row of group estimates with parameters of the caller's, for a crate that runs its own test on the rests: T of
    /// N, pieces of variance piece / 256 in each part, and for each entry of sizes (size, count, noise) the groups of
    /// that many parties (every group of the size if count is 0, else count of them drawn by a hash) with noise of
    /// variance noise / 256 in each part. A group of one party is its own estimate. It has no local test, no key check
    /// and no sessions.
    pub fn groups(t: u16, n: u16, piece: [u64; 2], sizes: &[(u16, usize, [u64; 2])]) -> Option<Row> {
        let (list, fine) = sizes_of(n, sizes);
        // N > T, so that every pair of parties holds a piece in common and pair keys are secret; and at most nine
        // holders of a piece in a signer set, the length of the table of scales.
        if !fine || t < 2 || t >= n || n > 63 || !fits(piece) || list.is_empty() || (n - t + 1).min(t) > 9 {
            return None;
        }
        Some(Row {
            form: 3,
            t,
            n,
            f: t - 1,
            family: 0,
            grid: 0,
            piece: [(piece[0], 256), (piece[1], 256)],
            noise: [(1, 1), (1, 1)],
            estimates: Estimates::Family { sizes: list, fixed: 24 },
            test: Test::None,
            variance: 1 << 20,
            bits: 10,
            hidden: 1 << 14,
            attempts: 1,
            proved: false,
        })
    }
    /// The row of a form (1 for the ramp, 2 for group estimates) for T of N parties, with every holder set (family 0)
    /// or a family of that many holder sets, if there is one. The ramp has rows on matched tables alone, so it has
    /// none if matched is false. The search for group estimates does not read matched.
    pub fn find_form(form: u8, t: u16, n: u16, family: usize, matched: bool) -> Option<Row> {
        let mut found = None;
        let all = rows();
        for a in 0..all.len() {
            let r = &all[a];
            let kind = matches!(r.test, Test::Matched { .. });
            if r.form == form && r.t == t && r.n == n && r.family == family && (form == 2 || kind == matched)
            {
                found = Some(r.clone());
            }
        }
        found
    }
    /// The ramp's row on a matched table for T of N, with every holder set (family 0) or a family of that many.
    pub fn find(t: u16, n: u16, family: usize) -> Option<Row> {
        Row::find_form(1, t, n, family, true)
    }
    /// The five bytes that name the row in a group record: the form, T, N, whether the holder sets are a family, and
    /// whether the test matches moments.
    pub(crate) fn name(&self) -> [u8; 5] {
        let matched = matches!(self.test, Test::Matched { .. });
        [self.form, self.t as u8, self.n as u8, u8::from(self.family != 0), u8::from(matched)]
    }
    /// The row that five bytes name. A row of a caller's own parameters has no name and is not found.
    pub(crate) fn named(b: &[u8]) -> Option<Row> {
        if b.len() < 5 {
            return None;
        }
        let all = rows();
        let mut found = None;
        for a in 0..all.len() {
            if all[a].name()[..] == b[..5] {
                found = Some(all[a].clone());
            }
        }
        found
    }
    /// The digest of every number of the row, which a record carries, so that a record loads under its own row alone.
    pub(crate) fn digest(&self) -> crate::Digest {
        let mut out = self.name().to_vec();
        put(&mut out, u64::from(self.f));
        put(&mut out, self.family as u64);
        put(&mut out, u64::from(self.grid));
        put(&mut out, self.variance);
        put(&mut out, u64::from(self.bits));
        put(&mut out, self.hidden);
        put(&mut out, self.attempts as u64);
        put_variances(&mut out, &self.piece);
        put_variances(&mut out, &self.noise);
        put_estimates(&mut out, &self.estimates);
        put_test(&mut out, &self.test);
        labels::row(&out)
    }
    /// N, the number of parties.
    pub fn parties(&self) -> usize {
        self.n.into()
    }
    /// T, the number of signers.
    pub fn signers(&self) -> usize {
        self.t.into()
    }
    /// The corrupt parties that the row is made for.
    pub fn corrupt(&self) -> usize {
        self.f.into()
    }
    /// The attempts of a session.
    pub fn attempts(&self) -> usize {
        self.attempts
    }
    /// The number of holder sets of a family, or 0 for every set of N - T + 1 parties.
    pub fn family(&self) -> usize {
        self.family
    }
    /// What covers a key of the row: Theorem 2 for a ramp row on a matched table that meets its conditions, the theorem
    /// on group estimates for the four rows of this form, or nothing. A dealt key, also one loaded by
    /// parts::load_checking, has the cover of its row under the rules of proofs/rime-wider-dealt.md.
    pub fn cover(&self) -> Cover {
        match (self.proved, self.form, &self.test) {
            (false, _, _) => Cover::Outside,
            (true, 1, Test::Matched { .. }) => Cover::Theorem,
            (true, _, _) => Cover::Groups,
        }
    }
    /// Whether the row has a local test and a key check.
    pub(crate) fn tested(&self) -> bool {
        !matches!(self.test, Test::None)
    }
    /// g = N - T + 1, the holders of a piece.
    pub(crate) fn g(&self) -> u16 {
        self.n - self.t + 1
    }
    /// L, the least common multiple of the counts of a piece's holders in a signer set.
    pub(crate) fn lcm(&self) -> i64 {
        lcm(self.g().min(self.t))
    }
    /// Bytes of one padded commitment.
    pub(crate) fn padded_len(&self) -> usize {
        32 * self.bits as usize * K
    }
    /// Bytes of the fraction phi in a record.
    pub(crate) fn fraction_len(&self) -> usize {
        32 * self.grid as usize * (L + K)
    }
}
