//! Parameters: the rows of Table 5 of proofs/pingo.md, the numbers that follow from a row, and the
//! entries of a proof (Table 2).
use glaze::fixed;

/// The format of the signature.
pub const FORMAT: glaze::params::Format = glaze::params::Format::MlDsa65;
/// Rows of the matrix.
pub const K: usize = FORMAT.k();
/// Columns of the matrix.
pub const L: usize = FORMAT.l();
/// The weight of a challenge.
pub const TAU: usize = FORMAT.tau();
/// The width of a cell.
pub const CELL: i64 = 8184;
/// q of ML-DSA.
pub const Q: i64 = 8_380_417;
/// The dimension of a latent.
pub const DIM: usize = 257;
/// Bits of a score: scores are integers modulo 2^13, in the unit delta = ln 2 / 256.
pub const SCORE_BITS: usize = 13;
/// Bits after the point of the committed direction.
pub const DIRECTION_BITS: u32 = 13;
/// Bits of u, of the shift and of the rank.
pub const RANK_BITS: u32 = 32;
/// Bits after the point of the radius in the relation.
pub const RADIUS_BITS: u32 = 12;
/// Bits after the point of the rotation in the relation.
pub const ROTATION_BITS: u32 = 24;
/// A piece of the mask of an entry of size m has the step 2^(m + STEP_BITS).
pub const STEP_BITS: u32 = 43;
/// Shells of the radius.
pub const SHELLS: usize = 16;
/// M p_l for M = 2^32 and the tail chance p_l at which shell l begins.
pub const TAILS: [u64; SHELLS] = [
    1 << 32,
    3 << 30,
    1 << 31,
    3 << 29,
    1 << 30,
    5 << 27,
    3 << 27,
    3 << 26,
    3 << 25,
    5 << 23,
    1 << 24,
    1 << 22,
    1 << 19,
    1 << 15,
    1 << 9,
    1,
];
/// The upper end of each shell, times 2^12 and rounded up.
pub const ENDS: [i64; SHELLS] = [
    63636, 65579, 66504, 67542, 68525, 69432, 70491, 71416, 72454, 73427, 74743, 76474, 78477, 81068, 84377,
    98377,
];
/// The most attempts of a pool.
pub const MOST_ATTEMPTS: usize = 1 << 16;
/// The most signers.
pub const MOST_SIGNERS: usize = 17;

/// Entries of a leaf: the direction and u.
pub const LEAF: usize = 258;
/// Entries that a proof adds to its leaf.
pub const LATER: usize = 53;
/// All entries of a proof.
pub const ENTRIES: usize = LEAF + LATER;
/// Coefficients of kappa that travel.
pub const KAPPA: usize = 128;
/// The size of a coefficient of kappa.
pub const KAPPA_SIZE: u8 = 14;
/// Field values of a folding, and its field masks.
pub const FOLD: usize = 19;

/// Places of the entries.
pub mod at {
    /// u.
    pub const U: usize = 257;
    /// The wrap w.
    pub const WRAP: usize = 258;
    /// The shell bits e_1 to e_15.
    pub const SHELL: usize = 259;
    /// The radius.
    pub const RADIUS: usize = 274;
    /// The pad.
    pub const PAD: usize = 275;
    /// The product psi.
    pub const PRODUCT: usize = 276;
    /// The gap eta.
    pub const GAP: usize = 277;
    /// The 13 halves.
    pub const HALVES: usize = 278;
    /// The carry w'.
    pub const CARRY: usize = 291;
    /// Three squares for (R1), four for (R3), three for each of (R4), (R5) and (R6), and y_1, y_2, z for (R9).
    pub const SQUARES: usize = 292;
}

const fn sizes() -> [u8; ENTRIES] {
    let mut out = [0u8; ENTRIES];
    let mut i = 0;
    while i < DIM {
        out[i] = 9;
        i += 1;
    }
    out[at::U] = 31;
    out[at::RADIUS] = 15;
    out[at::PAD] = 19;
    out[at::PRODUCT] = 57;
    out[at::GAP] = 63;
    let squares = [9, 9, 9, 31, 16, 16, 16, 15, 15, 15, 11, 11, 11, 11, 11, 11, 63, 32, 33];
    let mut j = 0;
    while j < 19 {
        out[at::SQUARES + j] = squares[j];
        j += 1;
    }
    out
}

/// The size m of each entry.
pub const SIZES: [u8; ENTRIES] = sizes();

/// The centre of entry i.
pub const fn centre(i: usize) -> i128 {
    if i == at::U {
        1 << (RANK_BITS - 1)
    } else if i == at::RADIUS {
        1 << 16
    } else if i == at::PAD {
        1 << 19
    } else if i == at::CARRY {
        1
    } else {
        0
    }
}

/// One supported setting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    /// T, the signers of a set.
    pub t: usize,
    /// N, the parties.
    pub n: usize,
    /// f, the corrupt parties borne.
    pub f: usize,
    /// T', the active signers of a block. The key is made for T' of N.
    pub active: usize,
    /// The total deviation of the first part of the nonce over the active signers.
    pub dev1: i64,
    /// The total deviation of the second part, with the rounding of the cells.
    pub dev2: i64,
    /// B in units of 10^-4.
    pub b: i64,
    /// The level Lambda in hundredths of a nat.
    pub level: i64,
    /// n_E, the length of the chain of fair bits.
    pub chain: usize,
}

/// The rows on a ramp key.
pub const ROWS: [Row; 10] = [
    Row { t: 5, n: 5, f: 2, active: 3, dev1: 115_000, dev2: 20_250, b: 658, level: 107, chain: 12 },
    Row { t: 5, n: 7, f: 2, active: 3, dev1: 115_000, dev2: 20_250, b: 696, level: 114, chain: 12 },
    Row { t: 5, n: 7, f: 2, active: 5, dev1: 115_000, dev2: 20_250, b: 427, level: 90, chain: 12 },
    Row { t: 5, n: 9, f: 2, active: 3, dev1: 115_000, dev2: 20_250, b: 716, level: 117, chain: 12 },
    Row { t: 7, n: 10, f: 3, active: 4, dev1: 117_500, dev2: 20_750, b: 845, level: 160, chain: 14 },
    Row { t: 7, n: 10, f: 3, active: 7, dev1: 115_000, dev2: 20_250, b: 460, level: 115, chain: 12 },
    Row { t: 9, n: 13, f: 4, active: 7, dev1: 117_500, dev2: 20_750, b: 616, level: 154, chain: 13 },
    Row { t: 9, n: 13, f: 4, active: 9, dev1: 117_500, dev2: 20_500, b: 475, level: 135, chain: 13 },
    Row { t: 13, n: 19, f: 6, active: 13, dev1: 117_500, dev2: 21_250, b: 495, level: 169, chain: 14 },
    Row { t: 17, n: 25, f: 8, active: 17, dev1: 117_500, dev2: 21_750, b: 516, level: 202, chain: 15 },
];

/// The row for T of N with this many active signers, if there is one.
pub fn row(t: usize, n: usize, active: usize) -> Option<Row> {
    for i in 0..ROWS.len() {
        if ROWS[i].t == t && ROWS[i].n == n && ROWS[i].active == active {
            return Some(ROWS[i]);
        }
    }
    None
}

/// C(n, k) for small n.
pub fn choose(n: usize, k: usize) -> usize {
    let mut out = 1;
    for j in 0..k {
        out = out * (n - j) / (j + 1);
    }
    out
}

impl Row {
    /// The different active sets of a signer set, called turns: T, or one if all signers are active.
    pub fn turns(&self) -> usize {
        if self.active == self.t { 1 } else { self.t }
    }

    /// The places of the active signers of a turn, in cyclic order from the turn's number. The first f + 1 are the
    /// keepers.
    pub fn actives(&self, turn: usize) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.active);
        for a in 0..self.active {
            out.push((turn + a) % self.t);
        }
        out
    }

    /// The row as bytes, for the key's identifier.
    pub fn bytes(&self) -> [u8; 72] {
        let all = [
            self.t as i64,
            self.n as i64,
            self.f as i64,
            self.active as i64,
            self.dev1,
            self.dev2,
            self.b,
            self.level,
            self.chain as i64,
        ];
        let mut out = [0u8; 72];
        for i in 0..9 {
            out[8 * i..8 * i + 8].copy_from_slice(&all[i].to_le_bytes());
        }
        out
    }
}

/// ln 2 with 126 bits after the point, rounded.
pub const LN2_WIDE: i128 = 58_966_440_806_378_323_534_486_035_691_038_621_100;

/// The numbers that follow from a row.
#[derive(Clone, Copy, Debug)]
pub struct Derived {
    /// The row.
    pub row: Row,
    /// B on the scale 2^14 / delta of kappa, rounded down.
    pub b: i64,
    /// The first score of the window.
    pub low: u16,
    /// The first score past the window.
    pub high: u16,
    /// What 256 J_2 gives way to when all bits of the chain are ones.
    pub far: u16,
    /// 2^62 b^2 / (scale^2 delta) = 2^26 b^2 ln 2, rounded to nearest.
    pub half: i128,
    /// 2^63 / delta times the tolerance delta + 0.0226 B + 10^-5, rounded down.
    pub tolerance: i128,
    /// An entry of size m travels in m + extra bits.
    pub extra: u32,
}

/// ceil(x / (100 delta)) for x in hundredths of a nat. The quotient is never an integer.
fn steps(hundredths: i64) -> u16 {
    (fixed::mul_div(256 * hundredths as i128, 1 << 100, 100 * (LN2_WIDE >> 26)) + 1) as u16
}

/// Derives the numbers of a row.
pub fn derive(row: &Row) -> Derived {
    // The scale 2^22 / ln 2 with 64 bits after the point.
    let scale = fixed::mul_div(1 << 110, 1 << 102, LN2_WIDE);
    let b = ((scale * row.b as i128 / 10_000) >> 64) as i64;
    let b2 = b as i128 * b as i128;
    let (low, high) = (steps(row.level), steps(row.level + 600));
    let far = ((low + high + 2 * (4096 - 128) + 256) / 512) * 256;
    let half = fixed::mul_shift(b2, LN2_WIDE, 100);
    // 2^63 (1 + 0.0226 b / 2^14 + 10^-5 256 / ln 2), with 20 more bits until the end.
    let tolerance = ((1i128 << 83)
        + fixed::mul_div(226 * b as i128, 1 << 69, 10_000)
        + fixed::mul_div(1 << 91, 1 << 109, 100_000 * (LN2_WIDE >> 17)))
        >> 20;
    let sets = choose(row.t - 1, row.f) as u64;
    // The least e with 4^e above (9 * 2.86)^2 times the count of sets.
    let mut e = 0;
    while 10_000u64 << (2 * e) <= 2574 * 2574 * sets {
        e += 1;
    }
    Derived { row: *row, b, low, high, far, half, tolerance, extra: STEP_BITS + 1 + e }
}

impl Derived {
    /// The bits in which an entry of size m travels.
    pub fn bits(&self, m: u8) -> u32 {
        m as u32 + self.extra
    }

    /// Whether a sum of scores and a coin, modulo 2^13, lies in the window.
    pub fn in_window(&self, v: u32) -> bool {
        let v = v % (1 << SCORE_BITS);
        self.low as u32 <= v && v < self.high as u32
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derived_numbers_match_floats() {
        let delta = core::f64::consts::LN_2 / 256.0;
        for r in ROWS.iter() {
            let d = derive(r);
            let unit = 16384.0 / delta;
            assert_eq!(d.b, (r.b as f64 / 1e4 * unit) as i64);
            assert_eq!(d.low as f64, (r.level as f64 / 100.0 / delta).ceil());
            assert_eq!(d.high as f64, ((r.level as f64 / 100.0 + 6.0) / delta).ceil());
            let far = 256.0 * (((d.low as f64 + d.high as f64) / 2.0 + 4096.0 - 128.0) / 256.0).round();
            assert_eq!(d.far as f64, far);
            let b = d.b as f64 / unit;
            let near = |x: i128, y: f64| (x as f64 / y - 1.0).abs() < 1e-14;
            assert!(near(d.half, 2f64.powi(62) * b * b / delta));
            assert!(near(d.tolerance, 2f64.powi(63) * (delta + 0.0226 * b + 1e-5) / delta));
        }
        let extra = |t, n, a| derive(&row(t, n, a).unwrap()).extra;
        assert_eq!(
            [extra(5, 7, 3), extra(7, 10, 4), extra(9, 13, 7), extra(13, 19, 13), extra(17, 25, 17)],
            [50, 51, 52, 54, 56]
        );
        assert_eq!(at::SQUARES + 19, ENTRIES);
    }
}
