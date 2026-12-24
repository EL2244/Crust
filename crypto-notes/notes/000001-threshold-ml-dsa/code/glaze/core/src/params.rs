//! Parameters: the verifier's format, the prime of the scores, the unit, and one row for each supported setting
//! (specs/glaze.md, Tables 1 and 3; proofs/glaze.md, Tables 3, 3b and 3e).
use crate::fixed;
use crate::fixed::ONE;
use mldsa::params::Set;

/// q of ML-DSA.
pub const Q: i64 = 8_380_417;
/// The prime of scores and shares: 240 q 2^13 + 1, of 44 bits.
pub const P: u64 = 240 * 8_380_417 * 8192 + 1;
/// Units of a score in ln 2: a score unit is ln 2 / (3 * 2^37) nat.
pub const UNITS_PER_LN2: u64 = 3 << 37;
/// Units of a score in a nat, 3 * 2^37 / ln 2, with NAT_BITS bits after the point (120 bits in all), rounded.
pub const UNITS_PER_NAT: i128 = 719_126_489_148_627_781_855_033_222_098_769_391;
/// Bits after the point of UNITS_PER_NAT.
pub const NAT_BITS: u32 = 80;
/// ln 2 with INVERSE_BITS bits after the point, rounded.
const LN2_WIDE: i128 = 58_966_440_806_378_323_534_486_035_691_038_621_100;
/// Bits after the point of the inverse of a row's scale.
pub const INVERSE_BITS: u32 = 126;
/// The cut of the inner product: 9^6.
pub const CUT: i64 = 531_441;
/// Bits after the point of the radius in the relation.
pub const RADIUS_BITS: u32 = 10;
/// Bits after the point of the committed direction: a = round(2^12 a^).
pub const DIRECTION_BITS: u32 = 12;
/// The slack of the proved score in units: ten balanced digits in base 9 and one digit of weight 99,514,690, that is
/// H_10 + 4 * 99,514,690 = 2,141,450,960 units, about 0.0036 nat.
pub const SLACK_UNITS: i64 = 1_743_392_200 + 4 * 99_514_690;
/// The width of the window, in hundredths of a nat: 3.5.
pub const WINDOW_HUNDREDTHS: i64 = 350;
/// The deviation of the score's dither, 2^-14 nat.
pub const DITHER_LOG2: u32 = 14;

/// The verifier that the group signs for: the format of its key and signatures. Both formats have q, gamma1 = 2^19
/// and gamma2 = (q - 1) / 32 in common.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// ML-DSA-65: (k, l) = (6, 5), tau = 49, beta = 196, omega = 55.
    MlDsa65,
    /// ML-DSA-87: (k, l) = (8, 7), tau = 60, beta = 120, omega = 75.
    MlDsa87,
}

impl Format {
    /// The name of the parameter set, as FIPS 204 writes it.
    pub const fn name(self) -> &'static str {
        match self {
            Format::MlDsa65 => "ML-DSA-65",
            Format::MlDsa87 => "ML-DSA-87",
        }
    }

    /// The parameter set of FIPS 204.
    pub const fn set(self) -> Set {
        match self {
            Format::MlDsa65 => Set::MlDsa65,
            Format::MlDsa87 => Set::MlDsa87,
        }
    }

    /// Rows of A: polynomials of the second part of a key or nonce, and of the commitment.
    pub const fn k(self) -> usize {
        self.set().params().k
    }

    /// Columns of A: polynomials of the first part of a key or nonce, and of the response.
    pub const fn l(self) -> usize {
        self.set().params().l
    }

    /// Nonzero coefficients of a challenge.
    pub const fn tau(self) -> usize {
        self.set().params().tau
    }

    /// beta = tau eta: the verifier takes it off gamma1 in the bound on the response.
    pub const fn beta(self) -> i64 {
        self.set().params().beta as i64
    }

    /// The most ones that a hint may hold.
    pub const fn omega(self) -> usize {
        self.set().params().omega
    }

    /// The deviation c of Rime's smoothing bound (32 c^2, c^2) on the two parts of a key and nonce in this format:
    /// 1,183 at ML-DSA-65 and 941 at ML-DSA-87.
    pub const fn smoothing(self) -> i64 {
        match self {
            Format::MlDsa65 => 1183,
            Format::MlDsa87 => 941,
        }
    }

    /// The bound on the spread of |c(zeta)|^2 over the roots for an admissible challenge, in hundredths: 44.76 at
    /// ML-DSA-65 and 54.9 at ML-DSA-87, each of which admits about one challenge in five.
    pub const fn spread_hundredths(self) -> i64 {
        match self {
            Format::MlDsa65 => 4476,
            Format::MlDsa87 => 5490,
        }
    }
}

/// The widths rho of Glaze's key on ML-DSA-65 in thousandths: (7.2, 1.475).
pub const WIDTHS_65: [i64; 2] = [7200, 1475];
/// The widths of Rime-87's key in thousandths: (1.0, 0.663).
pub const WIDTHS_RIME_87: [i64; 2] = [1000, 663];
/// The widths (1.0, 1.0) in thousandths, of ML-KEM's error law, for a key in ML-DSA-87's format.
pub const WIDTHS_ONE_87: [i64; 2] = [1000, 1000];

/// One supported setting: a format, T of N, the number of parties that sign, and the numbers that follow.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    /// The verifier.
    pub format: Format,
    /// The threshold T.
    pub t: usize,
    /// Parties.
    pub n: usize,
    /// Parties in the signer set, T' with T <= T' <= N. With T' > T each signer answers with a smaller part of the key.
    pub signers: usize,
    /// The widths rho of the key on its two parts, in thousandths: a dealt piece has these deviations, and a group
    /// key's hidden piece keeps at least these.
    pub widths: [i64; 2],
    /// Total deviation of the first part of the nonce over the signers.
    pub dev1: i64,
    /// Total deviation of the second part over the signers, with the rounding of the cells.
    pub dev2: i64,
    /// B in ten-thousandths.
    pub b: i64,
    /// The level Lambda in thousandths of a nat.
    pub level: i64,
    /// The length of the chain of fair bits.
    pub chain: usize,
    /// Bits of a cell of the commitment: a cell is (q - 1) / 2^bits wide.
    pub cell_bits: u32,
    /// Attempts in a block: near the model's mean count per signature, or per joint pass on a centred row.
    pub per_block: usize,
    /// The row's number in the tables of specs/glaze-centred.md, for a key with a list of rows; else 0.
    pub number: u8,
    /// Total deviation of polynomial 0 of the second part on a centred row; else 0.
    pub dev0: i64,
    /// The least count of the public test of a file on a centred row; else 0.
    pub bar: i64,
}

impl Row {
    /// Whether the row steers by a centred row of the commitment.
    pub const fn centred(&self) -> bool {
        self.dev0 != 0
    }

    /// Whether the row's key is recentred by a public u_0: for N > T, from T = 13 on.
    pub const fn recentred(&self) -> bool {
        self.n > self.t && self.t >= 13
    }
}

/// A row of ML-DSA-65 with exactly T signers and cells of 10 bits; B in thousandths and Lambda in hundredths, as
/// printed.
#[allow(clippy::too_many_arguments)]
const fn row65(
    t: usize,
    n: usize,
    dev1: i64,
    dev2: i64,
    b: i64,
    level: i64,
    chain: usize,
    per_block: usize,
) -> Row {
    Row {
        format: Format::MlDsa65,
        t,
        n,
        signers: t,
        widths: WIDTHS_65,
        dev1,
        dev2,
        b: b * 10,
        level: level * 10,
        chain,
        cell_bits: 10,
        per_block,
        number: 0,
        dev0: 0,
        bar: 0,
    }
}

/// A row of ML-DSA-65 with Glaze's key and cells of 11 bits; B in ten-thousandths and Lambda in thousandths.
#[allow(clippy::too_many_arguments)]
const fn row65_cells11(
    t: usize,
    n: usize,
    signers: usize,
    dev1: i64,
    dev2: i64,
    b: i64,
    level: i64,
    chain: usize,
    per_block: usize,
) -> Row {
    Row {
        format: Format::MlDsa65,
        t,
        n,
        signers,
        widths: WIDTHS_65,
        dev1,
        dev2,
        b,
        level,
        chain,
        cell_bits: 11,
        per_block,
        number: 0,
        dev0: 0,
        bar: 0,
    }
}

/// A row of ML-DSA-87 with cells of 11 bits; B in ten-thousandths and Lambda in thousandths.
#[allow(clippy::too_many_arguments)]
const fn row87(
    widths: [i64; 2],
    t: usize,
    n: usize,
    signers: usize,
    dev1: i64,
    dev2: i64,
    b: i64,
    level: i64,
    chain: usize,
    per_block: usize,
) -> Row {
    Row {
        format: Format::MlDsa87,
        t,
        n,
        signers,
        widths,
        dev1,
        dev2,
        b,
        level,
        chain,
        cell_bits: 11,
        per_block,
        number: 0,
        dev0: 0,
        bar: 0,
    }
}

/// The rows of Table 1 of specs/glaze.md (ML-DSA-65, exactly T signers).
pub const ROWS: [Row; 12] = [
    row65(5, 7, 115_000, 20_250, 91, 200, 12, 8),
    row65(6, 9, 117_500, 20_750, 103, 244, 13, 12),
    row65(7, 10, 120_000, 21_250, 110, 279, 14, 18),
    row65(8, 12, 122_500, 22_000, 119, 321, 15, 28),
    row65(9, 13, 125_000, 22_500, 125, 356, 16, 41),
    row65(11, 15, 127_500, 23_500, 136, 426, 18, 90),
    row65(13, 19, 132_500, 24_250, 152, 515, 21, 249),
    row65(14, 20, 132_500, 24_750, 157, 552, 22, 375),
    row65(8, 8, 115_000, 20_500, 89, 241, 13, 12),
    row65(12, 12, 122_500, 22_000, 104, 342, 16, 35),
    row65(16, 16, 127_500, 23_250, 116, 439, 19, 100),
    row65(20, 20, 130_000, 24_500, 126, 531, 21, 296),
];

/// Rows on ML-DSA-87's verifier (ideas/test-hidden/glaze-87.md, ideas/test-hidden/glaze-more-signers.md): cells of 11 bits, no centred row, and
/// every polynomial of a part at one width. A signer set larger than T has a row of its own, whose Lambda counts
/// T' - 1 cheaters, which is conservative. B is rounded up to four digits and Lambda, from it, up to three.
pub const ROWS_87: [Row; 12] = [
    row87(WIDTHS_RIME_87, 5, 5, 5, 105_000, 18_500, 388, 856, 9, 3),
    row87(WIDTHS_RIME_87, 8, 8, 8, 105_000, 19_000, 468, 1280, 10, 4),
    row87(WIDTHS_RIME_87, 17, 17, 17, 110_000, 20_750, 619, 2456, 13, 13),
    row87(WIDTHS_RIME_87, 5, 7, 5, 105_000, 19_250, 473, 1041, 9, 3),
    row87(WIDTHS_RIME_87, 5, 7, 6, 105_000, 18_500, 393, 941, 9, 3),
    row87(WIDTHS_RIME_87, 5, 7, 7, 105_000, 18_250, 354, 913, 9, 3),
    row87(WIDTHS_RIME_87, 13, 19, 13, 112_500, 21_250, 808, 2781, 14, 18),
    row87(WIDTHS_RIME_87, 13, 19, 19, 105_000, 19_500, 466, 1975, 12, 8),
    row87(WIDTHS_RIME_87, 17, 25, 17, 120_000, 22_750, 908, 3565, 16, 47),
    row87(WIDTHS_RIME_87, 17, 25, 25, 107_500, 20_250, 496, 2418, 13, 12),
    row87(WIDTHS_ONE_87, 13, 19, 13, 115_000, 22_750, 1115, 3812, 17, 59),
    row87(WIDTHS_ONE_87, 17, 25, 17, 120_000, 23_750, 1287, 5006, 20, 228),
];

/// Rows on ML-DSA-65 beyond Table 1, for group keys: cells of 11 bits, no centred row, and signer sets of T to N. At
/// 17 of 25 exactly T signers would need B = 0.170, outside the proof's range, so that size is left out.
pub const ROWS_65_GROUPS: [Row; 7] = [
    row65_cells11(5, 7, 5, 120_000, 21_000, 862, 1890, 12, 7),
    row65_cells11(5, 7, 6, 117_500, 20_500, 690, 1642, 11, 6),
    row65_cells11(5, 7, 7, 115_000, 20_250, 613, 1567, 11, 5),
    row65_cells11(13, 19, 13, 130_000, 23_500, 1515, 5141, 21, 222),
    row65_cells11(13, 19, 19, 120_000, 21_250, 858, 3569, 16, 39),
    row65_cells11(17, 25, 18, 132_500, 24_000, 1399, 5583, 22, 372),
    row65_cells11(17, 25, 25, 122_500, 22_000, 931, 4435, 19, 95),
];

/// The row of Table 1 (ML-DSA-65, cells of 10 bits) for T of N with T signers, if there is one.
pub fn row(t: usize, n: usize) -> Option<Row> {
    find(Format::MlDsa65, t, n, t, WIDTHS_65, 10)
}

/// The row for a format, T of N, T' signers, a key's widths and cells of the given bits, if there is one.
pub fn find(
    format: Format,
    t: usize,
    n: usize,
    signers: usize,
    widths: [i64; 2],
    cell_bits: u32,
) -> Option<Row> {
    let (sizes, mut found) = ([t, n, signers], None);
    find_in(&ROWS, format, sizes, widths, cell_bits, &mut found);
    find_in(&ROWS_87, format, sizes, widths, cell_bits, &mut found);
    find_in(&ROWS_65_GROUPS, format, sizes, widths, cell_bits, &mut found);
    found
}

/// Keeps the row of this table that fits. No two rows of the three tables fit one request.
fn find_in(
    rows: &[Row],
    format: Format,
    sizes: [usize; 3],
    widths: [i64; 2],
    cell_bits: u32,
    found: &mut Option<Row>,
) {
    for i in 0..rows.len() {
        let r = rows[i];
        if r.format == format
            && [r.t, r.n, r.signers] == sizes
            && r.widths == widths
            && r.cell_bits == cell_bits
        {
            *found = Some(r);
        }
    }
}

/// A public number of nats with 64 bits after the point, as score units, rounded to the nearest.
pub fn units_of_nats(x: i128) -> i64 {
    let u = fixed::mul_div(x, UNITS_PER_LN2 as i128 * 2, fixed::LN2);
    ((u + (u > 0) as i128 - (u < 0) as i128) / 2) as i64
}

/// The numbers that follow from a row.
#[derive(Clone, Copy, Debug)]
pub struct Derived {
    /// The verifier.
    pub format: Format,
    /// The width of a cell, (q - 1) / 2^cell_bits.
    pub cell: i64,
    /// Bits of a cell.
    pub cell_bits: u32,
    /// The integer multiplier m0 = ceil(70.2 B).
    pub m0: i64,
    /// The scale S of kappa, varsigma and B: 9^6 6 / (m0 ln 2), in fixed point.
    pub scale: i128,
    /// 1 / S with INVERSE_BITS bits after the point, within a relative 2^-106, for a party's nonce and score.
    pub inverse_scale: i128,
    /// B on that scale, rounded down.
    pub b: i64,
    /// B^2 / 2 in nats, with B = b / scale, in fixed point.
    pub half_b2: i128,
    /// B^2 / 2 in score units.
    pub half_b2_units: i64,
    /// The level in score units.
    pub level: i64,
    /// The width of the window in score units.
    pub window: i64,
    /// The slack of the proved score in units.
    pub slack: i64,
    /// Per-party variances of the two parts of the nonce, as fractions (numerator, denominator).
    pub var1: (i64, i64),
    /// The same for the second part, less the rounding of the cells.
    pub var2: (i64, i64),
    /// The same for polynomial 0 of the second part: its own on a centred row, else var2.
    pub var0: (i64, i64),
}

/// Derives the numbers of a row.
pub fn derive(r: &Row) -> Derived {
    let m0 = (702 * r.b + 99_999) / 100_000;
    let scale = fixed::div((CUT * 6) as i128 * ONE, m0 as i128 * fixed::LN2);
    let b = fixed::mul(scale, (r.b as i128 * ONE) / 10_000) >> fixed::FRAC;
    let b = b as i64;
    let bq = fixed::div(b as i128 * ONE, scale);
    let half_b2 = fixed::mul(bq, bq) / 2;
    let t = r.signers as i64;
    let cell = (Q - 1) >> r.cell_bits;
    // The rounding of a cell has variance cell^2 / 12 on the second part.
    let var2 = (r.dev2 * r.dev2 * 12 - t * cell * cell, 12 * t);
    let var0 = if r.centred() { (r.dev0 * r.dev0 * 12 - t * cell * cell, 12 * t) } else { var2 };
    Derived {
        format: r.format,
        cell,
        cell_bits: r.cell_bits,
        m0,
        scale,
        inverse_scale: fixed::mul_div(LN2_WIDE, m0 as i128, (CUT * 6) as i128),
        b,
        half_b2,
        half_b2_units: units_of_nats(half_b2),
        level: units_of_nats((r.level as i128 * ONE) / 1000),
        window: units_of_nats((WINDOW_HUNDREDTHS as i128 * ONE) / 100),
        slack: SLACK_UNITS,
        var1: (r.dev1 * r.dev1, t),
        var2,
        var0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p_is_prime_and_derived_values_are_sane() {
        // Trial division by every odd number up to the square root, about 2^22.
        let mut d = 3u64;
        while d * d <= P {
            assert!(!P.is_multiple_of(d), "{d}");
            d += 2;
        }
        let r = row(5, 7).unwrap();
        let x = derive(&r);
        assert_eq!(x.m0, 7);
        assert!(x.b < 1 << 16 && x.b > 50_000, "{}", x.b);
        // One nat is 3 2^37 / ln 2 units.
        assert_eq!(units_of_nats(ONE), 594_847_489_797);
    }

    #[test]
    fn rows_87_have_their_format_and_cells() {
        for r in ROWS_87.iter() {
            let x = derive(r);
            assert_eq!(x.cell, 4092);
            assert_eq!(x.format.k(), 8);
            assert!(x.b < 1 << 16 && x.b > 50_000, "{}", x.b);
            assert!(r.signers >= r.t && r.signers <= r.n);
            assert!(find(r.format, r.t, r.n, r.signers, r.widths, 11).is_some());
        }
        assert_eq!(derive(&row(8, 8).unwrap()).cell, 8184);
        for r in ROWS_65_GROUPS.iter() {
            assert_eq!((r.format, r.cell_bits), (Format::MlDsa65, 11));
            assert!(r.signers >= r.t && r.signers <= r.n);
            assert!(find(r.format, r.t, r.n, r.signers, r.widths, 11).is_some());
        }
        assert_eq!(Format::MlDsa87.spread_hundredths(), 5490);
    }

    /// LN2_WIDE is the rounded sum of 2^126 / (k 2^k), and UNITS_PER_NAT ln 2 lies within (ln 2) / 2 of 3 * 2^117 while
    /// its neighbours do not.
    #[test]
    fn wide_constants_are_rounded() {
        let (mut whole, mut parts) = (0i128, 0f64);
        for k in 1..200i128 {
            let top = if k <= 126 { 1i128 << (126 - k) } else { 0 };
            whole += top / k;
            parts += if k <= 126 { (top % k) as f64 } else { 2f64.powi(126 - k as i32) } / k as f64;
        }
        assert_eq!(whole + parts.round() as i128, LN2_WIDE);
        let off = |u: i128| fixed::mul_shift(u, LN2_WIDE, 120) - ((UNITS_PER_LN2 as i128) << (NAT_BITS + 6));
        assert!(off(UNITS_PER_NAT).abs() < 22 && off(UNITS_PER_NAT + 1) > 23 && off(UNITS_PER_NAT - 1) < -23);
        for r in ROWS.iter().chain(ROWS_87.iter()).chain(ROWS_65_GROUPS.iter()) {
            let d = derive(r);
            assert!((fixed::mul_shift(d.scale, d.inverse_scale, INVERSE_BITS) - ONE).abs() <= 1);
        }
    }

    #[test]
    fn the_argument_proves_the_slack() {
        for r in ROWS.iter().chain(ROWS_87.iter()).chain(ROWS_65_GROUPS.iter()) {
            assert_eq!(derive(r).slack, glaze_proof::relation::SLACK, "{} of {}", r.t, r.n);
        }
    }
}
