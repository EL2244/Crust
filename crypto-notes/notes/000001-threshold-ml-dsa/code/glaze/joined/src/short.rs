//! The test of shortness, the approximate range proof of [Lyubashevsky, Nguyen and Plancon, ePrint 2022/284] with wide
//! Gaussian coefficients: z = y + G a for a hashed matrix G, kept by rejection, and short only if a is a short vector
//! or a fraction of denominator 6 at most. A dropped trial stays secret, its matrix too, so all steps of a trial run
//! in fixed time. Only the count of trials and the counts and places of second draws show.
use crate::form::Test;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::normal::{self, Rounder};
use mldsa::keccak::Stream;

/// Entries of the direction.
pub const DIM: usize = 257;
/// A prover refuses after so many trials.
pub const TRIALS: usize = 1 << 12;
/// floor(2^126 ln 2).
const LN2: i128 = 58_966_440_806_378_323_534_486_035_691_038_621_099;
/// Bits after the point of an exponent, and of a chance.
const EXPONENT: u32 = 100;
const CHANCE: u32 = 120;
/// Terms of the series of the exponential.
const TERMS: i128 = 28;

/// Running sums over the sizes 0 to 190 of the discrete Gaussian of deviation 32, among 2^31 words: floor(2^31 p_0),
/// then floor(2^32 p_x). A further bit gives the sign, and the 100 words past the last sum are drawn again.
pub const SIZES: [u32; 191] = [
    26_772_563,
    80_291_550,
    133_732_198,
    187_042_535,
    240_170_969,
    293_066_441,
    345_678_568,
    397_957_789,
    449_855_505,
    501_324_212,
    552_317_634,
    602_790_846,
    652_700_391,
    702_004_392,
    750_662_655,
    798_636_765,
    845_890_173,
    892_388_275,
    938_098_483,
    982_990_287,
    1_027_035_306,
    1_070_207_332,
    1_112_482_364,
    1_153_838_632,
    1_194_256_613,
    1_233_719_039,
    1_272_210_893,
    1_309_719_399,
    1_346_234_002,
    1_381_746_342,
    1_416_250_217,
    1_449_741_543,
    1_482_218_303,
    1_513_680_492,
    1_544_130_055,
    1_573_570_819,
    1_602_008_421,
    1_629_450_230,
    1_655_905_269,
    1_681_384_126,
    1_705_898_871,
    1_729_462_962,
    1_752_091_156,
    1_773_799_414,
    1_794_604_808,
    1_814_525_425,
    1_833_580_274,
    1_851_789_192,
    1_869_172_749,
    1_885_752_157,
    1_901_549_182,
    1_916_586_053,
    1_930_885_377,
    1_944_470_057,
    1_957_363_213,
    1_969_588_102,
    1_981_168_047,
    1_992_126_367,
    2_002_486_309,
    2_012_270_987,
    2_021_503_324,
    2_030_205_997,
    2_038_401_385,
    2_046_111_526,
    2_053_358_070,
    2_060_162_245,
    2_066_544_820,
    2_072_526_074,
    2_078_125_769,
    2_083_363_130,
    2_088_256_820,
    2_092_824_927,
    2_097_084_950,
    2_101_053_790,
    2_104_747_741,
    2_108_182_486,
    2_111_373_096,
    2_114_334_031,
    2_117_079_142,
    2_119_621_676,
    2_121_974_284,
    2_124_149_029,
    2_126_157_395,
    2_128_010_301,
    2_129_718_111,
    2_131_290_651,
    2_132_737_223,
    2_134_066_618,
    2_135_287_135,
    2_136_406_597,
    2_137_432_370,
    2_138_371_377,
    2_139_230_118,
    2_140_014_687,
    2_140_730_792,
    2_141_383_768,
    2_141_978_600,
    2_142_519_936,
    2_143_012_107,
    2_143_459_141,
    2_143_864_781,
    2_144_232_501,
    2_144_565_520,
    2_144_866_819,
    2_145_139_153,
    2_145_385_066,
    2_145_606_905,
    2_145_806_831,
    2_145_986_832,
    2_146_148_737,
    2_146_294_222,
    2_146_424_825,
    2_146_541_954,
    2_146_646_896,
    2_146_740_828,
    2_146_824_823,
    2_146_899_858,
    2_146_966_824,
    2_147_026_531,
    2_147_079_713,
    2_147_127_037,
    2_147_169_107,
    2_147_206_470,
    2_147_239_621,
    2_147_269_005,
    2_147_295_025,
    2_147_318_044,
    2_147_338_388,
    2_147_356_350,
    2_147_372_194,
    2_147_386_155,
    2_147_398_446,
    2_147_409_255,
    2_147_418_752,
    2_147_427_088,
    2_147_434_398,
    2_147_440_802,
    2_147_446_407,
    2_147_451_308,
    2_147_455_589,
    2_147_459_324,
    2_147_462_580,
    2_147_465_416,
    2_147_467_884,
    2_147_470_029,
    2_147_471_891,
    2_147_473_507,
    2_147_474_907,
    2_147_476_119,
    2_147_477_168,
    2_147_478_074,
    2_147_478_856,
    2_147_479_531,
    2_147_480_112,
    2_147_480_612,
    2_147_481_042,
    2_147_481_411,
    2_147_481_728,
    2_147_482_000,
    2_147_482_233,
    2_147_482_432,
    2_147_482_602,
    2_147_482_747,
    2_147_482_871,
    2_147_482_976,
    2_147_483_066,
    2_147_483_142,
    2_147_483_207,
    2_147_483_262,
    2_147_483_309,
    2_147_483_348,
    2_147_483_381,
    2_147_483_409,
    2_147_483_433,
    2_147_483_453,
    2_147_483_470,
    2_147_483_484,
    2_147_483_496,
    2_147_483_506,
    2_147_483_514,
    2_147_483_521,
    2_147_483_527,
    2_147_483_532,
    2_147_483_536,
    2_147_483_539,
    2_147_483_541,
    2_147_483_543,
    2_147_483_545,
    2_147_483_546,
    2_147_483_547,
    2_147_483_548,
];

fn words(s: &mut Stream, out: &mut [u32]) {
    let mut b = vec![0u8; 4 * out.len()];
    s.squeeze(&mut b);
    for i in 0..out.len() {
        out[i] = u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
    }
    zeroize::Zeroize::zeroize(&mut b);
}

fn past_the_table(word: u32) -> bool {
    word >> 1 >= SIZES[SIZES.len() - 1]
}

/// One row of the matrix: 257 words of four bytes, then one more word for each that lies past the table, in order
/// and until it does not. These events do not depend on the values kept, so they are opened.
pub fn matrix_row(s: &mut Stream, out: &mut [i16]) {
    let mut w = [0u32; DIM];
    words(s, &mut w);
    let mut again = false;
    for i in 0..DIM {
        again |= past_the_table(w[i]);
    }
    if ct::open(again) {
        for i in 0..DIM {
            while ct::open(past_the_table(w[i])) {
                words(s, &mut w[i..i + 1]);
            }
        }
    }
    let mut size = [0u32; DIM];
    for j in 0..SIZES.len() - 1 {
        for i in 0..DIM {
            size[i] = size[i].wrapping_add((w[i] >> 1 >= SIZES[j]) as u32);
        }
    }
    for i in 0..DIM {
        let sign = 0u32.wrapping_sub(w[i] & 1);
        out[i] = (size[i] ^ sign).wrapping_sub(sign) as i16;
    }
}

/// The matrix G, by rows.
pub fn matrix(t: &Test, s: &mut Stream) -> Vec<i16> {
    let mut g = vec![0i16; t.rows * DIM];
    for j in 0..t.rows {
        matrix_row(s, &mut g[j * DIM..(j + 1) * DIM]);
    }
    g
}

/// The mask y: each entry is a normal value times sqrt(sigma^2 - 16^2), rounded by the discrete Gaussian of deviation
/// 16 around it.
pub fn mask(t: &Test, d: &mut Draw, rounder: &Rounder, y: &mut [i64]) {
    let root = fixed::isqrt_wide(((t.sigma * t.sigma - 256) as u128) << 64, 0) as i128;
    for j in 0..y.len() {
        let centre = fixed::mul_shift(root, normal::standard(d), 96 + normal::NORMAL_FRAC - fixed::FRAC);
        y[j] = rounder.round(d, centre);
    }
}

/// z = y + G a, for entries of a under 2^13 in size.
pub fn respond(g: &[i16], a: &[i32; DIM], y: &[i64], z: &mut [i64]) {
    for j in 0..z.len() {
        let mut v = 0i32;
        for i in 0..DIM {
            v = v.wrapping_add((g[j * DIM + i] as i32).wrapping_mul(a[i]));
        }
        z[j] = y[j].wrapping_add(v as i64);
    }
}

fn squares(x: &[i64]) -> i64 {
    let mut sum = 0i64;
    for j in 0..x.len() {
        sum = sum.wrapping_add(x[j].wrapping_mul(x[j]));
    }
    sum
}

/// The verifier's test, on entries of 26 bits.
pub fn bounded(t: &Test, z: &[i64]) -> bool {
    squares(z) <= t.bound
}

/// 2^-f for f in [0, 1) with 100 bits after the point, at 120 bits and rounded up by less than 2^-109.
fn power(f: i128) -> i128 {
    let one = 1i128 << CHANCE;
    let t = fixed::mul_shift(f << (CHANCE - EXPONENT), LN2, 126);
    let mut acc = one;
    for step in 0..TERMS {
        let term = fixed::mul_shift(fixed::mul_shift(t, acc, CHANCE), one / (TERMS - step), CHANCE);
        acc = one.wrapping_sub(term);
    }
    acc.wrapping_add(1 << (CHANCE - 110))
}

/// The exponent e with 2^-e the chance to keep, from |z|^2 - |y|^2: at least 0, and rounded down by less than 2^-95 where it is under 128.
fn exponent(t: &Test, gap: i64) -> i128 {
    let e = fixed::mul_shift((gap as i128) << 14, t.per_square, 64);
    fixed::larger(e.wrapping_add(t.log_m - (1 << (EXPONENT - 96))), 0)
}

fn wide(d: &mut Draw) -> u128 {
    d.u64() as u128 | (d.u64() as u128) << 64
}

/// 1 with chance 2^-e: as many fair bits as the whole part of e are zero, and 120 more lie under the power of its
/// fraction. A whole part above 128 counts as 128, and the bounds on z drop such a trial.
fn coin(d: &mut Draw, e: i128) -> u64 {
    let (whole, bits) = ((e >> EXPONENT) as i64, wide(d));
    let mut set = 0u64;
    for i in 0..128 {
        set |= (bits >> i) as u64 & 1 & black_box((i as i64).wrapping_sub(whole) >> 63) as u64;
    }
    let below = ((wide(d) >> (128 - CHANCE)) as i128).wrapping_sub(power(e & ((1 << EXPONENT) - 1))) >> 127;
    below as u64 & 1 & !set
}

/// Whether the trial is kept: with chance min(1, D(z) / (M D(y))), rounded up by a factor under 1 + 2^-94, and only
/// if z meets the bound and each entry lies within 4 sigma. The entries are under 2^27 in size. The verdict is opened.
pub fn keep(t: &Test, d: &mut Draw, y: &[i64], z: &[i64]) -> bool {
    let length = squares(z);
    let mut over = t.bound.wrapping_sub(length);
    for j in 0..z.len() {
        over |= (4 * t.sigma).wrapping_sub(z[j]) | (4 * t.sigma).wrapping_add(z[j]);
    }
    let kept = coin(d, exponent(t, length.wrapping_sub(squares(y))));
    // The barrier keeps the three tests in one bit, so that no build jumps on one of them alone.
    ct::open(core::hint::black_box(kept & !(over >> 63) as u64 & 1) == 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{NARROW, WIDE};
    use mldsa::keccak::Xof;

    const T: Test = NARROW.test;
    const ROWS: usize = T.rows;
    const SIGMA: i64 = T.sigma;
    const BOUND: i64 = T.bound;
    const PER_SQUARE: i128 = T.per_square;
    const LOG_M: i128 = T.log_m;

    #[test]
    fn the_bound_holds_to_its_last_unit() {
        let (mut z, mut left, mut j) = ([0i64; ROWS], BOUND, 0);
        while left > 0 {
            z[j] = -left.min(SIGMA * SIGMA * 4).isqrt();
            left -= z[j] * z[j];
            j += 1;
        }
        assert!(bounded(&T, &z));
        z[ROWS - 1] = 1;
        assert!(j < ROWS && !bounded(&T, &z));
    }

    #[test]
    fn an_entry_past_four_deviations_drops_the_trial() {
        let mut d = Draw::new("glaze-joined/test", &[b"entries"]);
        for (entry, kept) in
            [(4 * SIGMA, true), (4 * SIGMA + 1, false), (-4 * SIGMA, true), (-4 * SIGMA - 1, false)]
        {
            let mut z = [0i64; ROWS];
            z[ROWS - 1] = entry;
            assert_eq!((0..300).any(|_| keep(&T, &mut d, &z, &z)), kept);
        }
    }

    #[test]
    fn the_table_rounds_each_mass_down() {
        let weight = |x: i64| (-((x * x) as f64) / 2048.0).exp();
        let total: f64 = (-400..=400).map(weight).sum();
        for x in 0..SIZES.len() {
            let count = (SIZES[x] - if x == 0 { 0 } else { SIZES[x - 1] }) as f64;
            let due = weight(x as i64) / total * if x == 0 { 2f64.powi(31) } else { 2f64.powi(32) };
            assert!(count <= due + 1e-6 && due < count + 1.0 + 1e-6, "{x}");
        }
        assert!(weight(191) / total < 2f64.powi(-32));
        assert_eq!((1u32 << 31) - SIZES[190], 100);
    }

    #[test]
    fn entries_of_the_matrix_have_the_moments() {
        let g = matrix(&T, &mut Xof::labelled(b"glaze-joined/test").finish());
        let moment = |k: i32| g.iter().map(|&x| (x as f64 / 32.0).powi(k)).sum::<f64>() / g.len() as f64;
        assert!(moment(1).abs() < 0.03 && (moment(2) - 1.0).abs() < 0.04 && (moment(4) - 3.0).abs() < 0.3);
        assert!(g.iter().any(|&x| x < -90) && g.iter().any(|&x| x > 90));
    }

    #[test]
    fn constants_and_powers_are_rounded_the_safe_way() {
        assert_eq!(100 * BOUND as i128, 121 * 70 * SIGMA as i128 * SIGMA as i128);
        const { assert!(4 * SIGMA < 1 << (T.z_bits - 1)) };
        // At 228 bits only the rows, the bound and M differ: 7.5^2 = 56.25, and 2^-(2 log2 7.5 - 5) = 128 / 225.
        let w = WIDE.test;
        assert!(Test { rows: ROWS, bound: BOUND, log_m: LOG_M, ..w } == T && w.rows == 82);
        assert_eq!(w.bound as i128, 121 * 82 * SIGMA as i128 * SIGMA as i128 / 100);
        let (p, due) = (power(2 * w.log_m - (5 << EXPONENT)), fixed::mul_div(128, 1 << CHANCE, 225));
        assert!(p > due && p - due < 1 << (CHANCE - 97));
        for (gap, due) in [
            (1, 3_684_921_608_320_948_528_645_200_460_715),
            (12_345_678_901_234, 3_867_007_832_768_300_381_148_240_025_682),
        ] {
            assert!(exponent(&w, gap) < due && due - exponent(&w, gap) < 32, "{gap}");
        }
        // 2^-f 2^-(1 - f) = 1/2, from above and within 2^-108.
        let half = 1i128 << (CHANCE - 1);
        for k in 1..64i128 {
            let f = (k << (EXPONENT - 6)) + 12_345 * k;
            let product = fixed::mul_shift(power(f), power((1 << EXPONENT) - f), CHANCE);
            assert!(product > half && product - half < 1 << (CHANCE - 108), "{k}");
        }
        assert!(power(0) > 1 << CHANCE);
        // 6.5^2 = 42.25: 2^-(2 log2 6.5 - 5) = 32 / 42.25 = 128 / 169.
        let p = power(2 * LOG_M - (5 << EXPONENT));
        let due = fixed::mul_div(128, 1 << CHANCE, 169);
        assert!(p > due && p - due < 1 << (CHANCE - 97));
        // A gap of 2 SIGMA^2 is one nat: PER_SQUARE times it, times ln 2, is 2^150 from below.
        let nat = fixed::mul_shift(
            fixed::mul_shift((2 * SIGMA * SIGMA) as i128 * (1 << 14), PER_SQUARE, 64),
            LN2,
            126,
        );
        assert!(nat <= 1 << EXPONENT && (1 << EXPONENT) - nat < 4);
        assert_eq!(exponent(&T, -40 * SIGMA * SIGMA), 0);
        // PER_SQUARE is the floor: with ln 2 between LN2 and LN2 + 1, it stays under 2^150 and the next value does not.
        let product = |k: i128, ln2: i128| {
            let (high, low) = fixed::wide_mul(k as u128, ln2 as u128);
            let scale = (2 * SIGMA * SIGMA) as u128;
            let ((top, middle), carry) = (fixed::wide_mul(high, scale), fixed::wide_mul(low, scale).0);
            top + middle.overflowing_add(carry).1 as u128
        };
        assert!(product(PER_SQUARE, LN2 + 1) < 1 << 20 && product(PER_SQUARE + 1, LN2) == 1 << 20);
        // The exponent lies under its exact value (400 bits, rounded down), by less than 32 units.
        let exact = [
            (1, 3_423_214_029_581_720_851_415_896_138_666),
            (12_345_678_901_234, 3_605_300_254_029_072_703_918_935_703_633),
            (BOUND / 3, 29_240_243_190_352_026_199_240_679_565_364),
            (-98_765_432_109_876, 1_966_524_220_728_628_412_915_102_110_412),
        ];
        for (gap, due) in exact {
            assert!(exponent(&T, gap) < due && due - exponent(&T, gap) < 32, "{gap}");
        }
    }

    #[test]
    fn the_coin_has_its_chance() {
        let mut d = Draw::new("glaze-joined/test", &[b"coin"]);
        for (e, due) in
            [(0i128, 1.0), (1 << EXPONENT, 0.5), (LOG_M, 1.0 / 6.5), (9 << (EXPONENT - 1), 0.044_194)]
        {
            let n = 40_000;
            let seen = (0..n).map(|_| coin(&mut d, e)).sum::<u64>() as f64 / n as f64;
            assert!((seen - due).abs() < 4.0 * (due * (1.0 - due) / n as f64).sqrt() + 1e-9, "{due} {seen}");
        }
        assert_eq!((0..1000).map(|_| coin(&mut d, 200 << EXPONENT)).sum::<u64>(), 0);
    }

    /// A kept z does not lean along G a, and with no rejection it leans by about sqrt(70) / 60 deviations.
    #[test]
    fn rejection_takes_the_lean_away() {
        let (mut d, rounder) = (Draw::new("glaze-joined/test", &[b"lean"]), Rounder::new());
        let g = matrix(&T, &mut Xof::labelled(b"glaze-joined/test").finish());
        let mut a = [0i32; DIM];
        for i in 0..DIM {
            a[i] = if i % 2 == 0 { 255 } else { -255 };
        }
        let (zero, mut v) = ([0i64; ROWS], [0i64; ROWS]);
        respond(&g, &a, &zero, &mut v);
        let length = (squares(&v) as f64).sqrt();
        let (mut all, mut kept, mut count, n) = (0.0, 0.0, 0.0, 12_000);
        for _ in 0..n {
            let (mut y, mut z) = ([0i64; ROWS], [0i64; ROWS]);
            mask(&T, &mut d, &rounder, &mut y);
            respond(&g, &a, &y, &mut z);
            let lean = (0..ROWS).map(|j| z[j] as f64 * v[j] as f64).sum::<f64>() / length / SIGMA as f64;
            all += lean;
            if keep(&T, &mut d, &y, &z) {
                kept += lean;
                count += 1.0;
            }
        }
        let (all, kept) = (all / n as f64, kept / count);
        assert!(all > 0.10 && kept.abs() < 0.075, "{all} {kept}");
        assert!((n as f64 / count - 7.3).abs() < 0.7, "{count}");
    }
}
