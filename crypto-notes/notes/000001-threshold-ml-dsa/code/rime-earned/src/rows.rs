//! The rows. The integers stand in the order of the fields that params::build reads.
use crate::params::FIELDS;
use crate::params::Row;
use crate::params::Size;
use crate::params::build;

// tables begin
/// The integers of the rows, in the order in which params::build reads them.
#[rustfmt::skip]
const ROWS: [[u64; FIELDS]; 9] = [
    [1, 1, 65, 9, 9, 0, 614, 2342, 6185, 22439, 16, 24, 4, 58, 34, 8, 7, 12, 11_114_667_304_062_137_285,
     12_030_563_480_259_192_664, 6_739_498_861_050_102_903, 4, 300, 80714, 4, 3, 1024, 55296, 1152, 9, 19,
     304, 21866, 28_296_000, 3_107_300, 0, 0, 0, 16, 14, 71300, 3380, 4439, 11_564_189, 50501, 47,
     1_000_000_000, 41171, 363],
    [2, 1, 65, 13, 13, 0, 808, 3383, 8103, 27020, 22, 31, 3, 58, 34, 9, 8, 11, 9_718_365_657_980_595_992,
     10_672_436_395_162_161_442, 7_765_183_326_587_533_556, 6, 500, 123_712, 10, 7, 2048, 55296, 1152, 68,
     121, 1936, 24077, 28_296_000, 3_107_300, 0, 0, 0, 16, 14, 58300, 3637, 4651, 12_242_714, 34918, 48,
     1_000_000_000, 53318, 458],
    [5, 2, 65, 7, 10, 0, 477, 1822, 4363, 17453, 16, 22, 3, 44, 34, 9, 8, 10, 9_806_561_335_465_988_027,
     11_033_449_601_269_437_056, 8_496_332_006_061_200_525, 4, 200, 51549, 10, 7, 2048, 55296, 1152, 9, 19,
     304, 27846, 52_499_738, 5_765_212, 28_296_000, 3_107_300, 1286, 16, 14, 54200, 3703, 4594, 13_155_577,
     36197, 53, 50_000_000, 61644, 552],
    [9, 1, 87, 17, 17, 0, 1342, 4424, 10596, 46729, 22, 32, 4, 85, 41, 8, 7, 12, 11_109_871_201_003_877_046,
     11_813_572_292_661_208_070, 7_059_923_141_947_239_968, 6, 550, 206_133, 8, 7, 1024, 67968, 1740, 12,
     25, 400, 12637, 1_048_580, 460_926, 0, 0, 0, 13, 13, 176_800, 834, 4069, 10_199_063, 37031, 47,
     100_000_000, 14626, 148],
    [10, 1, 87, 17, 17, 0, 1413, 4424, 10596, 51778, 22, 32, 4, 85, 41, 8, 7, 11,
     11_109_871_201_003_877_046, 11_813_572_292_661_208_070, 7_327_520_614_647_564_008, 6, 550, 206_133, 1,
     1, 512, 67968, 1740, 5, 9, 144, 8874, 513_807, 212_341, 0, 0, 0, 13, 12, 338_500, 824, 3759, 9_518_854,
     42767, 44, 100_000_000, 7128, 74],
    [12, 2, 87, 13, 19, 0, 1027, 4725, 9899, 32412, 22, 31, 3, 52, 34, 7, 7, 10, 11_478_657_306_670_185_712,
     11_787_139_460_291_381_734, 8_538_494_251_160_192_282, 6, 500, 178_208, 5, 4, 4096, 60416, 1570, 10,
     21, 336, 15370, 1_144_718, 473_078, 513_807, 212_341, 2572, 0, 0, 258_500, 0, 0, 0, 33275, 343, 0, 0,
     0],
    [13, 3, 87, 13, 19, 3, 976, 4725, 8934, 32412, 22, 31, 3, 56, 34, 7, 8, 10, 11_478_657_306_670_185_712,
     11_203_707_598_479_161_603, 8_361_180_529_101_968_256, 6, 500, 178_208, 5, 4, 4096, 60416, 1570, 16,
     30, 480, 17148, 1_510_579, 624_270, 700, 450, 0, 0, 0, 202_600, 0, 0, 0, 63648, 336, 0, 0, 0],
    [14, 3, 87, 17, 25, 5, 1342, 4424, 10596, 38619, 22, 32, 4, 84, 41, 8, 7, 12,
     11_109_871_201_003_877_046, 11_813_572_292_661_208_070, 6_625_355_820_371_262_278, 6, 550, 206_133, 5,
     4, 4096, 60416, 1570, 60, 115, 1840, 18264, 1_406_277, 581_166, 700, 450, 0, 0, 0, 178_100, 0, 0, 0,
     59399, 349, 0, 0, 0],
    [17, 3, 87, 17, 25, 3, 1216, 4424, 10596, 38619, 22, 32, 4, 81, 34, 8, 7, 12,
     11_109_871_201_003_877_046, 11_813_572_292_661_208_070, 6_625_355_820_371_262_278, 6, 550, 206_133, 4,
     3, 4096, 60416, 1570, 129, 196, 3136, 20193, 1_849_175, 764_200, 700, 450, 0, 0, 0, 139_600, 0, 0, 0,
     41079, 336, 0, 0, 0],
];
/// The counts of the key check at each level, up to and with the first zero.
#[rustfmt::skip]
const COUNTS: [[u64; 25]; 9] = [
    [570_000_000, 451_000_000, 339_000_000, 238_000_000, 160_000_000, 99_300_000, 59_200_000, 32_800_000,
     17_300_000, 8_490_000, 3_980_000, 1_750_000, 728_000, 285_000, 106_000, 37100, 12200, 3960, 1160, 344,
     96, 25, 7, 2, 0],
    [566_000_000, 445_000_000, 332_000_000, 233_000_000, 155_000_000, 95_900_000, 56_400_000, 31_100_000,
     16_300_000, 7_910_000, 3_660_000, 1_590_000, 654_000, 254_000, 93100, 32400, 10600, 3330, 970, 289, 79,
     21, 5, 1, 0],
    [30_500_000, 24_700_000, 18_800_000, 13_700_000, 9_310_000, 6_020_000, 3_660_000, 2_120_000, 1_160_000,
     595_000, 291_000, 135_000, 58900, 24500, 9650, 3630, 1300, 437, 144, 44, 14, 4, 2, 1, 0],
    [57_800_000, 45_900_000, 34_700_000, 24_600_000, 16_500_000, 10_400_000, 6_180_000, 3_460_000,
     1_830_000, 913_000, 430_000, 192_000, 80400, 32000, 12100, 4350, 1480, 475, 145, 44, 12, 3, 1, 0, 0],
    [58_000_000, 46_200_000, 35_000_000, 25_000_000, 16_900_000, 10_800_000, 6_440_000, 3_650_000,
     1_960_000, 990_000, 472_000, 215_000, 92400, 37800, 14600, 5390, 1910, 632, 206, 64, 19, 5, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];
/// The sizes of groups on replicated pieces: the number of the row, k, vk and the weights, filled with zeros.
#[rustfmt::skip]
const SIZES: [[i64; 9]; 9] = [
    [5, 1, 5141, 556, 0, 0, 0, 0, 0],
    [5, 2, 3872, 492, 123, 0, 0, 0, 0],
    [5, 3, 4996, 321, 20, 26, 0, 0, 0],
    [12, 1, 14260, 298, 0, 0, 0, 0, 0],
    [12, 2, 18612, 150, 37, 0, 0, 0, 0],
    [12, 3, 76109, 31, 2, 3, 0, 0, 0],
    [12, 4, 61799, 32, 1, 0, 1, 0, 0],
    [12, 5, 46669, 38, 1, 0, 0, 0, 0],
    [12, 6, 16589, 103, 1, 0, 0, 0, 0],
];
// tables end

// Tests turn the feature on, so the compiler itself tests that the tables hold no number of a row for tests.
#[cfg(not(lean))]
const _: () = {
    let mut a = 0;
    while a < ROWS.len() {
        assert!(ROWS[a][0] < 32);
        a += 1;
    }
};

/// The sizes of a row, each with min(k, T) weights.
fn sizes(number: u8, t: usize) -> Vec<Size> {
    let mut out = Vec::new();
    for a in 0..SIZES.len() {
        let (x, k) = (&SIZES[a], SIZES[a][1] as usize);
        if x[0] == i64::from(u32::from(number)) {
            out.push(Size { k, v: x[2] as u64, w: x[3..3 + if k < t { k } else { t }].to_vec() });
        }
    }
    out
}
fn listed(number: u8) -> Option<Row> {
    let mut out = None;
    for a in 0..ROWS.len() {
        if ROWS[a][0] == u64::from(number) {
            out = Some(build(&ROWS[a], &COUNTS[a], sizes(number, ROWS[a][3] as usize)));
        }
    }
    out
}
pub(crate) fn find(number: u8) -> Option<Row> {
    #[cfg(feature = "trial-rows")]
    if number >= 64 {
        return for_tests(number);
    }
    listed(number)
}
#[cfg(feature = "trial-rows")]
fn for_tests(number: u8) -> Option<Row> {
    match number {
        201 | 211 => Some(trial::small(listed(1)?, number, 3, 3)),
        202 | 212 => Some(trial::small(listed(10)?, number, 3, 3)),
        203 | 213 => Some(trial::three_of_five(listed(5)?, number)),
        204 | 214 => Some(trial::three_of_five(listed(12)?, number)),
        205 | 215 => Some(trial::seven_of_ten(listed(14)?, number, 2, 2378)),
        206 | 216 => Some(trial::seven_of_ten(listed(14)?, number, 3, 1972)),
        128.. => None,
        96.. => Some(trial::shorten(listed(number - 96)?, number, 1024)),
        _ => Some(trial::shorten(listed(number - 64)?, number, 1024)),
    }
}

/// The rows for tests, which the theorem does not cover.
#[cfg(feature = "trial-rows")]
pub(crate) mod trial {
    use crate::params::Row;
    use crate::params::Size;

    /// The row under another number, with a key check of n samples if it has one. Each count keeps its share, with
    /// room for three deviations, and the last is 0.
    pub(crate) fn shorten(mut row: Row, number: u8, n: u64) -> Row {
        if row.nc > 0 {
            let last = row.counts.len() - 1;
            for z in 0..last {
                let share = row.counts[z] * n / row.nc.max(1);
                row.counts[z] = share + 3 * share.isqrt() + 2;
            }
            row.nc = n;
        }
        row.number = number;
        row
    }
    /// Few parties, three attempts in a session, a price of 4 and a ceiling of 16.
    pub(crate) fn small(row: Row, number: u8, t: usize, n: usize) -> Row {
        let mut row = shorten(row, number, 256);
        (row.t, row.n, row.k, row.price, row.ceiling) = (t, n, 3, 4, 16);
        row
    }
    /// The sharing for 3 of 5 on replicated pieces.
    pub(crate) fn three_of_five(row: Row, number: u8) -> Row {
        let mut row = small(row, number, 3, 5);
        row.gam = 932;
        row.sizes = vec![Size { k: 2, v: 1059, w: vec![1392, 521] }];
        (row.x1, row.x2) = (row.p1 * 150_143 / 100_000 + 1, row.p2 * 150_143 / 100_000 + 1);
        row
    }
    /// The class for 7 of 10 on groups of h, with m_0 in thousandths.
    pub(crate) fn seven_of_ten(row: Row, number: u8, h: usize, m0: u64) -> Row {
        let mut row = small(row, number, 7, 10);
        row.h = h;
        row.x1 = ((m0 * row.p1 * row.p1) << 20).div_ceil(1_000_000_000);
        row.x2 = ((m0 * row.p2 * row.p2) << 20).div_ceil(1_000_000_000);
        row
    }
    /// The number under which the stream of a mask is cut. No description names it.
    pub(crate) const SHORT_MASKS: u8 = 255;
    /// Whether keys of the row take the matrix of the stored file.
    pub(crate) fn stored(row: &Row) -> bool {
        row.number >= 96 && !(211..217).contains(&row.number)
    }
}
/// The seed of the matrix: that of the stored file on some rows for tests, and else the one that the coins gave.
pub(crate) fn matrix_seed(_row: &Row, rho: [u8; 32]) -> [u8; 32] {
    #[cfg(feature = "trial-rows")]
    if trial::stored(_row) {
        return [1; 32];
    }
    rho
}
/// The blocks of a mask on small groups.
pub(crate) fn mask_blocks(_row: &Row) -> usize {
    #[cfg(feature = "trial-rows")]
    if _row.number == trial::SHORT_MASKS {
        return 32;
    }
    34
}
