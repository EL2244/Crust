//! The distributions of an attempt's hidden values, as constants: all three are made from uniform bits and signs.
//!
//! The nonce. An entry takes 14 signs e and 7 bits, and is <M, e>/2 plus <V, e>/2 times the number of ones among the
//! bits. The Hadamard matrix mixes a block of entries, and each coordinate takes one more sign.
//!
//! The noise E is nearly exponential: the binary digits of an exponential number are independent biased bits, which
//! come from comparisons of uniform numbers with thresholds.
//!
//! The mask r is uniform mod P: the first of two candidates of 44 bits that lies below P.

/// The signs of an entry.
pub const SIGNS: usize = 14;
/// The bits of an entry.
pub const BITS: usize = 7;
/// The weights of the signs in the fixed part. With M and V the moments of an entry up to the eighth are a Gaussian's
/// within a factor 1 + 10^-8.
pub const M: [i64; SIGNS] =
    [3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430];
/// The weights of the signs in the part that the count of ones scales.
pub const V: [i64; SIGNS] = [102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440];

/// The coordinates of a block.
pub const BLOCK: usize = crate::hadamard::ORDER;
/// The coordinates of one attempt's nonce: 11 polynomials, five for s1 and six for s2.
pub const COORDINATES: usize = 2_816;
/// The attempts of a block.
pub const ATTEMPTS: usize = BLOCK / COORDINATES;

/// The most attempts of a batch.
pub const MOST_ATTEMPTS: usize = 32;

/// The variance of a coordinate of the nonce, which is BLOCK times that of an entry.
pub const ALPHA: u64 = 472_433_829_120;
/// The scale of E, and the unit of the log-ratio theta in the opened value.
pub const NOISE_SCALE: u64 = 6 * ALPHA;

/// The uniform numbers U_i that give the high digits of E.
pub const NUMBERS: usize = 12;
/// The bits of each U_i.
pub const NUMBER_BITS: usize = 46;

/// E adds 2^e for each row (i, threshold, e) with U_i below the threshold. The last two rows make a digit of three
/// values, so E stays under 3 2^42 plus its low part.
#[rustfmt::skip]
pub const THRESHOLDS: [(usize, u64, u32); 13] = [
    (0, 35_171_044_321_101, 31), (1, 35_157_716_557_195, 32), (2, 35_131_061_056_156, 33), (3, 35_077_750_268_263, 34),
    (4, 34_971_130_405_929, 35), (5, 34_757_904_388_039, 36), (6, 34_331_561_979_729, 37), (7, 33_479_753_327_689, 38),
    (8, 31_783_118_078_596, 39), (9, 28_444_844_837_152, 40), (10, 22_182_373_592_940, 41), (11, 14_379_542_418_763, 42),
    (11, 2_514_429_550_063, 42),
];

/// The fair bits of the low part of E, which smooth it: four uniform numbers.
pub const NOISE_BITS: usize = 124;
/// The bits of each of these numbers.
pub const NOISE_PERIOD: usize = 31;

/// The candidates for the mask.
pub const CANDIDATES: usize = 2;
/// The bits of a candidate.
pub const CANDIDATE_BITS: usize = 44;
/// A cell holds 2^CELL_LOG values of the mask.
pub const CELL_LOG: u32 = 37;
/// The cells that cover [0, P).
pub const CELLS: usize = 120;
/// The top bits of the mask, which name its cell.
pub const TOP_BITS: usize = CANDIDATE_BITS - CELL_LOG as usize;

/// An entry in the clear. The bit b stands for the sign 2b - 1.
#[cfg(any(test, feature = "testing"))]
pub fn entry(signs: &[u8; SIGNS], bits: &[u8; BITS]) -> i64 {
    let sign = |b: u8| 2 * b as i64 - 1;
    let (base, step) = signs
        .iter()
        .zip(M.iter().zip(V))
        .fold((0, 0), |(a, b), (&e, (&m, v))| (a + m * sign(e), b + v * sign(e)));
    base / 2 + step / 2 * bits.iter().map(|&b| b as i64).sum::<i64>()
}

/// E in the clear.
#[cfg(any(test, feature = "testing"))]
pub fn noise(numbers: &[u64; NUMBERS], low_bits: &[u8; NOISE_BITS]) -> u64 {
    let high: u64 = THRESHOLDS.iter().map(|&(i, th, e)| ((numbers[i] < th) as u64) << e).sum();
    high + low_bits.iter().enumerate().map(|(j, &b)| (b as u64) << (j % NOISE_PERIOD)).sum::<u64>()
}

#[cfg(test)]
mod tests;
