//! Noisy rounding: from a secret fraction x modulo 1 to an integer near m x modulo m, by a discrete Gaussian draw.
//!
//! A wide Gaussian is a weighted sum of 20 draws of deviation 13.2, on a grid that is 2^bits times finer than the
//! integers. The centre is cut to that grid, the noise is added, and the sum is rounded to an integer. Each value reads
//! a fixed count of bytes, and no step branches on them or takes an address from them.
use crate::arith::if_negative;
use core::hint::black_box;
use table::TABLE;
use zeroize::Zeroizing;

pub mod table;

/// A noise distribution: the weight of the last draw, and the fineness of the grid.
#[derive(Clone, Copy)]
pub struct Noise {
    /// The weight of the last draw.
    pub last: i64,
    /// The grid has 2^bits steps to an integer.
    pub bits: u32,
}

/// The dither on y, of deviation 7,887.6.
pub const DITHER_Y: Noise = Noise { last: 587 << 43, bits: 43 };
/// The dither on y', of deviation 1,315.0.
pub const DITHER_Y_PRIME: Noise = Noise { last: 765 << 42, bits: 45 };
/// The flooding noise on shares of v and of z, of deviation 2.0017.
pub const FLOOD: Noise = Noise { last: 611 << 43, bits: 55 };
/// The noise on each coordinate of the lock, of deviation 4.2509.
pub const LOCK_NOISE: Noise = Noise { last: 650 << 43, bits: 54 };

const DRAWS: usize = 20;

/// 1, 6, and then each 7 times the last less the one before. Each partial norm grows by a factor under 6.86, which a
/// deviation of 13.2 smooths.
#[rustfmt::skip]
pub const WEIGHTS: [i128; 26] = [
    1, 6, 41, 281, 1_926, 13_201, 90_481, 620_166, 4_250_681, 29_134_601, 199_691_526, 1_368_706_081, 9_381_251_041,
    64_300_051_206, 440_719_107_401, 3_020_733_700_601, 20_704_416_796_806, 141_910_183_877_041, 972_666_870_342_481,
    6_666_757_908_520_326, 45_694_638_489_299_801, 313_195_711_516_578_281, 2_146_675_342_126_748_166,
    14_713_531_683_370_658_881, 100_848_046_441_467_864_001, 691_222_793_406_904_389_126,
];

/// The table, filled with zero entries up to whole vectors of a processor.
const ENTRIES: usize = 160;

/// The high word of each entry.
const HIGH: [i64; ENTRIES] = {
    let (mut words, mut k) = ([0; ENTRIES], 0);
    while k < TABLE.len() {
        words[k] = (TABLE[k] >> 64) as i64;
        k += 1;
    }
    words
};

/// The low word of each entry with the top bit flipped, so that low words compare as signed numbers.
const LOW: [i64; ENTRIES] = {
    let (mut words, mut k) = ([i64::MIN; ENTRIES], 0);
    while k < TABLE.len() {
        words[k] = TABLE[k] as i64 ^ i64::MIN;
        k += 1;
    }
    words
};

/// A draw of deviation 13.2. The low bit is the sign, and the size counts the entries above the other 127 bits.
pub fn gauss(bytes: [u8; 16]) -> i64 {
    let x = u128::from_le_bytes(bytes);
    let (high, low, sign) = ((x >> 65) as i64, (x >> 1) as i64 ^ i64::MIN, -((x & 1) as i64));
    let mut size = 0i64;
    // Both high words lie in [0, 2^63), so no difference wraps, and its sign says whether x/2 is below the entry.
    for k in 0..ENTRIES {
        size = size.wrapping_sub(high.wrapping_sub(HIGH[k]).wrapping_sub((low < LOW[k]) as i64) >> 63);
    }
    // The size is at most 160 and the sign word is 0 or -1, so the difference cannot wrap.
    let sign = black_box(sign);
    (size ^ sign).wrapping_sub(sign)
}

/// The bytes that a noisy value reads.
pub const BYTES: usize = 16 * DRAWS;

/// The sum of count weighted draws, of which the last has the given weight, from 16 bytes a draw.
pub fn weighted(bytes: &[u8], count: usize, last: i128) -> i128 {
    let mut sum = 0i128;
    for i in 0..count {
        let weight = if i + 1 == count { last } else { WEIGHTS[i] };
        let mut draw = [0; 16];
        draw.copy_from_slice(&bytes[16 * i..16 * (i + 1)]);
        // A weight is below 2^71 and a draw below 2^8 in size, and 27 such products sum far below 2^127.
        sum = sum.wrapping_add(weight.wrapping_mul(gauss(draw) as i128));
    }
    sum
}

/// The integer nearest to 2^bits m x/2^128, as a multiple of 2^bits and a rest of at most 2^bits.
fn centre(x: u128, m: u64, bits: u32) -> (i64, i64) {
    // m is below 2^61, so each product is below 2^125 and the sum cannot wrap.
    let low = (m as u128).wrapping_mul(x as u64 as u128) >> 64;
    let product = (m as u128).wrapping_mul(x >> 64).wrapping_add(low);
    ((product >> 64) as i64, ((product as u64 >> (63 - bits)).wrapping_add(1) >> 1) as i64)
}

/// y + m if y is negative as a signed word, and else y.
fn raised(y: u64, m: u64) -> u64 {
    y.wrapping_add(if_negative(y, m))
}

fn round_one(bytes: &[u8], noise: Noise, x: u128, m: u64) -> u64 {
    let (whole, rest) = centre(x, m, noise.bits);
    let d = weighted(bytes, DRAWS, noise.last as i128) as i64;
    // whole is below 2^61, rest at most 2^bits, and the noise d below 2^62 in size, so no sum wraps.
    let y = whole.wrapping_add(rest.wrapping_add(d).wrapping_add(1 << (noise.bits - 1)) >> noise.bits);
    raised(raised(y as u64, m).wrapping_sub(m), m)
}

/// Integers modulo m near the centres m x/2^128, for fractions x in 128 bits, from BYTES secret bytes for each value.
/// m equals 0 or 1 modulo 4, lies below 2^61, and passes the largest noise.
pub fn round_noisily(bytes: &[u8], noise: Noise, x: &[u128], m: u64) -> Zeroizing<Vec<u64>> {
    let mut out = Zeroizing::new(vec![0; x.len()]);
    for i in 0..x.len() {
        out[i] = round_one(&bytes[BYTES * i..BYTES * (i + 1)], noise, x[i], m);
    }
    out
}
