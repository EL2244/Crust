//! The local test. A party projects its nonce on the shift of its rest, adds a pad that makes this score standard
//! normal, finds the cell of the score and accepts with the chance that the row's table gives. It is all-live's test
//! on a shift that is scaled by D to be integral, with a pad of four draws, so the sides of its comparisons take up to
//! 384 bits. All inputs but the row are secret, so the test meets every edge and every entry of the table, and each
//! comparison is a mask.
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::params::Test;
use crate::piece::Long;
use crate::piece::Vector;
use crate::share::scale;
use crate::wide;
use core::hint::black_box;

/// The variance of each of the four draws of a pad.
pub(crate) const PAD_DRAW: u64 = 1 << 31;
/// The draws of one pad.
pub(crate) const PAD_DRAWS: usize = 4;
/// The variance of a pad, which weighs its draws by 1, 2^14, 2^28 and 2^42. Its deviation is about 2^57.5, so the
/// score moves by under 2^-57 from that of a normal pad.
const PAD_VARIANCE: u128 = (1 << 31) + (1 << 59) + (1 << 87) + (1 << 115);

/// The inner product that weighs the second parts by 32.
pub(crate) fn weighed(y: &Vector, v: &Long) -> i128 {
    let mut s = 0i128;
    for l in 0..L + K {
        let w = if l < L { 1 } else { 32 };
        for j in 0..256 {
            s += w * i128::from(y[l][j]) * i128::from(v[l][j]);
        }
    }
    s
}

/// The same, of a scaled shift with itself.
pub(crate) fn weighed_self(v: &Long) -> i128 {
    let mut s = 0i128;
    for l in 0..L + K {
        let w = if l < L { 1 } else { 32 };
        for j in 0..256 {
            s += w * i128::from(v[l][j]) * i128::from(v[l][j]);
        }
    }
    s
}

/// The pad of four draws, below 2^62 in size for draws within the sampler's bound of 573,526.
pub(crate) fn pad(g: &[i32]) -> i64 {
    let mut out = 0i64;
    for l in 0..PAD_DRAWS {
        out = out.wrapping_add(i64::from(g[l]) << (14 * l));
    }
    out
}

/// The entry of the table at the score (p / Z + sqrt(B^2 - s / Z) pad / sqrt(PAD_VARIANCE)) / B, where Z = 32 V, p is
/// the weighed product of nonce and scaled shift, s that of the scaled shift with itself, both in units of D and D^2.
/// With B = b / d and m cells a unit, the score reaches the edge j / m - 10 exactly if
/// m pad sqrt(Z (b^2 D^2 Z - d^2 s) / PAD_VARIANCE) >= gap, for gap = (j - 10 m) b D Z - m d p. The test compares
/// squares and signs. The key check gives s < B^2 D^2 Z, and the ranges of the samplers keep |p| below 2^80.
pub(crate) fn entry(row: &Row, p: i128, s: i128, pad: i64) -> u64 {
    match &row.test {
        Test::Matched { bound, over, cells, table } => {
            matched(row, [*bound, *over, *cells], table, p, s, pad)
        }
        Test::Own { .. } | Test::None => 0,
    }
}

/// The same, for the numbers b, d and m and the table of a row that matches moments.
fn matched(row: &Row, numbers: [u64; 3], table: &[u64], p: i128, s: i128, pad: i64) -> u64 {
    let (z, b, m) = (32 * row.variance as i128, numbers[0] as i128, numbers[2] as i128);
    let (d, scaled) = (numbers[1] as i128, i128::from(scale(row)));
    let room = b * b * scaled * scaled * z - d * d * s;
    let (room, below) = wide::magnitude(room);
    let room = room & !(below as u128 | ((below as u128) << 64));
    let (pad_size, down) = wide::magnitude(i128::from(pad));
    let size = wide::times(wide::product(room, (z * m * m) as u128), pad_size * pad_size);
    // For a negative pad the test is size <= the other side, which is the failure of size - 1 >= the other side.
    let size = wide::less_one(size, down & 1);
    let step = b * scaled * z;
    let mut gap = -10 * m * step - m * d * p;
    let mut found = table[0];
    for j in 0..table.len() - 1 {
        let (g, under) = wide::magnitude(gap);
        let over: u64 = wide::reaches(size, wide::times(wide::product(g, g), PAD_VARIANCE));
        let passed = black_box((!down & (under | over)) | (down & under & !over));
        found = found.wrapping_add(passed & table[j + 1].wrapping_sub(table[j]));
        gap += step;
    }
    found
}

/// 1 with chance entry / 2^64 over a uniform coin of 64 bits, else 0.
pub(crate) fn accept(entry: u64, coin: u64) -> u8 {
    ((u128::from(coin).wrapping_sub(u128::from(entry))) >> 127) as u8
}
