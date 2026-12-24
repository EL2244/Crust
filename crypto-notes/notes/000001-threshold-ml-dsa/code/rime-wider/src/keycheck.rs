//! The key check: for each challenge that the filter admits, c times the rest has weighed energy at most
//! (1 - V0 / V) B^2 Z, so that the pad keeps the reserve V0 = 2 * 1183^2 of the nonce's variance. With a the weighed
//! sum of r r* over the polynomials of the rest r, that energy is at most tau a_0 + 2 sqrt(FILTER (a_1^2 + .. +
//! a_127^2)). No branch follows the rest, and only the result shows.
use crate::params::FILTER;
use crate::params::K;
use crate::params::L;
use crate::params::RESERVE;
use crate::params::Row;
use crate::params::TAU;
use crate::params::Test;
use crate::piece::Long;
use crate::share::scale;
use crate::wide;
use core::hint::black_box;

/// The largest size of a coefficient of a scaled rest that the check accepts. It keeps every product below its type.
const RANGE: i64 = 1 << 30;

/// Adds weight times coefficients 0 to 127 of x x* to a. Coefficients are cut to at most 2^30 in size (the
/// caller's range test refuses larger ones), so a product is at most 2^60 and a sum of 256 at most 2^68:
/// the arithmetic of i128 cannot wrap, and wrapping operations let the loop run without a test per step.
fn add_correlation(weight: i128, x: &[i64; 256], a: &mut [i128; 128]) {
    let mut clamped = [0i64; 256];
    for j in 0..256 {
        // min and max with no branch on the secret coefficient.
        let (v, lo, hi) = (x[j], -RANGE, RANGE);
        let up = v - ((v - hi) & !((v - hi) >> 63));
        clamped[j] = up + ((lo - up) & !((lo - up) >> 63));
    }
    for d in 0..128 {
        let (mut up, mut down) = (0i128, 0i128);
        // Coefficient d of x x* is the sum of x_(j + d) x_j, with a minus sign where j + d wraps.
        for j in 0..256 - d {
            up = up.wrapping_add(i128::from(clamped[j + d].wrapping_mul(clamped[j] >> 15)) << 15);
            up = up.wrapping_add(i128::from(clamped[j + d].wrapping_mul(clamped[j] & 0x7fff)));
        }
        for j in 256 - d..256 {
            down = down.wrapping_add(i128::from(clamped[j + d - 256].wrapping_mul(clamped[j] >> 15)) << 15);
            down = down.wrapping_add(i128::from(clamped[j + d - 256].wrapping_mul(clamped[j] & 0x7fff)));
        }
        a[d] = a[d].wrapping_add(weight.wrapping_mul(up.wrapping_sub(down)));
    }
}

/// All ones if some coefficient passes RANGE in size, else 0.
fn beyond(r: &Long) -> u64 {
    let mut out = 0i64;
    for l in 0..r.len() {
        for j in 0..256 {
            out |= (RANGE - r[l][j]) | (RANGE + r[l][j]);
        }
    }
    black_box((out >> 63) as u64)
}

/// Whether the scaled rest passes the row's key check.
pub(crate) fn passes(row: &Row, r: &Long) -> bool {
    match &row.test {
        Test::Matched { bound, over, .. } => matched(row, *bound, *over, r),
        Test::Own { nom, tilt, off, nb, .. } => crate::own::key_check(*nb, *nom, *tilt, *off, r),
        Test::None => true,
    }
}

/// The check for a matched table with B = bound / over.
fn matched(row: &Row, bound: u64, over: u64, r: &Long) -> bool {
    let mut a = [0i128; 128];
    for l in 0..L {
        add_correlation(1, &r[l], &mut a);
    }
    for l in 0..K {
        add_correlation(32, &r[L + l], &mut a);
    }
    let scaled = i128::from(scale(row));
    let (b, unit) = (bound as i128, over as i128 * over as i128);
    let most = 32 * b * b * (row.variance - RESERVE) as i128 * scaled * scaled;
    let room = most - unit * TAU * a[0];
    let mut spread = wide::Wide([0; 6]);
    for j in 1..128 {
        let (m, _) = wide::magnitude(a[j]);
        spread = wide::add(spread, wide::product(m, m));
    }
    let spread = wide::times(spread, 4 * FILTER as u128 * (unit * unit) as u128);
    let (size, negative) = wide::magnitude(room);
    let fits = wide::reaches(wide::product(size, size), spread);
    ct::open(black_box(fits & !negative & !beyond(r)) != 0)
}
