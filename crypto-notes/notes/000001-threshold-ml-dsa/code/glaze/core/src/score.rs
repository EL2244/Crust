//! The score of an attempt. With k = (kappa c, varsigma) and ||k|| = B on the scale of the
//! relation, the padded score is theta = -<k, g> - B^2/2 in nats, and the party sends it in score units with a dither of
//! deviation 2^-14 nat. The relation proves the same score in integers: with f = O~ a and <k, f> = 9^6 n1 + n0, the
//! score is -B^2/2 - m0 rho n1 in units, up to a slack of 0.0036 nat.
use crate::draw::Draw;
use crate::fixed;
use crate::latent::BITS;
use crate::latent::Latent;
use crate::normal;
use crate::params::DITHER_LOG2;
use crate::params::Derived;
use crate::params::INVERSE_BITS;
use crate::params::NAT_BITS;
use crate::params::UNITS_PER_NAT;
use crate::ring;
use crate::ring::N;
use crate::rotation::DIM;

/// kappa c on the scale, and varsigma = isqrt(b^2 - ||kappa c||^2).
pub fn pad(kappa: &ring::Int, c: &ring::Int, b: i64) -> Option<([i64; N], i64)> {
    let kc = ring::mul_sparse(c, kappa);
    let mut out = [0i64; N];
    let mut n2: i128 = 0;
    for i in 0..N {
        out[i] = kc[i];
        n2 += kc[i] as i128 * kc[i] as i128;
    }
    let room = (b as i128) * (b as i128) - n2;
    // The key check makes this false for every admissible c.
    if ct::open(room < 0) {
        return None;
    }
    Some((out, fixed::isqrt(room as u128) as i64))
}

/// The padded score in nats with BITS bits after the point, -(<kc, g_0> + sqrt(b^2 - ||kc||^2) g' + b^2 / 2 S) / S for
/// the row's scale S. It is within 2^-81 (1 + 2^-12) of the value at the given g.
pub fn padded(d: &Derived, kc: &[i64; N], b: i64, latent: &Latent) -> i128 {
    let mut n2: i128 = 0;
    let mut dot: i128 = 0;
    for i in 0..N {
        n2 += kc[i] as i128 * kc[i] as i128;
        // |kc| <= b < 2^16 and |g| < 2^5 in Euclidean norm, so the sums stay below 2^101.
        dot += fixed::times(kc[i] as i128, latent.g[i]);
    }
    let b2 = b as i128 * b as i128;
    let root = fixed::isqrt_wide(((b2 - n2) as u128) << (2 * BITS - 128), 0) as i128;
    let half = fixed::mul_shift(b2 << 32, d.inverse_scale, INVERSE_BITS + 32 + 1 - BITS);
    let sum = dot + fixed::mul_shift(root, latent.g[DIM - 1], BITS) + half;
    -fixed::mul_shift(sum, d.inverse_scale, INVERSE_BITS)
}

/// Bits after the point of a score in units before its last rounding.
pub const UNIT_BITS: u32 = 56;

/// theta + 2^-14 z - 2^-29 nats in score units with UNIT_BITS bits after the point, for theta and z with BITS. It is
/// within 2^-56 unit of the exact value, so that each unit keeps its mass under the normal law.
pub fn in_units(theta: i128, z: i128) -> i128 {
    // The integer z is also 2^-14 z with this many bits after the point, so the sum is exact.
    const FINE: u32 = BITS + DITHER_LOG2;
    let sum = (theta << DITHER_LOG2) + z - (1 << (FINE - 2 * DITHER_LOG2 - 1));
    fixed::mul_shift(sum, UNITS_PER_NAT, FINE + NAT_BITS - UNIT_BITS)
}

/// The score that the party sends, in units: the padded score with the dither of deviation 2^-14 nat and mean
/// -2^-29 nat, rounded to a unit.
pub fn dithered(dr: &mut Draw, theta: i128) -> i64 {
    ((in_units(theta, normal::standard(dr)) + (1 << (UNIT_BITS - 1))) >> UNIT_BITS) as i64
}
