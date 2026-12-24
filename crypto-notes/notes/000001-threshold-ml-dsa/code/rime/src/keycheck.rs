//! The key check: bounds on |c s|^2 over all admissible challenges c, and on its moment generating function over
//! random ones. No branch or address follows the share, and only the result shows. The normalised terms carry 40
//! fractional bits, and the values of the recursion 30.
use crate::arith::Pair;
use crate::arith::clamp;
use crate::arith::isqrt;
use crate::arith::least;
use crate::arith::magnitude;
use crate::arith::positive;
use crate::fips::Poly;
use crate::params::Level;
use zeroize::Zeroize;

const ONE: i64 = 1 << 30;
const LIMIT: i64 = 1 << 27;
/// The cut at step k, for k = 2..60, in units of the root mean square over 256.
const CUT: [i64; 59] = [
    738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476, 469, 463, 457, 451, 445,
    439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392, 388, 384, 380, 377, 373, 369, 366, 362, 359, 356,
    352, 349, 346, 343, 340, 337, 334, 331, 328, 325, 322, 320, 317, 314, 312, 309, 306,
];

/// At least 2 (cosh u - 1) / u^2, for 0 <= u <= 8.
fn psi(u: i64) -> i128 {
    let x = ((u as i128 * u as i128) >> 30) + 1;
    let mut p = 2 * ONE as i128;
    for step in 0..24u32 {
        let j = 24 - step as i128;
        p = ONE as i128 + (((((x * p) >> 30) + 1) * ((1 << 40) / ((2 * j + 1) * (2 * j + 2)) + 1)) >> 40) + 1;
    }
    p
}

/// Coefficient j of p conj(p), from the coefficients of p followed by their negatives. The sum wraps only so that the
/// loop has no test of overflow; values of size 2^27 at most keep it within 2^62.
fn correlation(ext: &[i32; 512], j: usize) -> i64 {
    let shifted = &ext[j..j + 256];
    let mut s = 0i64;
    for i in 0..256 {
        s = s.wrapping_add((ext[i] as i64).wrapping_mul(shifted[i] as i64));
    }
    s
}

/// Lays f, the sum over m of v[m] (X^m - X^(256 - m)) for a clamped to LIMIT, and its negative into ext. The result is
/// negative if some entry of a passes LIMIT.
fn mirror(a: &[i64; 128], ext: &mut [i32; 512]) -> i64 {
    let mut out = 0i64;
    for m in 1..128 {
        out |= LIMIT - magnitude(a[m]);
        let v = clamp(a[m], -LIMIT, LIMIT) as i32;
        ext[m] = v;
        ext[256 - m] = -v;
        ext[256 + m] = -v;
        ext[512 - m] = v;
    }
    out
}

/// The sum over m of max(2 |v[m]| - cut, 0).
fn excess(ext: &[i32; 512], cut: i64) -> i64 {
    let mut s = 0i64;
    for m in 1..128 {
        s += positive(2 * magnitude(ext[m] as i64) - cut);
    }
    s
}

/// a[m] = v[m] + ((sc sq[m]) >> 60).
fn grow(ext: &[i32; 512], sc: i128, a: &mut [i64; 128]) {
    for m in 1..128 {
        a[m] = ext[m] as i64 + ((sc * correlation(ext, m) as i128) >> 60) as i64;
    }
}

/// floor(x / 255), as a product, since a division may take a time that follows x.
fn over_255(x: u64) -> u64 {
    ((x as u128 * 0x8080_8080_8080_8081) >> 71) as u64
}

/// Step k of the recursion, which takes one coefficient out of the challenge. It changes a, and gives the term of the bound and a word that is negative if a test fails.
fn mgf_step(a: &mut [i64; 128], ext: &mut [i32; 512], k: usize) -> (i64, i64) {
    let out = mirror(a, ext);
    let energy = correlation(ext, 0);
    let cut = (2 * isqrt(over_255(energy as u64)) as i64 * CUT[k - 2]) >> 8;
    let u = (k as i64 - 1) * cut + 2 * excess(ext, cut);
    let sc = ((2 * psi(least(u, 8 * ONE)) * ((1 << 40) / (257 - k as i128) + 1)) >> 40) + 1;
    grow(ext, sc, a);
    ((k as i64 - 1) * (((sc * energy as i128) >> 60) as i64 + 1), out | (8 * ONE - u))
}

/// The recursion on a[1..127], for k = tau down to 2: the bound on the logarithm of the moment generating function,
/// and whether all its tests held.
pub(crate) fn log_mgf(tau: usize, a: &mut [i64; 128]) -> (i64, bool) {
    let mut ext = [0i32; 512];
    let mut bound = 0i64;
    let mut out = 0i64;
    for step in 0..tau - 1 {
        let (term, flag) = mgf_step(a, &mut ext, tau - step);
        bound += term;
        out |= flag;
    }
    ext.zeroize();
    (bound, out >= 0)
}

/// Lays p, clamped to -top..top, and its negative into ext. The result is negative if a value is outside -top..top-1.
fn extend(p: &Poly, top: i64, ext: &mut [i32; 512]) -> i64 {
    let mut out = 0i64;
    for i in 0..256 {
        let x = p[i] as i64;
        out |= (x + top) | (top - 1 - x);
        let v = clamp(x, -top, top) as i32;
        ext[i] = v;
        ext[256 + i] = -v;
    }
    out
}

fn gather(ext: &[i32; 512], weight: i64, g: &mut [i64; 128]) {
    for m in 0..128 {
        g[m] += weight * correlation(ext, m);
    }
}

/// Adds weight times p conj(p) to g for each polynomial p of v. The result is as extend gives it.
fn gram(v: &[Poly], top: i64, weight: i64, g: &mut [i64; 128]) -> i64 {
    let mut ext = [0i32; 512];
    let mut out = 0i64;
    for l in 0..v.len() {
        out |= extend(&v[l], top, &mut ext);
        gather(&ext, weight, g);
    }
    ext.zeroize();
    out
}

/// Divides g by nom.
fn normalise(g: &mut [i64; 128], nom: u64) {
    let unit = (1i128 << 88) / nom as i128;
    for m in 0..128 {
        g[m] = ((g[m] as i128 * unit) >> 48) as i64;
    }
}

/// The sum over m >= 1 of un[m]^2. It also turns un[m] into (lam un[m]) >> 10.
fn rest(un: &mut [i64; 128], lam: i64) -> i128 {
    let mut s = 0i128;
    for m in 1..128 {
        s += un[m] as i128 * un[m] as i128;
        un[m] = (lam * un[m]) >> 10;
    }
    s
}

/// The normalised autocorrelation of the share, and a word that is negative if a coefficient is out of range.
fn autocorrelation(nb: u32, nom: u64, share: &Pair, g: &mut [i64; 128]) -> i64 {
    let top = 1i64 << nb;
    let out = gram(&share.one, top, 1, g);
    let out = out | gram(&share.two, top, 2, g);
    normalise(g, nom);
    out
}

/// The key check on a scaled share, with the integers nb, nom, lam and off of the parameters.
#[inline(never)]
pub(crate) fn key_check(level: &Level, nb: u32, nom: u64, lam: i64, off: i64, share: &Pair) -> bool {
    let mut g = [0i64; 128];
    let out = autocorrelation(nb, nom, share, &mut g);
    let mean = ((level.tau as i64 * g[0]) >> 10) + 1;
    let room = (level.cap * ONE - mean) as i128;
    let spread = rest(&mut g, lam);
    let (bound, fine) = log_mgf(level.tau, &mut g);
    g.zeroize();
    (out >= 0) & fine & (off + lam * mean + bound <= 0) & ((2 * level.spread * spread) >> 20 < room * room)
}

/// The key check of the one-round forms, where off bounds |c s|^2 at each challenge that the filter admits.
#[inline(never)]
pub(crate) fn worst_case_check(
    level: &Level,
    nb: u32,
    nom: u64,
    off: i64,
    filter: i64,
    share: &Pair,
) -> bool {
    let mut g = [0i64; 128];
    let out = autocorrelation(nb, nom, share, &mut g);
    let room = (off << 10) - (((level.tau as i64 * g[0]) >> 10) + 1);
    let spread = rest(&mut g, 0);
    g.zeroize();
    (out >= 0) & (room > 0) & ((4 * filter as i128 * spread) >> 20 < room as i128 * room as i128)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::zeros;
    use crate::params::{Row, Suite};

    /// A bound so loose that the clause on the moment generating function holds.
    const LOOSE: i64 = -(1 << 50);

    fn level() -> Level {
        Row::find(Suite::Masked65, 2, 3).unwrap().level
    }
    /// The share whose polynomial number l, of eleven, begins with these values.
    fn share(l: usize, values: &[i32]) -> Pair {
        let mut all = zeros(11);
        all[l][..values.len()].copy_from_slice(values);
        Pair { two: all.split_off(5), one: all }
    }

    #[test]
    fn each_coefficient_must_lie_in_range() {
        for l in [0, 4, 5, 10] {
            for (x, inside) in [(63, true), (64, false), (-64, true), (-65, false)] {
                assert_eq!(key_check(&level(), 6, 1 << 30, 32, LOOSE, &share(l, &[0, x])), inside);
                assert_eq!(worst_case_check(&level(), 6, 1 << 30, 1 << 20, 2048, &share(l, &[0, x])), inside);
            }
        }
    }

    #[test]
    fn each_other_clause_refuses_alone() {
        // The worst challenge: 256 ones have a large autocorrelation, and a tilt of 0 leaves the recursion at rest.
        let ones = share(0, &[1; 256]);
        assert!(key_check(&level(), 6, 1 << 19, 0, LOOSE, &ones));
        assert!(!key_check(&level(), 6, 1 << 17, 0, LOOSE, &ones));
        // The recursion fails where a term passes 2^27, here tilt times 2^20.
        let two = share(0, &[1, 1]);
        assert!(key_check(&level(), 6, 1 << 10, 16, LOOSE, &two));
        assert!(!key_check(&level(), 6, 1 << 10, 129, LOOSE, &two));
        // The bound itself: tilt times the mean of 49 * 2^21 + 1, and what the recursion adds.
        assert!(key_check(&level(), 6, 1 << 10, 16, -(1 << 31), &two));
        assert!(!key_check(&level(), 6, 1 << 10, 16, -16 * ((49 << 21) + 1), &two));
    }

    #[test]
    fn the_worst_case_needs_room_for_the_mean_and_for_the_spread() {
        // One coefficient has no spread and the mean 49 * 2^20 + 1.
        let one = share(0, &[1]);
        assert!(worst_case_check(&level(), 6, 1 << 10, (49 << 10) + 1, 2048, &one));
        assert!(!worst_case_check(&level(), 6, 1 << 10, 1, 2048, &one));
        // Two have the mean 98 * 2^20 + 1 and need a room of sqrt(4 * 2048) * 2^20, which is 90.5 * 2^20.
        let two = share(0, &[1, 1]);
        assert!(worst_case_check(&level(), 6, 1 << 10, 189 << 10, 2048, &two));
        assert!(!worst_case_check(&level(), 6, 1 << 10, 188 << 10, 2048, &two));
    }
}
