//! The score of an attempt on the grid of delta = ln 2 / 256.
use crate::params::DIM;
use crate::params::Derived;
use crate::params::LN2_WIDE;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::latent::Latent;
use zeroize::Zeroize;

/// Bits after the point of a score before its rounding.
const BITS: u32 = 80;
/// floor(2^80 delta^k / (k! (e^delta - 1))), and 0 at k = 0: the series of the chance to round up.
const UP: [u128; 9] = [
    0,
    1_207_289_910_674_101_925_331_493,
    1_634_432_808_012_152_287_431,
    1_475_133_454_021_221_026,
    998_520_111_918_420,
    540_719_843_991,
    244_009_398,
    94_383,
    31,
];
/// 2^80 (2 / delta) ln(sinh(x) / x) at x = 2^-11 delta, rounded: the mean that the dither gives back.
const DITHER: i128 = 260_138_115_340_208;

/// The padded score -<k, g> - B^2 / 2 in units of delta, with 80 bits after the point, for kc = kappa c of norm at
/// most b. On the scale 2^14 / delta of kappa the inner product is a shift away from these units.
pub fn plain(b: i64, kc: &[i64; 256], g: &[i128]) -> i128 {
    let (mut dot, mut n2) = (0i128, 0i128);
    for i in 0..256 {
        dot = dot.wrapping_add((kc[i] as i128).wrapping_mul(g[i]));
        n2 += kc[i] as i128 * kc[i] as i128;
    }
    let b2 = b as i128 * b as i128;
    let root = fixed::isqrt_wide((b2 - n2) as u128, 0);
    // dot 2^64 + root g_256 in 256 bits: the unsigned product, less 2^128 root for a negative g_256.
    let last = g[DIM - 1];
    let (hi, lo) = fixed::wide_mul(root, last as u128);
    let minus = black_box((last >> 127) as u64) as i64 as i128 as u128;
    let (lo, carry) = lo.overflowing_add((dot as u128) << 64);
    let hi = hi.wrapping_sub(root & minus).wrapping_add((dot >> 64) as u128).wrapping_add(carry as u128);
    let sum = ((hi << 50) | (lo >> 78)) as i128;
    -sum - fixed::mul_shift(b2, LN2_WIDE, 83)
}

/// 2^80 times the chance (e^(delta x) - 1) / (e^delta - 1) to round up, for x in [0, 1) with 80 bits after the point.
fn up(x: u128) -> u128 {
    let mut e = 0;
    for k in (0..UP.len()).rev() {
        let (hi, lo) = fixed::wide_mul(e, x);
        e = UP[k] + ((hi << (128 - BITS)) | (lo >> BITS));
    }
    e
}

/// The score x plus a dither from two words of 70 bits, rounded up or down by a word of 80 bits.
pub fn round_at(x: i128, u1: u128, u2: u128, u: u128) -> i64 {
    let y = x + (u1 + u2) as i128 - (1 << 70) - DITHER;
    let chance = up(y as u128 & ((1 << BITS) - 1));
    (y >> BITS) as i64 + (u.wrapping_sub(chance) >> 127) as i64
}

/// Whether three words lie in one of the two corners that are drawn again: both dithers at the top with the coin at
/// the bottom, or the reverse, read above bit 44.
fn corner(u1: u128, u2: u128, u: u128) -> bool {
    let (a, b, c) = ((u1 >> 44) as u64, (u2 >> 44) as u64, (u >> 44) as u64);
    let top = (1 << 26) - 1;
    ((a ^ top) | (b ^ top) | c == 0) | (a | b | (c ^ ((1 << 36) - 1)) == 0)
}

/// The low bits of the next bytes.
fn word(r: &mut Draw, bits: u32) -> u128 {
    let mut b = [0u8; 16];
    r.fill(&mut b[..bits.div_ceil(8) as usize]);
    u128::from_le_bytes(b) & ((1 << bits) - 1)
}

/// The padded score, rounded at random to the grid so that the mean of its exponential stays. It reads 9, 9 and 10
/// bytes. None if the pad has no room, which the key check excludes for admissible challenges. kappa has all 256
/// coefficients.
pub fn rounded(r: &mut Draw, d: &Derived, kappa: &[i64; 256], c: &[i64; 256], l: &Latent) -> Option<i64> {
    let (mut kc, _) = glaze::score::pad(kappa, c, d.b)?;
    let x = plain(d.b, &kc, &l.g);
    kc.zeroize();
    loop {
        let (u1, u2, u) = (word(r, 70), word(r, 70), word(r, BITS));
        // A second draw has chance 2^-87 and reads no score, so it is opened.
        if !ct::open(corner(u1, u2, u)) {
            return Some(round_at(x, u1, u2, u));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::latent::tests::{Steps, lines};

    #[test]
    fn vector_scores_and_chances() {
        for w in lines("s") {
            let (mut s, b) = (Steps(w[0] as u64), w[1] as i64);
            let kc = [0; 256].map(|_: i64| (s.next() >> 40) as i64 % (b / 8) - b / 16);
            let g = [0; DIM].map(|_: i128| (s.wide() >> 45) as i128 - (1 << 82));
            assert_eq!(plain(b, &kc, &g), w[2]);
            assert!((w[2] - w[3]).abs() <= 32);
        }
        for w in lines("u") {
            assert!((((up(w[0] as u128) as i128) << 8) - w[1]).abs() < 17 << 8, "{}", w[0]);
        }
        assert_eq!((lines("s").len(), lines("u").len(), lines("d")), (12, 16, vec![vec![DITHER]]));
    }

    /// The mean of exp(delta n) over dither and coin, with the coin summed exactly and the dither on a grid, is
    /// exp(delta x). A fair rounding, up with the chance of the fraction, is seen to miss it.
    #[test]
    fn the_mean_of_the_exponential_stays() {
        let delta = core::f64::consts::LN_2 / 256.0;
        let (mut worst, mut control) = (0f64, 0f64);
        for x in [0i128, 1 << 79, -(1 << 79), (3 << 80) + (1 << 69), -(500 << 80) - 77, (1 << 80) - (1 << 60)]
        {
            let (mut mean, mut fair, steps) = (0.0, 0.0, 256u128);
            for i in 0..steps * steps {
                let (u1, u2) = (((2 * (i % steps) + 1) << 61), ((2 * (i / steps) + 1) << 61));
                let (low, high) = (round_at(x, u1, u2, (1 << 80) - 1), round_at(x, u1, u2, 0));
                let y = x + (u1 + u2) as i128 - (1 << 70) - DITHER;
                let part = y as u128 & ((1 << 80) - 1);
                let chance = up(part);
                assert!(low as i128 == y >> 80 && high == low + (chance > 0) as i64);
                assert!(chance == 0 || round_at(x, u1, u2, chance - 1) == high);
                assert_eq!(round_at(x, u1, u2, chance), low);
                let below = (low as i128 * (1 << 80) - x) as f64 / 2f64.powi(80) * delta;
                let mix = |p: u128| below.exp_m1() + below.exp() * delta.exp_m1() * p as f64 / 2f64.powi(80);
                (mean, fair) = (mean + mix(chance), fair + mix(part));
            }
            let n = (steps * steps) as f64;
            (worst, control) = (worst.max((mean / n).abs()), control.max((fair / n).abs()));
        }
        assert!(worst < 1e-16 && control > 1e-7, "{worst} {control}");
    }

    #[test]
    fn corners_are_drawn_again() {
        let (top, most) = ((1u128 << 70) - 1, (1u128 << 80) - 1);
        assert!(corner(top, top, 0) && corner(0, 0, most));
        assert!(
            corner(top ^ 5, top ^ (1 << 43), (1 << 44) - 1) && corner((1 << 44) - 1, 3, most ^ (1 << 43))
        );
        for flip in [44, 69] {
            assert!(!corner(top ^ (1 << flip), top, 0) && !corner(top, top ^ (1 << flip), 0));
            assert!(
                !corner(top, top, 1 << flip) && !corner(1 << flip, 0, most) && !corner(0, 1 << flip, most)
            );
            assert!(!corner(0, 0, most ^ (1 << flip)));
        }
        assert!(!corner(top, top, most) && !corner(0, 0, 0));
    }

    /// On real latents the score lies within one step and its dither of Glaze's padded score, and has mean -B^2 / 2 and
    /// deviation B.
    #[test]
    fn scores_follow_the_padded_score() {
        let d = crate::params::derive(&crate::params::row(7, 10, 4).unwrap());
        let mut r = Draw::new("pingo/test", &[b"score"]);
        let mut kappa = [0i64; 256];
        (kappa[0], kappa[1], kappa[255]) = (d.b / 9, 900, -900);
        let c = glaze::fips::challenge(crate::params::FORMAT, &[1; 64], &[[0; 256]; 6]).1;
        let (kc, _) = glaze::score::pad(&kappa, &c, d.b).unwrap();
        let t = crate::latent::twist(&[5; 64], 0, 0, 0);
        let (delta, b, n) = (core::f64::consts::LN_2 / 256.0, 0.0845, 1000);
        // Glaze's padded score reads one number of its row, the inverse of the scale 2^22 / ln 2.
        let mut theirs = glaze::params::derive(&glaze::params::ROWS[0]);
        theirs.inverse_scale = (crate::params::LN2_WIDE + (1 << 21)) >> 22;
        let (mut sum, mut sq) = (0.0, 0.0);
        for _ in 0..n {
            let f = crate::latent::fix(&mut r);
            let l = crate::latent::draw(&mut r, &f, &t);
            let theta = glaze::score::padded(&theirs, &kc, d.b, &l) as f64 / 2f64.powi(80);
            let x = rounded(&mut r, &d, &kappa, &c, &l).unwrap() as f64 * delta;
            assert!((x - theta).abs() < 1.001 * delta);
            (sum, sq) = (sum + x + b * b / 2.0, sq + x * x);
        }
        let n = n as f64;
        assert!((sum / n).abs() < 4.5 * b / n.sqrt() && ((sq / n).sqrt() / b - 1.0).abs() < 0.1);
        kappa[0] = d.b / 6;
        let f = crate::latent::fix(&mut r);
        let l = crate::latent::draw(&mut r, &f, &t);
        assert!(rounded(&mut r, &d, &kappa, &c, &l).is_none());
    }
}
