//! Secret samplers. Each is a pure function of a fixed, public number of coin words,
//! with no branch or memory index that depends on the coins or on a centre.

use crate::sample_table::{FAST, SLOW};
use alloc::vec;
use sylvanite_ct::{barrier32, barrier64};

/// Coin words that fill the pool of 16 magnitudes drawn from SLOW.
pub const POOL_WORDS: usize = 32;

/// Number of entries of FAST that are at most `u`, for `u < 2^31`.
#[inline(always)]
fn fast_mag(u: u32) -> u32 {
    let mut below = 0u32;
    let mut j = 0;
    while j < 96 {
        below += u.wrapping_sub(FAST[j]) >> 31;
        j += 1;
    }
    96 - below
}

/// Number of entries of SLOW that are at most `u`, for `u < 2^127`.
#[inline(always)]
fn slow_mag(u: u128) -> u128 {
    let mut below = 0u128;
    let mut j = 0;
    while j < 255 {
        below += u.wrapping_sub(SLOW[j]) >> 127;
        j += 1;
    }
    255 - below
}

/// Packs 16 magnitudes drawn from SLOW, one byte each, the first in the low byte.
#[inline(always)]
fn fill_pool(coins: &[u64]) -> u128 {
    let mut pool = 0u128;
    let mut i = 16;
    while i > 0 {
        i -= 1;
        let u = ((coins[2 * i + 1] as u128) << 64 | coins[2 * i] as u128) >> 1;
        pool = pool << 8 | slow_mag(u);
    }
    pool
}

/// One base sample from 32 coin bits: bit 0 is the sign and the rest index FAST.
/// Past the end of FAST the magnitude is taken from the pool instead.
#[inline(always)]
fn base_step(x: u32, pool: u128) -> (i32, u128) {
    let fast = fast_mag(x >> 1);
    let hit = 0u128.wrapping_sub(barrier32((fast + 32) >> 7) as u128);
    let mag = ((fast as u128) & !hit | pool & 255 & hit) as i32;
    let rest = pool & !hit | pool >> 8 & hit;
    let sign = barrier32(x & 1) as i32;
    (mag * (1 - 2 * sign), rest)
}

/// Fills `out` with base samples, two per word after the pool words.
#[inline(always)]
fn base_fill(coins: &[u64], out: &mut [i32]) {
    let mut pool = fill_pool(coins);
    let n = out.len() / 2;
    let mut i = 0;
    while i < n {
        let w = coins[POOL_WORDS + i];
        let (a, p1) = base_step(w as u32, pool);
        let (b, p2) = base_step((w >> 32) as u32, p1);
        out[2 * i] = a;
        out[2 * i + 1] = b;
        pool = p2;
        i += 1;
    }
}

/// Combines `ladder.len() + 1` base samples starting at `at`.
#[inline(always)]
fn climb(ladder: &[(i64, i64)], base: &[i32], at: usize) -> i64 {
    let mut y = base[at] as i64;
    let mut j = 0;
    while j < ladder.len() {
        let (z1, z2) = ladder[j];
        y = z1 * y + z2 * base[at + 1 + j] as i64;
        j += 1;
    }
    y
}

/// Coin words that `gauss` reads for `n` outputs.
pub fn gauss_words(ladder: &[(i64, i64)], n: usize) -> usize {
    POOL_WORDS + (n * (ladder.len() + 1) + 1) / 2
}

/// Fills `out` with centred discrete Gaussians of the ladder's width. The ladder must be
/// admissible (SPEC.md section 5) and the call may use at most 2^17 base samples.
pub fn gauss(ladder: &[(i64, i64)], coins: &[u64], out: &mut [i64]) {
    sylvanite_ct::avx2! { out =>
        let n = out.len();
        let levels = ladder.len() + 1;
        let mut base = vec![0i32; (n * levels + 1) / 2 * 2];
        base_fill(coins, &mut base);
        let mut i = 0;
        while i < n {
            out[i] = climb(ladder, &base, i * levels);
            i += 1;
        }
    }
}

/// Rounds `(x - 2^kappa c) / 2^kappa` to an integer, `c` a 128-bit fraction read in
/// [-1/2, 1/2). The part of `2^kappa c` below one is rounded up with that probability,
/// decided by the word `w`.
fn coset_round(kappa: u32, c: u128, x: i64, w: u64) -> i64 {
    let top = (c >> (128 - kappa)) as i64 - ((barrier64((c >> 127) as u64) as i64) << kappa);
    let frac = (c >> (64 - kappa)) as u64;
    let up = barrier64(((w as u128).wrapping_sub(frac as u128) >> 127) as u64) as i64;
    (x - top - up + (1i64 << (kappa - 1))) >> kappa
}

/// Coin words that `coset` reads for `n` outputs.
pub fn coset_words(ladder: &[(i64, i64)], n: usize) -> usize {
    gauss_words(ladder, n) + n
}

/// Sets `out[i] = k` with `k + c` Gaussian of width (ladder width) / 2^kappa about an offset in
/// (-1/2, 1/2] that is independent of `c`, where `c` is `c[i] / 2^128` reduced to [-1/2, 1/2).
/// Needs 1 <= kappa <= 60 and the conditions of `gauss`.
pub fn coset(ladder: &[(i64, i64)], kappa: u32, c: &[u128], coins: &[u64], out: &mut [i64]) {
    let n = out.len();
    let at = gauss_words(ladder, n);
    gauss(ladder, coins, out);
    let mut i = 0;
    while i < n {
        out[i] = coset_round(kappa, c[i], out[i], coins[at + i]);
        i += 1;
    }
}

/// Centred binomial samples b0 + b1 - b2 - b3, one per nibble, 16 per word.
pub fn cbd2(coins: &[u64], out: &mut [i64]) {
    let mut i = 0;
    while i < out.len() {
        let v = coins[i / 16] >> (4 * (i % 16));
        out[i] = ((v & 1) + (v >> 1 & 1)) as i64 - ((v >> 2 & 1) + (v >> 3 & 1)) as i64;
        i += 1;
    }
}

/// Uniform bits, 64 per word, low bit first.
pub fn bits(coins: &[u64], out: &mut [u64]) {
    let mut i = 0;
    while i < out.len() {
        out[i] = coins[i / 64] >> (i % 64) & 1;
        i += 1;
    }
}

/// floor(w n / 2^64), an index below `n`.
fn index_below(w: u64, n: u32) -> u32 {
    let n = n as u64;
    let c = (w & 0xffff_ffff) * n >> 32;
    ((w >> 32) * n + c >> 32) as u32
}

/// All ones if `a == b` and zero otherwise, for `a, b < 2^31`.
fn eq_mask(a: u32, b: u32) -> u32 {
    0u32.wrapping_sub(barrier32((a ^ b).wrapping_sub(1) >> 31))
}

/// Writes `top` to `v[j]` if `j < i` and returns the xor of the old and new values,
/// touching every entry below `i <= 2^31`.
fn put_secret(v: &mut [u32], i: usize, j: u32, top: u32) -> u32 {
    let mut diff = 0u32;
    let mut t = 0;
    while t < i {
        let a = v[t];
        let d = (a ^ top) & eq_mask(t as u32, j);
        v[t] = a ^ d;
        diff = diff | d;
        t += 1;
    }
    diff
}

/// Swaps `v[i]` and `v[j]`, for `j <= i < 2^31`.
fn swap_secret(v: &mut [u32], i: usize, j: u32) {
    let top = v[i];
    let diff = put_secret(v, i, j, top);
    v[i] = top ^ diff;
}

/// Fisher-Yates shuffle of `v`, one word per entry.
pub fn shuffle(coins: &[u64], v: &mut [u32]) {
    let mut i = 0;
    while i < v.len() {
        let j = index_below(coins[i], i as u32 + 1);
        swap_secret(v, i, j);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    const BETA: [(i64, i64); 16] = [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (9, 33516823708), (9, 303507747290), (9, 2748379544128), (9, 24887635277860), (3, 1182310628288431)];

    fn coins(n: usize) -> Vec<u64> {
        let mut s = 1u64;
        (0..n).map(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s }).collect()
    }

    fn sum(v: impl Iterator<Item = i64>) -> u64 {
        v.enumerate().fold(0u64, |a, (i, x)| a.wrapping_add((i as u64 + 1).wrapping_mul(x as u64)))
    }

    // Expected values come from params/sampler.py on the same coins.
    #[test]
    fn matches_reference() {
        let mut c = coins(400);
        for i in (32..400).step_by(9) { c[i] |= 0xffff_fc00; } // forces 23 pool draws, past the end
        let mut o = vec![0i64; 101];
        gauss(&[(9, 1), (9, 8), (1, 84)], &c, &mut o);
        assert_eq!(sum(o.into_iter()), 851399);
        let c = coins(400);
        let cs: Vec<u128> = (0..33).map(|i| (c[i] as u128) << 64 | c[i + 1] as u128).collect();
        let mut o = vec![0i64; 33];
        coset(&BETA, 52, &cs, &c, &mut o);
        assert_eq!(sum(o.into_iter()), 277);
        let mut o = vec![0i64; 100];
        cbd2(&c, &mut o);
        assert_eq!(sum(o.into_iter()), 602);
        let mut b = vec![0u64; 100];
        bits(&c, &mut b);
        assert_eq!(sum(b.into_iter().map(|x| x as i64)), 844);
        let mut v: Vec<u32> = (0..225).collect();
        shuffle(&c, &mut v);
        assert_eq!(sum(v.into_iter().map(|x| x as i64)), 2794673);
    }

    #[test]
    fn coset_mean_and_variance() {
        // Ten calls, each within the limit on base samples.
        let (n, each) = (70000, coset_words(&BETA, 7000));
        let (c, mut o) = (coins(10 * each), vec![0i64; n]);
        o.chunks_mut(7000).zip(c.chunks(each)).for_each(|(o, c)| coset(&BETA, 52, &[3u128 << 126; 7000], c, o));
        let mean = o.iter().map(|&k| k as f64 - 0.25).sum::<f64>() / n as f64;
        let var = o.iter().map(|&k| (k as f64 - 0.25) * (k as f64 - 0.25)).sum::<f64>() / n as f64;
        // The standard error of the mean is 0.021, and a sampler that ignores the centre is off by 0.25.
        assert!(mean.abs() < 0.1 && (var / (196.0 / 6.2832 + 1.0 / 12.0) - 1.0).abs() < 0.03);
    }

    #[test]
    fn indices_match_wide_arithmetic() {
        for n in [2, 3, 7, 255, 256, 300, 70001, u32::MAX >> 1] {
            // The least words with each index, and those before them.
            for k in 1..n.min(400) {
                let w = ((k as u128) << 64).div_ceil(n as u128) as u64;
                assert_eq!([index_below(w - 1, n), index_below(w, n)], [k - 1, k]);
            }
            assert_eq!(index_below(u64::MAX, n), n - 1);
        }
        let (c, mut v) = (coins(600), (0..600).collect::<Vec<u32>>());
        let mut want = v.clone();
        (0..600).for_each(|i| want.swap(i, (c[i] as u128 * (i as u128 + 1) >> 64) as usize));
        shuffle(&c, &mut v);
        assert_eq!(v, want);
        assert_eq!(coset_words(&BETA, 10), 32 + 85 + 10);
    }

    #[test]
    fn secret_writes_stay_below_the_limit() {
        let mut v = [1, 2, 4];
        assert_eq!((put_secret(&mut v, 2, 2, 8), v), (0, [1, 2, 4]));
        assert_eq!((put_secret(&mut v, 3, 1, 8), v), (2 ^ 8, [1, 8, 4]));
    }
}
