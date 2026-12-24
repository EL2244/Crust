//! The integer program of the score: from a nonce, a shift, two pad values and a dither to the count of a group.
//! Scores are integers in the unit ln 2 / 2^65. All inputs but the row and the challenge are secret, so no step
//! branches on a value.
use crate::Digest;
use crate::group::Group;
use crate::link::Link;
use crate::params::Row;
use crate::wipe::Wiped;
use core::hint::black_box;
use gauss::Planes;
use gauss::Poly;
use rime::parts::Vector;

/// RL = 2^127 / ln 2, and RS = 2^126 / (ln 2)^2 over 1 + 2^-28 + 2^-56 + 2^-84, both rounded down.
const RL: u128 = 245_461_841_629_398_282_873_184_673_143_046_618_760;
const RS: u128 = 177_063_290_163_490_348_481_642_059_157_802_705_261;
/// 2^127 (2^(1 / 2^g) - 1), rounded down, at g = 3 and at g = 4.
const KAP: [u128; 2] =
    [15_399_092_747_990_707_263_439_768_495_925_312_656, 7_532_793_738_471_517_003_159_606_440_586_690_994];
/// The terms of the series of the logarithm.
const TERMS: usize = 20;

/// The constants of a row.
pub(crate) struct Scale {
    c0: i128,
    k1: i128,
    m0: u64,
    k2: u128,
    kap: u128,
    shift: u32,
    /// RL over k, at place k - 1.
    series: [u128; TERMS],
    /// The sampler of the eight values of two pad values.
    planes: Planes,
}
impl Scale {
    pub(crate) fn new(row: &Row) -> Self {
        let (v, square) = (u128::from(row.v), u128::from(row.bnd * row.bnd));
        let mut series = [0; TERMS];
        for k in 0..TERMS {
            series[k] = RL / (k as u128 + 1);
        }
        Self {
            c0: (((RL >> 2) / 600_000_000 * (200_000 * u128::from(row.level) + 3 * square)) >> 60) as i128,
            k1: ((RL >> 14) / (96 * v)) as i128,
            m0: (288 * v * square) as u64,
            k2: RS / (225_000_000 * v),
            kap: KAP[usize::from(row.g == 4)],
            shift: 65 - row.g,
            series,
            planes: Planes::new((1 << 31, 1), 1),
        }
    }
}

/// The two pad values and the 64 bits of the dither of an attempt, each as a word.
pub(crate) type Noise = Wiped<[i64; 3]>;

/// The integer of eight bytes from place at on.
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3], b[at + 4], b[at + 5], b[at + 6], b[at + 7]])
}
/// The pad value of the four values from place at on.
fn pad_value(x: &Poly, at: usize) -> i64 {
    let mut sum = 0i64;
    for r in 0..4 {
        sum = sum.wrapping_add(i64::from(x[at + r]) << (14 * r));
    }
    sum
}
/// The noise from the bytes of the pad values and of the dither, or None if the draw fails.
#[inline(never)]
fn shaped(scale: &Scale, pads: &[u8], dither: &[u8]) -> Option<Noise> {
    let mut words = Wiped::new(vec![0u64; scale.planes.words()]);
    for p in 0..words.0.len() {
        words.0[p] = word(pads, 8 * p);
    }
    let mut x = Wiped::new(vec![[0i32; 256]; 1]);
    if !ct::open(scale.planes.sample(&words.0, &mut x.0)) {
        return None;
    }
    let mut out = Wiped::new([0; 3]);
    out.0[0] = pad_value(&x.0[0], 0);
    out.0[1] = pad_value(&x.0[0], 4);
    out.0[2] = word(dither, 0) as i64;
    Some(out)
}
/// The noise of attempt j of a group, or None if the draw fails.
pub(crate) fn noise(g: &Group, link: &Link, toss: &Digest, j: u16) -> Option<Noise> {
    let pads = link.stream(b"score-pad").part(toss).word(j).stream(8 * g.scale.planes.words());
    let dither = link.stream(b"dither").part(toss).word(j).secret::<8>();
    shaped(&g.scale, &pads.0, &dither.0[..])
}

/// The product of two values over 2^127, low by less than four units. The true product must lie below 2.
fn mul(a: u128, b: u128) -> u128 {
    let (a1, a0) = (a >> 64, a & 0xffff_ffff_ffff_ffff);
    let (b1, b0) = (b >> 64, b & 0xffff_ffff_ffff_ffff);
    (a1.wrapping_mul(b1) << 1).wrapping_add(a1.wrapping_mul(b0) >> 63).wrapping_add(a0.wrapping_mul(b1) >> 63)
}
/// The largest integer whose square is at most x.
fn isqrt(x: u128) -> u128 {
    let (mut x, mut r) = (x, 0u128);
    for step in 0..64 {
        let bit = 1u128 << (126 - 2 * step);
        let t = r.wrapping_add(bit);
        let less = x.wrapping_sub(t);
        let borrow = (((!x & t) | (!(x ^ t) & less)) >> 127) as u64;
        let half = black_box(borrow.wrapping_sub(1));
        let take = (u128::from(half) << 64) | u128::from(half);
        x = x.wrapping_sub(t & take);
        r = (r >> 1).wrapping_add(bit & take);
    }
    r
}
/// 2^65 log2(1 + z), for z = U (2^(1 / 2^g) - 1) and U = u / 2^64.
fn dither(scale: &Scale, u: u64) -> i128 {
    let z = mul(u128::from(u) << 63, scale.kap);
    let mut p = scale.series[TERMS - 1];
    for step in 1..TERMS {
        p = scale.series[TERMS - 1 - step].wrapping_sub(mul(p, z));
    }
    (mul(p, z) >> 62) as i128
}
/// x', from P = wt(y, w), S = wt(w, w), the second pad value and the bits of the dither.
fn total(scale: &Scale, p: i64, s: i64, second: i64, u: u64) -> i128 {
    let room = scale.m0.wrapping_sub((s as u64).wrapping_mul(100_000_000));
    let weight = isqrt(u128::from(room).wrapping_mul(scale.k2).wrapping_sub(1 << 118));
    let shift = i128::from(p).wrapping_mul(scale.k1) >> 48;
    let pad = (weight as i128).wrapping_mul(i128::from(second)) >> 59;
    scale.c0.wrapping_add(shift).wrapping_sub(pad).wrapping_add(dither(scale, u))
}
fn dots(a: &[Poly], b: &[Poly]) -> i64 {
    let mut s = 0i64;
    for l in 0..a.len() {
        for i in 0..256 {
            s = s.wrapping_add(i64::from(a[l][i]).wrapping_mul(i64::from(b[l][i])));
        }
    }
    s
}
/// The inner product of the first parts plus 32 times that of the second parts.
fn wt(a: &Vector, b: &Vector) -> i64 {
    dots(a.one(), b.one()).wrapping_add(dots(a.two(), b.two()) << 5)
}

/// The count of a group, for its nonce y, the shift w = c (3 x_G) and its noise. The share has passed the key check,
/// and the filter has admitted c.
#[inline(never)]
pub(crate) fn count(scale: &Scale, y: &Vector, w: &Vector, noise: &Noise) -> i64 {
    let x = total(scale, wt(y, w), wt(w, w), noise.0[1], noise.0[2] as u64);
    (x.wrapping_sub(i128::from(noise.0[0])) >> scale.shift) as i64
}

/// The crate's own tests can turn the verdict on a draw to a failure.
#[cfg(test)]
use crate::switch::draws as ct;

#[cfg(test)]
mod tests;
