//! Draws from the output of F: Gaussian vectors, vectors with the law of a secret key of FIPS 204, and pair masks.
//! A draw can fail, with negligible probability, and takes the same steps in both cases. A failed Gaussian draw gives
//! zeros; a failed bounded draw gives its partial output, which the caller must not use.
use crate::Digest;
use crate::Key;
use crate::arith::Pair;
use crate::arith::freeze64;
use crate::arith::zero;
use crate::fips::Poly;
use crate::fips::freeze;
use crate::frame::MASK;
use crate::frame::PIECE;
use crate::hash::f;
use crate::params::Level;
use crate::wipe::Wiped;
use core::hint::black_box;
use gauss::Block;
use gauss::Shape;
use zeroize::Zeroize;

fn keep_poly(mask: i32, p: &mut Poly) {
    for i in 0..256 {
        p[i] &= mask;
    }
}
/// Leaves x where the mask is all ones, and sets it to zero where the mask is 0.
fn keep(mask: i32, x: &mut [Poly]) {
    for l in 0..x.len() {
        keep_poly(mask, &mut x[l]);
    }
}
/// A Gaussian vector under F's key, purpose and label, and whether the draw is good.
#[inline(never)]
pub(crate) fn gaussian(
    level: &Level,
    shape: &Shape,
    key: &Key,
    purpose: u8,
    label: &Digest,
) -> (Wiped<Pair>, bool) {
    let blocks = f(key, purpose, 0, shape.blocks(), label);
    let mut out = zero(level);
    let good = shape.sample(&blocks.0, &mut out.0.one, &mut out.0.two);
    let mask = black_box(i32::from(good).wrapping_neg());
    keep(mask, &mut out.0.one);
    keep(mask, &mut out.0.two);
    #[cfg(test)]
    crate::wipe::noted::polys(&[&out.0.one[..], &out.0.two].concat());
    (out, good)
}

/// All ones if a < b, else zero, for a and b below 2^31.
fn below(a: i32, b: i32) -> i32 {
    a.wrapping_sub(b) >> 31
}
/// The numbers 0 to 255.
fn places() -> [u8; 256] {
    let mut o = [0u8; 256];
    for j in 0..256 {
        o[j] = j as u8;
    }
    o
}
/// Adds the half-byte v to kept[here], under a mask on each place.
fn place(kept: &mut [u8; 256], places: &[u8; 256], here: u8, v: u8) {
    for j in 0..256 {
        kept[j] |= v & 0u8.wrapping_sub(u8::from(places[j] == here));
    }
}
/// The value of CoeffFromHalfByte on a half-byte that it keeps.
fn coefficient(eta: i32, v: i32) -> i32 {
    if eta == 2 { 2 - (v - (5 & !below(v, 5)) - (5 & !below(v, 10))) } else { 4 - v }
}
/// CoeffFromHalfByte of FIPS 204 on each half-byte of four blocks in order: the m-th value kept becomes out[m]. No
/// branch or address follows a half-byte. It says whether 256 values were kept.
fn bounded_poly(eta: i32, blocks: &[Block], out: &mut Poly) -> bool {
    let (mut kept, places, mut count) = ([0u8; 256], places(), 0i32);
    for i in 0..1088 {
        let v = (blocks[i / 272][i % 272 / 2] >> (4 * (i % 2))) & 15;
        let keep = black_box(below(v as i32, if eta == 2 { 15 } else { 9 }));
        place(&mut kept, &places, count as u8, v & (keep & below(count, 256)) as u8);
        count = count.wrapping_sub(keep);
    }
    for j in 0..256 {
        out[j] = coefficient(eta, kept[j] as i32);
    }
    kept.zeroize();
    count >= 256
}
fn bounded_part(eta: i32, blocks: &[Block], out: &mut [Poly]) -> bool {
    let mut good = true;
    for l in 0..out.len() {
        good &= bounded_poly(eta, &blocks[4 * l..4 * l + 4], &mut out[l]);
    }
    good
}
/// A vector with uniform coefficients in -eta..eta, four blocks of F to a polynomial, and whether the draw is good.
#[inline(never)]
pub(crate) fn bounded(level: &Level, key: &Key, label: &Digest) -> (Wiped<Pair>, bool) {
    let blocks = f(key, PIECE, 0, 4 * (level.l + level.k), label);
    let mut out = zero(level);
    let one = bounded_part(level.eta, &blocks.0[..4 * level.l], &mut out.0.one);
    let two = bounded_part(level.eta, &blocks.0[4 * level.l..], &mut out.0.two);
    #[cfg(test)]
    crate::wipe::noted::polys(&[&out.0.one[..], &out.0.two].concat());
    (out, one & two)
}

/// 2^40 mod q.
const HIGH: i64 = (1 << 40) % 8_380_417;
/// The five bytes from place at on, low end first.
fn half(b: &Block, at: usize) -> i64 {
    b[at] as i64
        + b[at + 1] as i64 * (1 << 8)
        + b[at + 2] as i64 * (1 << 16)
        + b[at + 3] as i64 * (1 << 24)
        + b[at + 4] as i64 * (1 << 32)
}
/// Value p of a mask: ten bytes of block p / 13, mod q.
fn value(blocks: &[Block], p: usize) -> i32 {
    let b = &blocks[p / 13];
    let at = 10 * (p % 13);
    freeze64(half(b, at) + freeze64(half(b, at + 5)) as i64 * HIGH)
}
fn add_poly(blocks: &[Block], l: usize, sign: i32, acc: &mut Poly) {
    for i in 0..256 {
        acc[i] = freeze(acc[i] + sign * value(blocks, 256 * l + i));
    }
}
/// Adds sign times the mask under a pair key, its first counter and a label to z mod q, for a sign of 1 or -1 and z in
/// 0..q-1.
#[inline(never)]
pub(crate) fn add_mask(key: &Key, first: u32, label: &Digest, sign: i32, z: &mut [Poly]) {
    let blocks = f(key, MASK, first, (256 * z.len()).div_ceil(13), label);
    for l in 0..z.len() {
        add_poly(&blocks.0, l, sign, &mut z[l]);
    }
    #[cfg(test)]
    crate::wipe::noted::polys(z);
}
