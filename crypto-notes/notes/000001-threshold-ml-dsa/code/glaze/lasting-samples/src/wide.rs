//! Residues modulo Q2 = P Q, as integers in [0, Q2), and the two moduli of values.
use crate::draws::mod_p;
use crate::zq::{self, FOLD, Q, Zq};
use core::hint::black_box;
use core::ops::{Add, Mul, Sub};
use mldsa::keccak::Stream;
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use zeroize::Zeroize;

/// Bytes of a residue.
pub const BYTES: usize = 22;
/// Q2.
pub const Q2: I192 = Q.mul_u64(P);
/// floor(2^238 / Q2).
const RECIPROCAL: u64 = 4_923_939_700_873_696_147;
/// The inverse of P modulo 2^192.
const OVER_P: [u64; 3] = [0x29a6_f487_bfe2_0001, 0x45a4_42be_ec75_3f2e, 0x966c_cd41_4178_a131];
/// The inverse of Q modulo P.
const OVER_Q: Fp = Fp::residue(5_523_276_209_620);

/// 2^88 modulo P.
const STEP: Fp = Fp::residue(((1u128 << 88) % P as u128) as u64);

/// x, or x - m if x is m or more.
#[inline(always)]
fn less(x: I192, m: I192) -> I192 {
    let y = x.sub(m);
    I192::select(black_box(y.sign()), x, y)
}

/// x modulo Q2, for any x below 2^190 in size, in fixed time.
#[inline]
pub fn reduce(x: I192) -> I192 {
    // The estimate misses the quotient by one at most, on either side.
    let estimate = ((x.0[2] as i64 as i128).wrapping_mul(RECIPROCAL as i128) >> 110) as i64;
    less(less(x.sub(Q2.mul_i64(estimate.wrapping_sub(1))), Q2), Q2)
}

/// The residue of a number below 2^208, from its low 192 bits and its bits from 144 on.
#[inline(always)]
pub(crate) fn reduce_long(low: I192, top: u64) -> I192 {
    less(low.sub(Q2.mul_u64(((top as u128).wrapping_mul(RECIPROCAL as u128) >> 94) as u64)), Q2)
}

/// a b modulo Q2 for residues, in fixed time.
pub fn times(a: I192, b: I192) -> I192 {
    let low = (Zq::from_big(a) * Zq::from_big(b)).value();
    low.add(((mod_p(a) * mod_p(b) - mod_p(low)) * OVER_Q).lifted())
}

/// The number in 22 bytes.
#[inline(always)]
pub(crate) fn number(b: &[u8]) -> I192 {
    let mut x = [[0u8; 8]; 3];
    x[0].copy_from_slice(&b[..8]);
    x[1].copy_from_slice(&b[8..16]);
    x[2][..6].copy_from_slice(&b[16..BYTES]);
    I192([u64::from_le_bytes(x[0]), u64::from_le_bytes(x[1]), u64::from_le_bytes(x[2])])
}

/// Uniform residues: the number in 22 bytes, again at Q2 or above. Only the refusals show.
pub fn fill(s: &mut Stream, out: &mut [I192]) {
    let (mut b, mut done) = ([0u8; BYTES], 0);
    while done < out.len() {
        s.squeeze(&mut b);
        out[done] = number(&b);
        done += ct::open(out[done].less(Q2) & 1) as usize;
    }
    b.zeroize();
}

/// Appends residues in 22 bytes each, in fixed time. It reserves no more than it appends.
pub fn pack(values: &[I192], out: &mut Vec<u8>) {
    out.reserve_exact(BYTES * values.len());
    for i in 0..values.len() {
        out.extend_from_slice(&values[i].0[0].to_le_bytes());
        out.extend_from_slice(&values[i].0[1].to_le_bytes());
        out.extend_from_slice(&values[i].0[2].to_le_bytes()[..6]);
    }
}

/// Reads count residues, each below Q2, from exactly these bytes.
pub fn unpack(bytes: &[u8], count: usize) -> Option<Vec<I192>> {
    if bytes.len() != BYTES * count {
        return None;
    }
    let (mut out, mut below) = (Vec::with_capacity(count), 1);
    for i in 0..count {
        out.push(number(&bytes[BYTES * i..BYTES * (i + 1)]));
        below &= out[i].less(Q2);
    }
    if ct::open(below) == 1 { Some(out) } else { None }
}

/// The modulus p of a place: P or Q.
pub trait Modulus:
    Copy + Default + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + zeroize::DefaultIsZeroes
{
    /// cut_p.
    const CUT: u32;
    /// Bits of a sample.
    const BITS: u32 = 176 - Self::CUT;
    /// ce_p = Q2 / p.
    const CELL: I192;
    /// ce_p times the value, in fixed time.
    fn lifted(self) -> I192;
    /// Quotient and rest by ce_p of a number in [0, Q2), in fixed time.
    fn split(x: I192) -> (Self, I192);
    /// The residue of an integer below 2^43 in size, in fixed time.
    fn small(x: i64) -> Self;
    /// The sum of a_i b_i, in fixed time.
    fn dot(a: &[Self], b: &[Self]) -> Self;
    /// Appends residues, packed as one list, in fixed time. It reserves no more than it appends.
    fn pack(values: &[Self], out: &mut Vec<u8>);
}

impl Modulus for Fp {
    const CUT: u32 = 117;
    const CELL: I192 = Q;

    #[inline]
    fn lifted(self) -> I192 {
        Q.mul_u64(self.value())
    }

    #[inline]
    fn split(x: I192) -> (Fp, I192) {
        // 2^132 is Q + FOLD, so the top bits miss the quotient by one at most.
        let high = x.0[2] >> 4;
        let rest = I192([x.0[0], x.0[1], x.0[2] & 15]).add(I192([high.wrapping_mul(FOLD), 0, 0]));
        let under = black_box(rest.sub(Q).sign());
        (Fp::residue(high.wrapping_add(1).wrapping_add(under)), I192::select(under, rest, rest.sub(Q)))
    }

    #[inline]
    fn small(x: i64) -> Fp {
        Fp::reduce((x as u64).wrapping_add(P))
    }

    fn dot(a: &[Fp], b: &[Fp]) -> Fp {
        Fp::dot(a, b)
    }

    fn pack(values: &[Fp], out: &mut Vec<u8>) {
        out.reserve_exact((44 * values.len()).div_ceil(8));
        for i in 0..values.len().div_ceil(2) {
            let next = if 2 * i + 1 < values.len() { values[2 * i + 1].value() } else { 0 };
            let both = values[2 * i].value() as u128 | (next as u128) << 44;
            out.extend_from_slice(&both.to_le_bytes()[..if 2 * i + 1 < values.len() { 11 } else { 6 }]);
        }
    }
}

impl Modulus for Zq {
    const CUT: u32 = 28;
    const CELL: I192 = I192([P, 0, 0]);

    #[inline]
    fn lifted(self) -> I192 {
        self.value().mul_u64(P)
    }

    #[inline]
    fn split(x: I192) -> (Zq, I192) {
        // P divides x less its rest, so the quotient is a product modulo 2^192.
        let (high, low) = (x.shr(88).low_i128() as u128, x.low_i128() as u128 & ((1 << 88) - 1));
        let rest = I192([Fp::reduce_wide(Fp::reduce_wide(high).times(STEP).wrapping_add(low)).value(), 0, 0]);
        let y = x.sub(rest);
        let (high, top) = (y.mul_u64(OVER_P[1]), y.0[0].wrapping_mul(OVER_P[2]));
        let quotient = y.mul_u64(OVER_P[0]).add(I192([0, high.0[0], high.0[1].wrapping_add(top)]));
        (Zq::from_words(quotient.low_i128() as u128, quotient.0[2]), rest)
    }

    #[inline]
    fn small(x: i64) -> Zq {
        Zq::from_i64(x)
    }

    fn dot(a: &[Zq], b: &[Zq]) -> Zq {
        zq::dot(a, b)
    }

    fn pack(values: &[Zq], out: &mut Vec<u8>) {
        out.reserve_exact(zq::bytes(values.len()));
        zq::pack(values, out);
    }
}
