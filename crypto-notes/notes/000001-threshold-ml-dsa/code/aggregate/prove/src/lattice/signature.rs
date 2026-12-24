//! The pieces of an ML-DSA-65 signature that the witness of O1 needs (aggregate-inner-proof.md, section 2):
//! the masks of the hint, SampleInBall over the SHAKE256 stream of eight signatures at once, and the nibbles
//! of a packed vector.

use crate::boolean::simd::load;
use crate::boolean::simd::splat;
use crate::boolean::simd::zero;
use crate::lattice::fq::Q;
use crate::lattice::set::CT_BYTES;
use crate::lattice::set::CT_WORDS;
use crate::lattice::set::K;
use crate::lattice::set::L;
use crate::lattice::set::OMEGA;
use crate::lattice::set::SIG_BYTES;
use crate::lattice::set::TAU;
use crate::lattice::set::{self};
use aggregate_simd::isa::*;

/// The offset of the hint in a signature, after c-tilde and the L polynomials of z.
pub(crate) const HINT_AT: usize = CT_BYTES + 32 * (set::Z_LOW + 1) * L;

/// HintBitUnpack (FIPS 204, Algorithm 21) of the hint bytes y: for each polynomial, a mask of 16 bits for
/// each run of 16 coefficients, and the count of its ones. None for a malformed encoding: positions that do
/// not rise, counts that fall or pass OMEGA, or a nonzero byte after the last position.
pub(crate) fn hint_masks(y: &[u8]) -> Option<([u16; 16 * K], [u16; K])> {
    let (mut h, mut n, mut at) = ([0u16; 16 * K], [0u16; K], 0usize);
    for k in 0..K {
        let end = y[OMEGA + k] as usize;
        if end < at || end > OMEGA + usize::from(!crate::honest()) {
            return None;
        }
        for i in at..end {
            if i > at && y[i - 1] >= y[i] {
                return None;
            }
            h[16 * k + y[i] as usize / 16] |= 1 << (y[i] % 16);
        }
        n[k] = (end - at) as u16;
        at = end;
    }
    y[at.min(OMEGA)..OMEGA].iter().all(|b| *b == 0).then_some((h, n))
}
/// The bytes of the SHAKE256 stream that xof8 gives: two blocks of 136 bytes, of which the slot circuit reads
/// at most 264.
pub(crate) const STREAM_BYTES: usize = 264;
/// The bytes of the stream that the slot circuit lets SampleInBall read, for a message M' of mprime_len
/// bytes.
pub(crate) fn xof_cap(mprime_len: usize) -> usize {
    if mprime_len > 71 { 136 } else { 264 }
}
/// SampleInBall (FIPS 204, Algorithm 29) from the first cap bytes of the stream: the challenge c, with TAU
/// coefficients that are 1 or q - 1. None if the bytes run out first.
pub(crate) fn ball(block: &[u8; STREAM_BYTES], cap: usize) -> Option<[u32; 256]> {
    let mut signs = u64::from_le_bytes(block[..8].try_into().unwrap());
    let (mut c, mut i) = ([0u32; 256], 256 - TAU);
    for j in &block[8..cap] {
        let j = *j as usize;
        if j <= i {
            c[i] = c[j];
            c[j] = if signs & 1 == 1 { Q - 1 } else { 1 };
            signs >>= 1;
            i += 1;
            if i == 256 {
                return Some(c);
            }
        }
    }
    None
}
/// The first STREAM_BYTES bytes of SHAKE256(c-tilde) for eight signatures at once.
#[inline(always)]
pub(crate) fn xof8(sig: [&[u8; SIG_BYTES]; 8]) -> [[u8; STREAM_BYTES]; 8] {
    // SAFETY: each load reads the eight words of an array of eight on the stack. The transmute reads two
    // arrays of 25 lanes of eight words as words: both types are arrays of u64 of one size, with no padding.
    unsafe {
        let mut st = [zero(); 25];
        for k in 0..CT_WORDS {
            st[k] = load(sig.map(|s| u64::from_le_bytes(s[8 * k..8 * k + 8].try_into().unwrap())).as_ptr());
        }
        st[CT_WORDS] = splat(0x1f);
        st[16] = splat(1 << 63);
        crate::boolean::keccak::keccak_p8(&mut st, 24);
        let mut s2 = st;
        crate::boolean::keccak::keccak_p8(&mut s2, 24);
        let st: [[[u64; 8]; 25]; 2] = core::mem::transmute([st, s2]);
        let mut o = [[0; STREAM_BYTES]; 8];
        for i in 0..8 {
            for (k, c) in o[i].as_chunks_mut::<8>().0.iter_mut().enumerate() {
                c.copy_from_slice(&st[k / 17][k % 17][i].to_le_bytes());
            }
        }
        o
    }
}
/// For byte i of a group of 64: the byte of a run of 16 packed coefficients of 20 bits that byte i takes, so
/// that the four bytes of each coefficient start at the byte that holds its lowest bit.
pub(crate) const UNP: [u8; 64] = {
    let mut t = [0; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = (i / 4 * 20 / 8 + i % 4) as u8;
        i += 1;
    }
    t
};
/// The low nibbles of the 16 lanes of v, as one word with lane 0 lowest.
#[inline(always)]
pub(crate) fn nibbles(v: __m512i) -> u64 {
    let b = _mm512_cvtepi32_epi8(v);
    const N: u64 = 0x0f0f_0f0f_0f0f_0f0f;
    _pext_u64(_mm_cvtsi128_si64(b) as u64, N) | _pext_u64(_mm_extract_epi64::<1>(b) as u64, N) << 32
}
