//! Kernels for AVX-512 of Keccak-f[1600], which the SHAKE calls of FIPS 204 use, and of SHA-512.
//! SHA-512 is the outer hash of moraine-flat.md, section 2.
//! One state lives in 128-bit registers, a word to each register.
//! Eight states live in 512-bit registers, one state to each 64-bit lane.
#![allow(unsafe_code, reason = "vector instructions")]
use super::Eight;
use aggregate_hash::Blocks;
use aggregate_hash::Lanes;
use aggregate_hash::States;
use aggregate_hash::Words;
use aggregate_hash::keccak::f1600;
use aggregate_hash::keccak::f1600_head;
use core::arch::x86_64::*;

/// Implements the word operations of a Keccak round for one width of register.
macro_rules! lanes {
    ($name:ident, $splat:ident, $xor:ident, $logic:ident, $rol:ident) => {
        impl Lanes for $name {
            #[inline(always)]
            fn splat(x: u64) -> Self {
                // SAFETY: the module is built only with AVX-512 VL, and the instruction touches registers alone.
                Self(unsafe { $splat(x as i64) })
            }
            #[inline(always)]
            fn xor(self, b: Self) -> Self {
                // SAFETY: the module is built only with AVX-512 VL, and the instruction touches registers alone.
                Self(unsafe { $xor(self.0, b.0) })
            }
            // Table 0x96 is the XOR of all three inputs.
            #[inline(always)]
            fn xor3(self, b: Self, c: Self) -> Self {
                // SAFETY: the module is built only with AVX-512 VL, and the instruction touches registers alone.
                Self(unsafe { $logic::<0x96>(self.0, b.0, c.0) })
            }
            // One rotate instruction takes the count L, so the complementary count R goes unused.
            #[inline(always)]
            fn rol<const L: i32, const R: i32>(self) -> Self {
                // SAFETY: the module is built only with AVX-512 VL, and the instruction touches registers alone.
                Self(unsafe { $rol::<L>(self.0) })
            }
            // Table 0xd2 is a XOR (NOT b AND c), the step chi of Keccak.
            #[inline(always)]
            fn chi(self, b: Self, c: Self) -> Self {
                // SAFETY: the module is built only with AVX-512 VL, and the instruction touches registers alone.
                Self(unsafe { $logic::<0xd2>(self.0, b.0, c.0) })
            }
        }
    };
}
/// One word in the low half of a 128-bit register.
#[derive(Clone, Copy)]
struct X1(__m128i);
lanes!(X1, _mm_cvtsi64_si128, _mm_xor_si128, _mm_ternarylogic_epi64, _mm_rol_epi64);
/// One word of each of eight states, in a 512-bit register.
#[derive(Clone, Copy)]
pub struct X8(__m512i);
lanes!(X8, _mm512_set1_epi64, _mm512_xor_si512, _mm512_ternarylogic_epi64, _mm512_rol_epi64);

/// Runs one Keccak state with a word to each register.
///
/// Thirty-two registers hold the state without spills, and three-input logic shortens each step.
#[derive(Clone, Copy, Debug, Default)]
pub struct InVectors;
impl States for InVectors {
    type W = u64;
    #[inline(always)]
    fn splat(&self, x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn xor(&self, a: u64, b: u64) -> u64 {
        a ^ b
    }
    fn f1600(&self, s: &mut [u64; 25]) {
        let mut a = s.map(X1::splat);
        f1600(&mut a);
        // SAFETY: the instruction reads a register alone, and every x86-64 processor has it.
        *s = a.map(|x| unsafe { _mm_cvtsi128_si64(x.0) } as u64)
    }
}

/// Runs eight Keccak states or eight SHA-512 blocks at once, one to each 64-bit lane.
#[derive(Clone, Copy, Debug, Default)]
pub struct EightLanes;
impl States for EightLanes {
    type W = X8;
    #[inline(always)]
    fn splat(&self, x: u64) -> X8 {
        X8::splat(x)
    }
    #[inline(always)]
    fn xor(&self, a: X8, b: X8) -> X8 {
        a.xor(b)
    }
    fn f1600(&self, s: &mut [X8; 25]) {
        f1600(s)
    }
    #[inline(always)]
    fn f1600_head<const D: usize>(&self, s: [X8; 25]) -> [X8; D] {
        f1600_head(s)
    }
}
impl Words for X8 {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self::splat(x)
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        // SAFETY: the module is built only with AVX-512, and the instruction touches registers alone.
        Self(unsafe { _mm512_add_epi64(self.0, b.0) })
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        Lanes::xor3(self, b, c)
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        Lanes::rol::<L, R>(self)
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        // SAFETY: the module is built only with AVX-512, and the instruction touches registers alone.
        Self(unsafe { _mm512_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        // SAFETY: the module is built only with AVX-512, and the instruction touches registers alone.
        Self(unsafe { _mm512_srli_epi64::<7>(self.0) })
    }
    // Table 0xca takes b where a is set and c elsewhere.
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        // SAFETY: the module is built only with AVX-512, and the instruction touches registers alone.
        Self(unsafe { _mm512_ternarylogic_epi64::<0xca>(self.0, b.0, c.0) })
    }
    // Table 0xe8 is the majority of the three inputs.
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        // SAFETY: the module is built only with AVX-512, and the instruction touches registers alone.
        Self(unsafe { _mm512_ternarylogic_epi64::<0xe8>(self.0, b.0, c.0) })
    }
}
impl Blocks for EightLanes {
    type V = X8;
    #[inline(always)]
    fn all(&self, x: u64) -> X8 {
        X8::splat(x)
    }
    #[inline(always)]
    fn mix(&self, a: X8, b: X8) -> X8 {
        a.xor(b)
    }
    /// Reverses the bytes of each word: adjacent bytes swap, then the four 16-bit pieces reverse.
    ///
    /// Each stage chooses under a mask between two rotations.
    #[inline(always)]
    fn turn(&self, a: X8) -> X8 {
        let pairs = X8::splat(0xff00_ff00_ff00_ff00).ch(Lanes::rol::<8, 56>(a), Lanes::rol::<56, 8>(a));
        X8::splat(0xffff_0000_ffff_0000).ch(Lanes::rol::<48, 16>(pairs), Lanes::rol::<16, 48>(pairs))
    }
    #[inline(always)]
    fn compress(&self, h: &mut [X8; 8], block: &[X8; 16]) {
        aggregate_hash::sha512::compress(h, block)
    }
}
impl Eight for EightLanes {
    #[inline(always)]
    fn join(words: [u64; 8]) -> X8 {
        // SAFETY: both types are 64 bytes, and every bit pattern of one is a valid value of the other.
        X8(unsafe { core::mem::transmute::<[u64; 8], __m512i>(words) })
    }
    #[inline(always)]
    fn split(w: X8) -> [u64; 8] {
        // SAFETY: both types are 64 bytes, and every bit pattern of one is a valid value of the other.
        unsafe { core::mem::transmute::<__m512i, [u64; 8]>(w.0) }
    }
    #[inline(always)]
    fn transpose(rows: [X8; 8]) -> [X8; 8] {
        let [r0, r1, r2, r3, r4, r5, r6, r7] = rows.map(|r| r.0);
        // SAFETY: the module is built only with AVX-512, and the instructions touch registers alone.
        unsafe {
            // Pairs of words interleave first, and then quarters of registers move in two steps.
            let pairs = |a, b| (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
            let quarters = |a, b| (_mm512_shuffle_i64x2::<0x88>(a, b), _mm512_shuffle_i64x2::<0xdd>(a, b));
            let ((a0, a1), (a2, a3)) = (pairs(r0, r1), pairs(r2, r3));
            let ((a4, a5), (a6, a7)) = (pairs(r4, r5), pairs(r6, r7));
            let ((b0, b2), (b1, b3)) = (quarters(a0, a2), quarters(a1, a3));
            let ((b4, b6), (b5, b7)) = (quarters(a4, a6), quarters(a5, a7));
            let ((c0, c4), (c1, c5)) = (quarters(b0, b4), quarters(b1, b5));
            let ((c2, c6), (c3, c7)) = (quarters(b2, b6), quarters(b3, b7));
            [c0, c1, c2, c3, c4, c5, c6, c7].map(X8)
        }
    }
}
