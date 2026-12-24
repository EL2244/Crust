//! Eight hash states for AVX2, carried as two runs of four states in 256-bit registers.
//! Keccak-f1600 serves FIPS 204's SHAKE calls, and SHA-512 serves the outer hash (moraine-flat.md, section 2).
#![allow(unsafe_code, reason = "vector instructions")]
use super::Eight;
use aggregate_hash::Blocks;
use aggregate_hash::Lanes;
use aggregate_hash::States;
use aggregate_hash::Words;
use aggregate_hash::keccak::f1600;
use core::arch::x86_64::*;
use core::array::from_fn;

/// One 64-bit word of each of four states, in one AVX2 register.
#[derive(Clone, Copy)]
pub struct X4(__m256i);
impl Lanes for X4 {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        // SAFETY: the module is built only with AVX2, and the instruction touches registers alone.
        Self(unsafe { _mm256_set1_epi64x(x as i64) })
    }
    #[inline(always)]
    fn xor(self, b: Self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instruction touches registers alone.
        Self(unsafe { _mm256_xor_si256(self.0, b.0) })
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
        Self(unsafe { _mm256_or_si256(_mm256_slli_epi64::<L>(self.0), _mm256_srli_epi64::<R>(self.0)) })
    }
    #[inline(always)]
    fn chi(self, b: Self, c: Self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
        Self(unsafe { _mm256_xor_si256(self.0, _mm256_andnot_si256(b.0, c.0)) })
    }
}

/// Eight states, held as two runs of four: states 0 to 3 in the first register, 4 to 7 in the second.
#[derive(Clone, Copy, Debug, Default)]
pub struct TwoFours;
impl States for TwoFours {
    type W = [X4; 2];
    #[inline(always)]
    fn splat(&self, x: u64) -> Self::W {
        [X4::splat(x); 2]
    }
    #[inline(always)]
    fn xor(&self, a: Self::W, b: Self::W) -> Self::W {
        [a[0].xor(b[0]), a[1].xor(b[1])]
    }
    /// Applies Keccak-f1600 to each run of four states in turn.
    fn f1600(&self, s: &mut [Self::W; 25]) {
        for half in 0..2 {
            let mut four = s.map(|w| w[half]);
            f1600(&mut four);
            for (w, x) in s.iter_mut().zip(four) {
                w[half] = x
            }
        }
    }
}
impl Words for X4 {
    #[inline(always)]
    fn all(x: u64) -> Self {
        Self::splat(x)
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instruction touches registers alone.
        Self(unsafe { _mm256_add_epi64(self.0, b.0) })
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
        // SAFETY: the module is built only with AVX2, and the instruction touches registers alone.
        Self(unsafe { _mm256_srli_epi64::<6>(self.0) })
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instruction touches registers alone.
        Self(unsafe { _mm256_srli_epi64::<7>(self.0) })
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
        Self(unsafe { _mm256_xor_si256(c.0, _mm256_and_si256(self.0, b.xor(c).0)) })
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
        Self(unsafe { _mm256_xor_si256(b.0, _mm256_and_si256(self.xor(b).0, b.xor(c).0)) })
    }
}
impl Blocks for TwoFours {
    type V = [X4; 2];
    #[inline(always)]
    fn all(&self, x: u64) -> Self::V {
        self.splat(x)
    }
    #[inline(always)]
    fn mix(&self, a: Self::V, b: Self::V) -> Self::V {
        self.xor(a, b)
    }
    /// Reverses the bytes of each word, since SHA-512 reads its words big-endian.
    #[inline(always)]
    fn turn(&self, a: Self::V) -> Self::V {
        // Each 128-bit lane takes byte 7 - i of its low word and byte 15 - i of its high word.
        let (low, high) = (0x0001_0203_0405_0607, 0x0809_0a0b_0c0d_0e0f);
        // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
        a.map(|x| X4(unsafe { _mm256_shuffle_epi8(x.0, _mm256_set_epi64x(high, low, high, low)) }))
    }
    /// Runs the SHA-512 compression on each run of four states in turn.
    fn compress(&self, h: &mut [Self::V; 8], block: &[Self::V; 16]) {
        for half in 0..2 {
            let mut four = h.map(|w| w[half]);
            aggregate_hash::sha512::compress(&mut four, &block.map(|w| w[half]));
            for (w, x) in h.iter_mut().zip(four) {
                w[half] = x
            }
        }
    }
}
impl Eight for TwoFours {
    /// Makes one word of the eight states, with entry i of `words` as state i's word.
    #[inline(always)]
    fn join(words: [u64; 8]) -> Self::W {
        // SAFETY: both types are 64 bytes, and every value of one is a value of the other.
        unsafe { core::mem::transmute::<[u64; 8], [__m256i; 2]>(words) }.map(X4)
    }
    /// Takes one word of the eight states apart, state i's word at place i.
    #[inline(always)]
    fn split(w: Self::W) -> [u64; 8] {
        // SAFETY: both types are 64 bytes, and every value of one is a value of the other.
        unsafe { core::mem::transmute::<[__m256i; 2], [u64; 8]>(w.map(|x| x.0)) }
    }
    /// Transposes eight rows of eight words, so that word k of row i becomes word i of row k.
    #[inline(always)]
    fn transpose(rows: [Self::W; 8]) -> [Self::W; 8] {
        // The 4 by 4 block of rows 4 i to 4 i + 3 and half j, transposed.
        let block = |i: usize, j: usize| {
            let [r0, r1, r2, r3] = from_fn(|k| rows[4 * i + k][j].0);
            // SAFETY: the module is built only with AVX2, and the instructions touch registers alone.
            unsafe {
                let (a0, a1) = (_mm256_unpacklo_epi64(r0, r1), _mm256_unpackhi_epi64(r0, r1));
                let (a2, a3) = (_mm256_unpacklo_epi64(r2, r3), _mm256_unpackhi_epi64(r2, r3));
                [
                    _mm256_permute2x128_si256::<0x20>(a0, a2),
                    _mm256_permute2x128_si256::<0x20>(a1, a3),
                    _mm256_permute2x128_si256::<0x31>(a0, a2),
                    _mm256_permute2x128_si256::<0x31>(a1, a3),
                ]
            }
        };
        // Half j of the input becomes rows 4 j to 4 j + 3 of the output.
        let b = [[block(0, 0), block(1, 0)], [block(0, 1), block(1, 1)]];
        from_fn(|k| [X4(b[k / 4][0][k % 4]), X4(b[k / 4][1][k % 4])])
    }
}
