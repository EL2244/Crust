//! The kernels on AVX2 with VPCLMULQDQ. A vector of eight words is a pair of registers, and each operation
//! bears the name of the instruction that it stands for.
use super::*;

/// Marks functions that run this module's instructions.
macro_rules! enabled {
    ($i:item) => {
        #[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
        $i
    };
}
/// The same for small functions, which only marked functions call.
macro_rules! enabled_inline {
    ($($i:item)*) => {$(
        #[target_feature(enable = "avx2,pclmulqdq,vpclmulqdq")]
        #[inline]
        $i
    )*};
}

#[path = "eval.rs"]
mod eval;
#[path = "eval_sum.rs"]
mod eval_sum;
#[path = "two/lanes.rs"]
mod lanes;
#[path = "simd.rs"]
mod simd;
#[path = "simd_mem.rs"]
mod simd_mem;
#[path = "two/sums.rs"]
mod sums;
pub(super) use eval_sum::eval512;
pub(super) use sums::run;
#[path = "keys.rs"]
pub(crate) mod keys;
#[path = "messages_narrow.rs"]
pub(crate) mod messages;

fn usable() -> bool {
    crate::cpu::level() >= 2
}

/// Words 0 to 3 and words 4 to 7.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct __m512i([__m256i; 2]);

enabled_inline! {
    fn _mm512_xor_si512(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_xor_si256(a.0[0], b.0[0]), _mm256_xor_si256(a.0[1], b.0[1])])
    }
    fn _mm512_or_si512(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_or_si256(a.0[0], b.0[0]), _mm256_or_si256(a.0[1], b.0[1])])
    }
    fn _mm512_add_epi64(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_add_epi64(a.0[0], b.0[0]), _mm256_add_epi64(a.0[1], b.0[1])])
    }
    fn _mm512_unpacklo_epi64(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_unpacklo_epi64(a.0[0], b.0[0]), _mm256_unpacklo_epi64(a.0[1], b.0[1])])
    }
    fn _mm512_unpackhi_epi64(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_unpackhi_epi64(a.0[0], b.0[0]), _mm256_unpackhi_epi64(a.0[1], b.0[1])])
    }
    fn _mm512_clmulepi64_epi128<const N: i32>(a: __m512i, b: __m512i) -> __m512i {
        __m512i([_mm256_clmulepi64_epi128::<N>(a.0[0], b.0[0]), _mm256_clmulepi64_epi128::<N>(a.0[1], b.0[1])])
    }
    fn _mm512_slli_epi64<const N: i32>(a: __m512i) -> __m512i {
        __m512i([_mm256_slli_epi64::<N>(a.0[0]), _mm256_slli_epi64::<N>(a.0[1])])
    }
    fn _mm512_srli_epi64<const N: i32>(a: __m512i) -> __m512i {
        __m512i([_mm256_srli_epi64::<N>(a.0[0]), _mm256_srli_epi64::<N>(a.0[1])])
    }
    fn _mm512_bslli_epi128<const N: i32>(a: __m512i) -> __m512i {
        __m512i([_mm256_bslli_epi128::<N>(a.0[0]), _mm256_bslli_epi128::<N>(a.0[1])])
    }
    fn _mm512_shuffle_epi32<const N: i32>(a: __m512i) -> __m512i {
        __m512i([_mm256_shuffle_epi32::<N>(a.0[0]), _mm256_shuffle_epi32::<N>(a.0[1])])
    }
    fn _mm512_setzero_si512() -> __m512i {
        __m512i([_mm256_setzero_si256(); 2])
    }
    fn _mm512_set1_epi64(x: i64) -> __m512i {
        __m512i([_mm256_set1_epi64x(x); 2])
    }
    fn _mm512_broadcast_i32x4(x: __m128i) -> __m512i {
        __m512i([_mm256_broadcastsi128_si256(x); 2])
    }
    fn _mm512_castsi256_si512(low: __m256i) -> __m512i {
        __m512i([low, _mm256_setzero_si256()])
    }
    fn _mm512_castsi512_si256(a: __m512i) -> __m256i {
        a.0[0]
    }
    fn _mm512_inserti64x4<const N: usize>(mut a: __m512i, half: __m256i) -> __m512i {
        a.0[N] = half;
        a
    }
    fn _mm512_extracti64x4_epi64<const N: usize>(a: __m512i) -> __m256i {
        a.0[N]
    }
    /// The kernels shift by 63 alone, which spreads the sign.
    fn _mm512_srai_epi64<const N: i32>(a: __m512i) -> __m512i {
        const { assert!(N == 63) }
        let zero = _mm256_setzero_si256();
        __m512i([_mm256_cmpgt_epi64(zero, a.0[0]), _mm256_cmpgt_epi64(zero, a.0[1])])
    }
    /// The kernels take a + b + c (0x96) and a + b c (0x78).
    fn _mm512_ternarylogic_epi64<const N: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        const { assert!(N == 0x96 || N == 0x78) }
        if N == 0x96 {
            _mm512_xor_si512(a, _mm512_xor_si512(b, c))
        } else {
            _mm512_xor_si512(a, __m512i([_mm256_and_si256(b.0[0], c.0[0]), _mm256_and_si256(b.0[1], c.0[1])]))
        }
    }
    /// Two quarters of a, then the same two of b.
    fn _mm512_shuffle_i64x2<const N: i32>(a: __m512i, b: __m512i) -> __m512i {
        const { assert!(N == 0x44 || N == 0xee || N == 0x88 || N == 0xdd) }
        __m512i(match N {
            0x44 => [a.0[0], b.0[0]],
            0xee => [a.0[1], b.0[1]],
            0x88 => [_mm256_permute2x128_si256::<0x20>(a.0[0], a.0[1]), _mm256_permute2x128_si256::<0x20>(b.0[0], b.0[1])],
            _ => [_mm256_permute2x128_si256::<0x31>(a.0[0], a.0[1]), _mm256_permute2x128_si256::<0x31>(b.0[0], b.0[1])],
        })
    }
    /// # Safety
    /// p points to eight readable words.
    unsafe fn _mm512_loadu_si512(p: *const __m512i) -> __m512i {
        // SAFETY: the caller's contract, and the read takes any alignment.
        unsafe { p.read_unaligned() }
    }
    /// # Safety
    /// p points to eight writable words.
    unsafe fn _mm512_storeu_si512(p: *mut __m512i, a: __m512i) {
        // SAFETY: the caller's contract, and the write takes any alignment.
        unsafe { p.write_unaligned(a) }
    }
    /// # Safety
    /// Word i after p is readable for each bit i of the mask.
    unsafe fn _mm512_maskz_loadu_epi64(mask: u8, p: *const i64) -> __m512i {
        // The load reads the words whose top bit is set, so bit i moves to the top of word i.
        let all = _mm256_set1_epi64x(mask.into());
        let low = _mm256_sllv_epi64(all, _mm256_setr_epi64x(63, 62, 61, 60));
        let high = _mm256_sllv_epi64(all, _mm256_setr_epi64x(59, 58, 57, 56));
        // SAFETY: a masked load touches no word outside its mask, and the caller's contract covers the
        // others.
        unsafe { __m512i([_mm256_maskload_epi64(p, low), _mm256_maskload_epi64(p.wrapping_add(4), high)]) }
    }
    fn overflow(hi: __m512i) -> __m512i {
        let tab = _mm256_broadcastsi128_si256(_mm_set_epi64x(0xc3d8_eef5_9982_b4af_u64 as i64, 0x6c77_415a_362d_1b00));
        let top = _mm512_srli_epi64::<60>(hi);
        __m512i([_mm256_shuffle_epi8(tab, top.0[0]), _mm256_shuffle_epi8(tab, top.0[1])])
    }
    /// Word l of output i is word i of input l.
    fn turned(r: [__m256i; 4]) -> [__m256i; 4] {
        let (a, b) = (_mm256_unpacklo_epi64(r[0], r[1]), _mm256_unpackhi_epi64(r[0], r[1]));
        let (c, d) = (_mm256_unpacklo_epi64(r[2], r[3]), _mm256_unpackhi_epi64(r[2], r[3]));
        [
            _mm256_permute2x128_si256::<0x20>(a, c),
            _mm256_permute2x128_si256::<0x20>(b, d),
            _mm256_permute2x128_si256::<0x31>(a, c),
            _mm256_permute2x128_si256::<0x31>(b, d),
        ]
    }
    fn limbs_of(z: [__m512i; 4]) -> [__m512i; 4] {
        let (low, high) = (turned([z[0].0[0], z[0].0[1], z[1].0[0], z[1].0[1]]), turned([z[2].0[0], z[2].0[1], z[3].0[0], z[3].0[1]]));
        [__m512i([low[0], high[0]]), __m512i([low[1], high[1]]), __m512i([low[2], high[2]]), __m512i([low[3], high[3]])]
    }
    fn slots_of(l: [__m512i; 4]) -> [__m512i; 4] {
        let (low, high) = (turned([l[0].0[0], l[1].0[0], l[2].0[0], l[3].0[0]]), turned([l[0].0[1], l[1].0[1], l[2].0[1], l[3].0[1]]));
        [__m512i([low[0], low[1]]), __m512i([low[2], low[3]]), __m512i([high[0], high[1]]), __m512i([high[2], high[3]])]
    }
}
