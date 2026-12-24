//! The kernels on SSE2 with PCLMULQDQ. A vector of eight words is four registers, and each operation bears
//! the name of the instruction that it stands for.
use super::*;
use core::ptr::read_unaligned as _mm256_loadu_si256;
use core::ptr::read_unaligned as _mm512_loadu_si512;
use core::ptr::write_unaligned as _mm256_storeu_si256;
use core::ptr::write_unaligned as _mm512_storeu_si512;

/// Marks functions that run this module's instructions.
macro_rules! enabled {
    ($i:item) => {
        #[target_feature(enable = "sse2,pclmulqdq")]
        $i
    };
}
/// The same for small functions, which only marked functions call.
macro_rules! enabled_inline {
    ($($i:item)*) => {$(
        #[target_feature(enable = "sse2,pclmulqdq")]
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
#[path = "messages_narrow.rs"]
pub(crate) mod messages;

pub(super) fn usable() -> bool {
    crate::clmul::hw()
}

/// Four words in the order of memory.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct __m256i([__m128i; 2]);
/// Eight words in the order of memory.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct __m512i([__m128i; 4]);

/// An operation that acts on each register alone.
macro_rules! each {
    ($f:expr, $($a:ident),*) => {
        __m512i([$f($($a.0[0]),*), $f($($a.0[1]),*), $f($($a.0[2]),*), $f($($a.0[3]),*)])
    };
}

enabled_inline! {
    fn _mm256_setzero_si256() -> __m256i {
        __m256i([_mm_setzero_si128(); 2])
    }
    fn _mm256_xor_si256(a: __m256i, b: __m256i) -> __m256i {
        __m256i([_mm_xor_si128(a.0[0], b.0[0]), _mm_xor_si128(a.0[1], b.0[1])])
    }
    fn _mm256_castsi128_si256(low: __m128i) -> __m256i {
        __m256i([low, _mm_setzero_si128()])
    }
    fn _mm256_inserti128_si256<const N: usize>(mut a: __m256i, half: __m128i) -> __m256i {
        a.0[N] = half;
        a
    }
    fn _mm512_xor_si512(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_xor_si128, a, b)
    }
    fn _mm512_or_si512(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_or_si128, a, b)
    }
    fn _mm512_add_epi64(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_add_epi64, a, b)
    }
    fn _mm512_unpacklo_epi64(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_unpacklo_epi64, a, b)
    }
    fn _mm512_unpackhi_epi64(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_unpackhi_epi64, a, b)
    }
    fn _mm512_clmulepi64_epi128<const N: i32>(a: __m512i, b: __m512i) -> __m512i {
        each!(_mm_clmulepi64_si128::<N>, a, b)
    }
    fn _mm512_slli_epi64<const N: i32>(a: __m512i) -> __m512i {
        each!(_mm_slli_epi64::<N>, a)
    }
    fn _mm512_srli_epi64<const N: i32>(a: __m512i) -> __m512i {
        each!(_mm_srli_epi64::<N>, a)
    }
    fn _mm512_bslli_epi128<const N: i32>(a: __m512i) -> __m512i {
        each!(_mm_bslli_si128::<N>, a)
    }
    fn _mm512_shuffle_epi32<const N: i32>(a: __m512i) -> __m512i {
        each!(_mm_shuffle_epi32::<N>, a)
    }
    fn _mm512_setzero_si512() -> __m512i {
        __m512i([_mm_setzero_si128(); 4])
    }
    fn _mm512_set1_epi64(x: i64) -> __m512i {
        __m512i([_mm_set1_epi64x(x); 4])
    }
    fn _mm512_broadcast_i32x4(x: __m128i) -> __m512i {
        __m512i([x; 4])
    }
    fn _mm512_castsi256_si512(low: __m256i) -> __m512i {
        __m512i([low.0[0], low.0[1], _mm_setzero_si128(), _mm_setzero_si128()])
    }
    fn _mm512_castsi512_si256(a: __m512i) -> __m256i {
        _mm512_extracti64x4_epi64::<0>(a)
    }
    fn _mm512_inserti64x4<const N: usize>(mut a: __m512i, half: __m256i) -> __m512i {
        [a.0[2 * N], a.0[2 * N + 1]] = half.0;
        a
    }
    fn _mm512_extracti64x4_epi64<const N: usize>(a: __m512i) -> __m256i {
        __m256i([a.0[2 * N], a.0[2 * N + 1]])
    }
    /// The kernels shift by 63 alone, which spreads the sign.
    fn _mm512_srai_epi64<const N: i32>(a: __m512i) -> __m512i {
        const { assert!(N == 63) }
        _mm512_shuffle_epi32::<0xf5>(each!(_mm_srai_epi32::<31>, a))
    }
    /// The kernels take a + b + c (0x96) and a + b c (0x78).
    fn _mm512_ternarylogic_epi64<const N: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        const { assert!(N == 0x96 || N == 0x78) }
        _mm512_xor_si512(a, if N == 0x96 { _mm512_xor_si512(b, c) } else { each!(_mm_and_si128, b, c) })
    }
    /// Two quarters of a, then two of b, each named by two bits of N.
    fn _mm512_shuffle_i64x2<const N: usize>(a: __m512i, b: __m512i) -> __m512i {
        __m512i([a.0[N & 3], a.0[N >> 2 & 3], b.0[N >> 4 & 3], b.0[N >> 6 & 3]])
    }
    /// # Safety
    /// Word i after p is readable for each bit i of the mask.
    unsafe fn _mm512_maskz_loadu_epi64(mask: u8, p: *const i64) -> __m512i {
        // SAFETY: a word is read only where its bit of the mask is set, and the read takes any alignment.
        let word = |i: usize| if mask >> i & 1 == 1 { unsafe { p.add(i).read_unaligned() } } else { 0 };
        let two = |i: usize| _mm_set_epi64x(word(i + 1), word(i));
        __m512i([two(0), two(2), two(4), two(6)])
    }
    fn overflow(hi: __m512i) -> __m512i {
        let over = _mm512_ternarylogic_epi64::<0x96>(_mm512_srli_epi64::<60>(hi), _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<63>(hi));
        let v = _mm512_xor_si512(over, _mm512_add_epi64(over, over));
        _mm512_xor_si512(v, _mm512_slli_epi64::<3>(v))
    }
    fn limbs_of(z: [__m512i; 4]) -> [__m512i; 4] {
        let part = |h: usize| __m512i([z[0].0[h], z[1].0[h], z[2].0[h], z[3].0[h]]);
        let (a, b, c, d) = (part(0), part(1), part(2), part(3));
        [_mm512_unpacklo_epi64(a, c), _mm512_unpackhi_epi64(a, c), _mm512_unpacklo_epi64(b, d), _mm512_unpackhi_epi64(b, d)]
    }
    fn slots_of(l: [__m512i; 4]) -> [__m512i; 4] {
        let (a, b) = (_mm512_unpacklo_epi64(l[0], l[1]), _mm512_unpacklo_epi64(l[2], l[3]));
        let (c, d) = (_mm512_unpackhi_epi64(l[0], l[1]), _mm512_unpackhi_epi64(l[2], l[3]));
        let two = |k: usize| __m512i([a.0[k], b.0[k], c.0[k], d.0[k]]);
        [two(0), two(1), two(2), two(3)]
    }
}
