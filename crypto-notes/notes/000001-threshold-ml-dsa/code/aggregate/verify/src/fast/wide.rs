//! The kernels on AVX-512, where one register holds eight words.
use super::*;

/// Marks functions that run this module's instructions.
macro_rules! enabled {
    ($i:item) => {
        #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,pclmulqdq,vpclmulqdq")]
        $i
    };
}
/// The same for small functions, which only marked functions call.
macro_rules! enabled_inline {
    ($($i:item)*) => {$(
        #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,pclmulqdq,vpclmulqdq")]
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
#[path = "messages.rs"]
pub(crate) mod messages;

fn usable() -> bool {
    available()
}

enabled_inline! {
    /// The reduction of the bits that overflow when the high words are multiplied by X^4 + X^3 + X + 1.
    fn overflow(hi: __m512i) -> __m512i {
        let tab = _mm512_set_epi64(0x6c, 0x77, 0x41, 0x5a, 0x36, 0x2d, 0x1b, 0x0);
        _mm512_permutex2var_epi64(tab, _mm512_srli_epi64::<60>(hi), _mm512_xor_si512(tab, _mm512_set1_epi64(0xaf)))
    }
    /// Eight slots of four words as four limbs of eight words.
    fn limbs_of(z: [__m512i; 4]) -> [__m512i; 4] {
        let (i0, i1) = (
            _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13),
            _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15),
        );
        let (t0, t1) = (
            _mm512_permutex2var_epi64(z[0], i0, z[1]),
            _mm512_permutex2var_epi64(z[2], i0, z[3]),
        );
        let (u0, u1) = (
            _mm512_permutex2var_epi64(z[0], i1, z[1]),
            _mm512_permutex2var_epi64(z[2], i1, z[3]),
        );
        [
            _mm512_shuffle_i64x2::<0x44>(t0, t1),
            _mm512_shuffle_i64x2::<0xee>(t0, t1),
            _mm512_shuffle_i64x2::<0x44>(u0, u1),
            _mm512_shuffle_i64x2::<0xee>(u0, u1),
        ]
    }
    /// The inverse of limbs_of.
    fn slots_of(l: [__m512i; 4]) -> [__m512i; 4] {
        let (i0, i1) = (
            _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13),
            _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15),
        );
        let (t0, t1) = (
            _mm512_shuffle_i64x2::<0x44>(l[0], l[1]),
            _mm512_shuffle_i64x2::<0xee>(l[0], l[1]),
        );
        let (u0, u1) = (
            _mm512_shuffle_i64x2::<0x44>(l[2], l[3]),
            _mm512_shuffle_i64x2::<0xee>(l[2], l[3]),
        );
        [
            _mm512_permutex2var_epi64(t0, i0, u0),
            _mm512_permutex2var_epi64(t0, i1, u0),
            _mm512_permutex2var_epi64(t1, i0, u1),
            _mm512_permutex2var_epi64(t1, i1, u1),
        ]
    }
}
