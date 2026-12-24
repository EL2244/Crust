//! Each intrinsic as the instruction, where the build has its target features, and else as its emulation.
pub use crate::emu::{__m128i, __m256i, __m512d, __m512i, __mmask8, __mmask16, __mmask32, __mmask64};
pub use crate::emu::{
    _MM_FROUND_CUR_DIRECTION, _MM_FROUND_NO_EXC, _MM_FROUND_TO_NEAREST_INT, _MM_FROUND_TO_NEG_INF,
    _MM_FROUND_TO_POS_INF, _MM_FROUND_TO_ZERO,
};
pub use crate::emu::{_MM_HINT_T0, _MM_HINT_T1, _MM_PERM_ENUM};
#[cfg(target_arch = "x86_64")]
use core::arch::x86_64 as arch;

macro_rules! on_values {
    ($([$($f:tt),+] $name:ident $(<$c:ident: $ct:ty>[$($v:tt)*])? ($($a:ident: $t:ty),*) -> $r:ty;)*) => {$(
        #[cfg(all(target_arch = "x86_64", $(target_feature = $f),+))]
        #[inline(always)]
        pub fn $name$(<const $c: $ct>)?($($a: $t),*) -> $r {
            // SAFETY: the build has these target features, so each processor on which it runs has the instruction.
            unsafe { arch::$name$(::<$c>)?($($a),*) }
        }
        #[cfg(not(all(target_arch = "x86_64", $(target_feature = $f),+)))]
        pub use crate::emu::$name;
    )*};
}
crate::for_each_intrinsic!(on_values);

macro_rules! on_memory {
    ($([$($f:tt),+] $name:ident;)*) => {$(
        #[cfg(all(target_arch = "x86_64", $(target_feature = $f),+))]
        pub use arch::$name;
        #[cfg(not(all(target_arch = "x86_64", $(target_feature = $f),+)))]
        pub use crate::emu::$name;
    )*};
}
on_memory! {
    ["avx2"] _mm256_i32gather_epi32;
    ["avx"] _mm256_load_si256;
    ["avx"] _mm256_loadu_si256;
    ["avx512bw", "avx512vl"] _mm256_maskz_loadu_epi8;
    ["avx512f", "avx512vl"] _mm256_mmask_i32gather_epi32;
    ["avx"] _mm256_store_si256;
    ["avx"] _mm256_storeu_si256;
    ["avx512f"] _mm512_i32gather_pd;
    ["avx512f"] _mm512_i64gather_epi64;
    ["avx512f"] _mm512_load_si512;
    ["avx512f"] _mm512_loadu_pd;
    ["avx512f"] _mm512_loadu_si512;
    ["avx512f"] _mm512_mask_storeu_epi64;
    ["avx512bw"] _mm512_mask_storeu_epi8;
    ["avx512f"] _mm512_maskz_loadu_epi64;
    ["avx512bw"] _mm512_maskz_loadu_epi8;
    ["avx512f"] _mm512_storeu_pd;
    ["avx512f"] _mm512_storeu_si512;
    ["avx512f"] _mm512_stream_si512;
    ["sse2"] _mm_loadl_epi64;
    ["sse2"] _mm_loadu_si128;
}
pub use crate::emu::{_mm_prefetch, _mm_sfence, _rdtsc};
