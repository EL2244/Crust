//! Integer arithmetic, multiply-adds, reductions and the compares to masks.
//!
//! Each emulation has a plain form written as while loops over lane arrays (the lanes! macro, or explicit
//! loops). The most used operations have an AVX2 form (on two 256-bit halves) and a NEON form (on four
//! 128-bit quarters), which replace the plain form in those builds. Nothing here relies on the inliner beyond
//! #[inline(always)]: no closures, iterators or helper functions without that attribute.
use super::*;
/// core::arch::aarch64 plus the NEON forms below that take more than one instruction, under one path.
#[cfg(target_arch = "aarch64")]
mod neon {
    pub use super::neon_ops::*;
    pub use core::arch::aarch64::*;
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
use core::arch::x86_64 as avx;

/// AVX2 helpers: sign bits of lanes as mask bits, mask bits as lanes of all ones, and the sign flip that lets signed
/// compares order unsigned values.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[allow(dead_code)]
mod avx2m {
    use core::arch::x86_64::*;
    #[inline(always)]
    pub fn bits8(v: __m256i) -> u64 {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_movemask_epi8(v) as u32 as u64 }
    }
    #[inline(always)]
    pub fn bits32(v: __m256i) -> u64 {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_movemask_ps(_mm256_castsi256_ps(v)) as u32 as u64 }
    }
    #[inline(always)]
    pub fn bits64(v: __m256i) -> u64 {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_movemask_pd(_mm256_castsi256_pd(v)) as u32 as u64 }
    }
    /// Lane i (of eight 32-bit lanes) is all ones when bit i of k is set.
    #[inline(always)]
    pub fn expand32(k: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let w = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
            _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32(k as i32), w), w)
        }
    }
    /// Lane i (of four 64-bit lanes) is all ones when bit i of k is set.
    #[inline(always)]
    pub fn expand64(k: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let w = _mm256_setr_epi64x(1, 2, 4, 8);
            _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x(k as i64), w), w)
        }
    }
    #[inline(always)]
    pub fn flip32(v: __m256i) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_xor_si256(v, _mm256_set1_epi32(i32::MIN)) }
    }
    #[inline(always)]
    pub fn flip64(v: __m256i) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_xor_si256(v, _mm256_set1_epi64x(i64::MIN)) }
    }
    #[inline(always)]
    pub fn not(v: __m256i) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_xor_si256(v, _mm256_set1_epi32(-1)) }
    }
}

/// NEON helpers: lane masks (all ones or zeros) of a quarter as mask bits, and mask bits as lane masks.
#[cfg(target_arch = "aarch64")]
#[allow(dead_code)]
mod neonm {
    use super::cast;
    use core::arch::aarch64::*;
    #[inline(always)]
    pub fn bits8(m: uint8x16_t) -> u64 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let t = vandq_u8(m, cast([1u8, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
            vaddv_u8(vget_low_u8(t)) as u64 | (vaddv_u8(vget_high_u8(t)) as u64) << 8
        }
    }
    #[inline(always)]
    pub fn bits32(m: uint32x4_t) -> u64 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vaddvq_u32(vandq_u32(m, cast([1u32, 2, 4, 8]))) as u64 }
    }
    #[inline(always)]
    pub fn bits64(m: uint64x2_t) -> u64 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vaddvq_u64(vandq_u64(m, cast([1u64, 2]))) }
    }
    /// Lane i (of four 32-bit lanes) is all ones when bit i of k is set.
    #[inline(always)]
    pub fn expand32(k: u64) -> uint32x4_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vtstq_u32(vdupq_n_u32(k as u32), cast([1u32, 2, 4, 8])) }
    }
    /// Lane i (of two 64-bit lanes) is all ones when bit i of k is set.
    #[inline(always)]
    pub fn expand64(k: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vtstq_u64(vdupq_n_u64(k), cast([1u64, 2])) }
    }
}

/// A lane-wise binary operation on 512-bit vectors: the plain lanes, one AVX2 instruction per half, or one
/// NEON instruction or helper of neon_ops per quarter (on the NEON type named).
macro_rules! bin512 {
    ($(#[$m:meta])* $name:ident, $lt:ty, $n:expr, |$x:ident, $y:ident| $e:expr, $avx:ident, $nt:ident, $neon:ident) => {
        $(#[$m])*
        #[inline(always)]
        pub fn $name(a: __m512i, b: __m512i) -> __m512i {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
                unsafe { h2!(avx::$avx, a, b) }
            }
            #[cfg(target_arch = "aarch64")]
            // Some of the NEON operations named here are this crate's safe helpers, so the unsafe block is unneeded
            // for them.
            #[allow(unused_unsafe)]
            {
                // SAFETY: this path is compiled only for aarch64, where NEON is available (see the crate root), and
                // the operation named is a NEON intrinsic that takes no pointers, or a safe helper.
                unsafe { q2!(neon::$nt, neon::$neon, a, b) }
            }
            #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
            {
                lanes!($lt; $n; a, b => |$x, $y| $e)
            }
        }
    };
}
/// A lane-wise binary operation on 256-bit vectors (native on AVX2 builds, so only the plain form is written).
macro_rules! bin256 {
    ($name:ident, $lt:ty, $n:expr, |$x:ident, $y:ident| $e:expr) => {
        #[inline(always)]
        pub fn $name(a: __m256i, b: __m256i) -> __m256i {
            lanes!($lt; $n; a, b => |$x, $y| $e)
        }
    };
}

bin256!(_mm256_add_epi32, u32, 8, |x, y| x.wrapping_add(y));
bin256!(_mm256_add_epi64, u64, 4, |x, y| x.wrapping_add(y));
bin256!(_mm256_add_epi8, u8, 32, |x, y| x.wrapping_add(y));
bin256!(_mm256_min_epi32, i32, 8, |x, y| if x < y { x } else { y });
bin256!(_mm256_mullo_epi32, u32, 8, |x, y| x.wrapping_mul(y));

bin512!(_mm512_add_epi8, u8, 64, |x, y| x.wrapping_add(y), _mm256_add_epi8, uint8x16_t, vaddq_u8);
bin512!(_mm512_add_epi16, u16, 32, |x, y| x.wrapping_add(y), _mm256_add_epi16, uint16x8_t, vaddq_u16);
bin512!(_mm512_add_epi32, u32, 16, |x, y| x.wrapping_add(y), _mm256_add_epi32, uint32x4_t, vaddq_u32);
bin512!(_mm512_add_epi64, u64, 8, |x, y| x.wrapping_add(y), _mm256_add_epi64, uint64x2_t, vaddq_u64);
bin512!(_mm512_sub_epi8, u8, 64, |x, y| x.wrapping_sub(y), _mm256_sub_epi8, uint8x16_t, vsubq_u8);
bin512!(_mm512_sub_epi16, u16, 32, |x, y| x.wrapping_sub(y), _mm256_sub_epi16, uint16x8_t, vsubq_u16);
bin512!(_mm512_sub_epi32, u32, 16, |x, y| x.wrapping_sub(y), _mm256_sub_epi32, uint32x4_t, vsubq_u32);
bin512!(_mm512_sub_epi64, u64, 8, |x, y| x.wrapping_sub(y), _mm256_sub_epi64, uint64x2_t, vsubq_u64);
bin512!(_mm512_subs_epu8, u8, 64, |x, y| x.saturating_sub(y), _mm256_subs_epu8, uint8x16_t, vqsubq_u8);
bin512!(_mm512_min_epu32, u32, 16, |x, y| if x < y { x } else { y }, _mm256_min_epu32, uint32x4_t, vminq_u32);
bin512!(_mm512_mullo_epi32, u32, 16, |x, y| x.wrapping_mul(y), _mm256_mullo_epi32, uint32x4_t, vmulq_u32);
bin512!(
    /// Unsigned product of the low 32 bits of each 64-bit lane.
    _mm512_mul_epu32, u64, 8, |x, y| (x & 0xffff_ffff).wrapping_mul(y & 0xffff_ffff), _mm256_mul_epu32, uint64x2_t, mul_epu32_q);
bin512!(
    /// Signed product of the low 32 bits of each 64-bit lane.
    _mm512_mul_epi32, u64, 8, |x, y| ((x as u32 as i32 as i64).wrapping_mul(y as u32 as i32 as i64)) as u64, _mm256_mul_epi32, uint64x2_t, mul_epi32_q);
bin512!(
    /// Pairs of signed 16-bit products summed into each 32-bit lane, wrapping (only -32768 * -32768 twice overflows).
    _mm512_madd_epi16, u32, 16, |x, y| madd16(x, y), _mm256_madd_epi16, uint32x4_t, madd_epi16_q);

/// NEON forms that take more than one instruction per quarter.
#[cfg(target_arch = "aarch64")]
mod neon_ops {
    use core::arch::aarch64::*;
    #[inline(always)]
    pub fn mul_epu32_q(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vmull_u32(vmovn_u64(a), vmovn_u64(b)) }
    }
    #[inline(always)]
    pub fn mul_epi32_q(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            vreinterpretq_u64_s64(vmull_s32(
                vmovn_s64(vreinterpretq_s64_u64(a)),
                vmovn_s64(vreinterpretq_s64_u64(b)),
            ))
        }
    }
    #[inline(always)]
    pub fn madd_epi16_q(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let (a, b) = (vreinterpretq_s16_u32(a), vreinterpretq_s16_u32(b));
            let lo = vmull_s16(vget_low_s16(a), vget_low_s16(b));
            let hi = vmull_high_s16(a, b);
            vreinterpretq_u32_s32(vpaddq_s32(lo, hi))
        }
    }
}

#[allow(dead_code)]
/// The plain form of one 32-bit lane of madd_epi16: the two signed 16-bit halves of x times those of y, summed, wrapping.
#[inline(always)]
fn madd16(x: u32, y: u32) -> u32 {
    let (x0, x1, y0, y1) = (
        x as u16 as i16 as i32,
        (x >> 16) as u16 as i16 as i32,
        y as u16 as i16 as i32,
        (y >> 16) as u16 as i16 as i32,
    );
    (x0 * y0).wrapping_add(x1 * y1) as u32
}

/// mullo_epi64: AVX2 and NEON have no 64-bit lane multiply; the plain loop compiles to LLVM's VPMULUDQ sequence on
/// AVX2 and to scalar multiplies on NEON.
#[inline(always)]
pub fn _mm512_mullo_epi64(a: __m512i, b: __m512i) -> __m512i {
    lanes!(u64; 8; a, b => |x, y| x.wrapping_mul(y))
}
/// Unsigned minimum of 64-bit lanes: AVX2 compares with the sign bits flipped and blends.
#[inline(always)]
pub fn _mm512_min_epu64(a: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        let (a, b): ([avx::__m256i; 2], [avx::__m256i; 2]) = (cast(a), cast(b));
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        let lo = unsafe {
            avx::_mm256_blendv_epi8(
                a[0],
                b[0],
                avx::_mm256_cmpgt_epi64(avx2m::flip64(a[0]), avx2m::flip64(b[0])),
            )
        };
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        let hi = unsafe {
            avx::_mm256_blendv_epi8(
                a[1],
                b[1],
                avx::_mm256_cmpgt_epi64(avx2m::flip64(a[1]), avx2m::flip64(b[1])),
            )
        };
        cast([lo, hi])
    }
    #[cfg(target_arch = "aarch64")]
    {
        let (a, b): ([neon::uint64x2_t; 4], [neon::uint64x2_t; 4]) = (cast(a), cast(b));
        let mut r = a;
        let mut i = 0;
        while i < 4 {
            // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
            r[i] = unsafe { neon::vbslq_u64(neon::vcgtq_u64(a[i], b[i]), b[i], a[i]) };
            i += 1;
        }
        cast(r)
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
    {
        lanes!(u64; 8; a, b => |x, y| if x < y { x } else { y })
    }
}

/// A compare to a mask: bit i is p(a[i], b[i]). The AVX2 form computes lanes of all ones per half and takes their sign
/// bits ($bits, $per lanes a half); the NEON form does the same per quarter ($nt lanes, $n / 4 a quarter).
macro_rules! cmp512 {
    ($name:ident, $mt:ty, $lt:ty, $n:expr, |$x:ident, $y:ident| $e:expr,
     avx2 $bits:ident $per:expr, |$p:ident, $q:ident| $ae:expr,
     neon $nt:ident $nbits:ident, |$r:ident, $s:ident| $ne:expr) => {
        #[inline(always)]
        pub fn $name(a: __m512i, b: __m512i) -> $mt {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                let (ha, hb): ([avx::__m256i; 2], [avx::__m256i; 2]) = (cast(a), cast(b));
                let lo = {
                    let ($p, $q) = (ha[0], hb[0]);
                    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these
                    // instructions; the caller's expression calls only intrinsics that take no pointers.
                    unsafe { $ae }
                };
                let hi = {
                    let ($p, $q) = (ha[1], hb[1]);
                    // SAFETY: as for lo.
                    unsafe { $ae }
                };
                (avx2m::$bits(lo) | avx2m::$bits(hi) << $per) as $mt
            }
            #[cfg(target_arch = "aarch64")]
            {
                let (qa, qb): ([neon::$nt; 4], [neon::$nt; 4]) = (cast(a), cast(b));
                let mut m = 0u64;
                let mut i = 0;
                while i < 4 {
                    let ($r, $s) = (qa[i], qb[i]);
                    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
                    m |= neonm::$nbits(unsafe { $ne }) << (i * ($n / 4));
                    i += 1;
                }
                m as $mt
            }
            #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
            {
                let (a, b): ([$lt; $n], [$lt; $n]) = (cast(a), cast(b));
                let mut m = 0u64;
                let mut i = 0;
                while i < $n {
                    let ($x, $y) = (a[i], b[i]);
                    m |= ($e as u64) << i;
                    i += 1;
                }
                m as $mt
            }
        }
    };
}

cmp512!(_mm512_cmpeq_epi8_mask, __mmask64, u8, 64, |x, y| x == y,
    avx2 bits8 32, |p, q| avx::_mm256_cmpeq_epi8(p, q), neon uint8x16_t bits8, |r, s| neon::vceqq_u8(r, s));
cmp512!(_mm512_cmpeq_epi32_mask, __mmask16, u32, 16, |x, y| x == y,
    avx2 bits32 8, |p, q| avx::_mm256_cmpeq_epi32(p, q), neon uint32x4_t bits32, |r, s| neon::vceqq_u32(r, s));
cmp512!(_mm512_cmpge_epi32_mask, __mmask16, i32, 16, |x, y| x >= y,
    avx2 bits32 8, |p, q| avx2m::not(avx::_mm256_cmpgt_epi32(q, p)), neon int32x4_t bits32, |r, s| neon::vcgeq_s32(r, s));
cmp512!(_mm512_cmpgt_epi32_mask, __mmask16, i32, 16, |x, y| x > y,
    avx2 bits32 8, |p, q| avx::_mm256_cmpgt_epi32(p, q), neon int32x4_t bits32, |r, s| neon::vcgtq_s32(r, s));
cmp512!(_mm512_cmplt_epi32_mask, __mmask16, i32, 16, |x, y| x < y,
    avx2 bits32 8, |p, q| avx::_mm256_cmpgt_epi32(q, p), neon int32x4_t bits32, |r, s| neon::vcltq_s32(r, s));
cmp512!(_mm512_cmpgt_epu32_mask, __mmask16, u32, 16, |x, y| x > y,
    avx2 bits32 8, |p, q| avx::_mm256_cmpgt_epi32(avx2m::flip32(p), avx2m::flip32(q)), neon uint32x4_t bits32, |r, s| neon::vcgtq_u32(r, s));
cmp512!(_mm512_cmpge_epi64_mask, __mmask8, i64, 8, |x, y| x >= y,
    avx2 bits64 4, |p, q| avx2m::not(avx::_mm256_cmpgt_epi64(q, p)), neon int64x2_t bits64, |r, s| neon::vcgeq_s64(r, s));
cmp512!(_mm512_cmpge_epu64_mask, __mmask8, u64, 8, |x, y| x >= y,
    avx2 bits64 4, |p, q| avx2m::not(avx::_mm256_cmpgt_epi64(avx2m::flip64(q), avx2m::flip64(p))), neon uint64x2_t bits64, |r, s| neon::vcgeq_u64(r, s));
cmp512!(_mm512_cmpgt_epu64_mask, __mmask8, u64, 8, |x, y| x > y,
    avx2 bits64 4, |p, q| avx::_mm256_cmpgt_epi64(avx2m::flip64(p), avx2m::flip64(q)), neon uint64x2_t bits64, |r, s| neon::vcgtq_u64(r, s));
cmp512!(_mm512_cmplt_epu64_mask, __mmask8, u64, 8, |x, y| x < y,
    avx2 bits64 4, |p, q| avx::_mm256_cmpgt_epi64(avx2m::flip64(q), avx2m::flip64(p)), neon uint64x2_t bits64, |r, s| neon::vcltq_u64(r, s));
cmp512!(_mm512_cmpneq_epi64_mask, __mmask8, u64, 8, |x, y| x != y,
    avx2 bits64 4, |p, q| avx2m::not(avx::_mm256_cmpeq_epi64(p, q)), neon uint64x2_t bits64, |r, s| neon::veorq_u64(neon::vceqq_u64(r, s), neon::vdupq_n_u64(!0)));

#[inline(always)]
pub fn _mm512_mask_cmplt_epi32_mask(k1: __mmask16, a: __m512i, b: __m512i) -> __mmask16 {
    k1 & _mm512_cmplt_epi32_mask(a, b)
}
#[inline(always)]
pub fn _mm512_mask_cmplt_epu64_mask(k1: __mmask8, a: __m512i, b: __m512i) -> __mmask8 {
    k1 & _mm512_cmplt_epu64_mask(a, b)
}
/// Signed less-than of eight 32-bit lanes (an AVX-512VL instruction, so emulated on AVX2 builds too).
#[inline(always)]
pub fn _mm256_cmplt_epi32_mask(a: __m256i, b: __m256i) -> __mmask8 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        avx2m::bits32(unsafe { avx::_mm256_cmpgt_epi32(b, a) }) as __mmask8
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        let (a, b): ([i32; 8], [i32; 8]) = (cast(a), cast(b));
        let mut m = 0u8;
        let mut i = 0;
        while i < 8 {
            m |= ((a[i] < b[i]) as u8) << i;
            i += 1;
        }
        m
    }
}

/// A masked binary operation: lanes whose mask bit is clear keep src. $op is the unmasked 512-bit emulation.
macro_rules! masked512 {
    ($name:ident, $mt:ty, $lt:ty, $n:expr, $op:ident, $expand:ident, $per:expr, $nt:ident, $nsel:ident) => {
        #[inline(always)]
        pub fn $name(src: __m512i, k: $mt, a: __m512i, b: __m512i) -> __m512i {
            let e = $op(a, b);
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                let (s, e): ([avx::__m256i; 2], [avx::__m256i; 2]) = (cast(src), cast(e));
                // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
                let lo = unsafe { avx::_mm256_blendv_epi8(s[0], e[0], avx2m::$expand(k as u64)) };
                // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
                let hi = unsafe { avx::_mm256_blendv_epi8(s[1], e[1], avx2m::$expand((k as u64) >> $per)) };
                cast([lo, hi])
            }
            #[cfg(target_arch = "aarch64")]
            {
                let (s, e): ([neon::$nt; 4], [neon::$nt; 4]) = (cast(src), cast(e));
                let mut r = s;
                let mut i = 0;
                while i < 4 {
                    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
                    r[i] = unsafe { neon::$nsel(neonm::$expand((k as u64) >> (i * ($n / 4))), e[i], s[i]) };
                    i += 1;
                }
                cast(r)
            }
            #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
            {
                let (s, e): ([$lt; $n], [$lt; $n]) = (cast(src), cast(e));
                let mut r = s;
                let mut i = 0;
                while i < $n {
                    if (k >> i) & 1 == 1 {
                        r[i] = e[i];
                    }
                    i += 1;
                }
                cast(r)
            }
        }
    };
}
masked512!(_mm512_mask_add_epi32, __mmask16, u32, 16, _mm512_add_epi32, expand32, 8, uint32x4_t, vbslq_u32);
masked512!(_mm512_mask_add_epi64, __mmask8, u64, 8, _mm512_add_epi64, expand64, 4, uint64x2_t, vbslq_u64);
masked512!(_mm512_mask_sub_epi32, __mmask16, u32, 16, _mm512_sub_epi32, expand32, 8, uint32x4_t, vbslq_u32);
masked512!(_mm512_mask_sub_epi64, __mmask8, u64, 8, _mm512_sub_epi64, expand64, 4, uint64x2_t, vbslq_u64);

/// src plus, in each 32-bit lane, the four products of an unsigned byte of a with the signed byte of b, wrapping.
/// AVX2: the even and the odd bytes widened to 16 bits (a by zeros, b by its sign), then two VPMADDWD; each 16-bit
/// product fits, and VPMADDWD sums pairs into 32 bits exactly, so the result is the same. NEON: widening multiplies
/// and pairwise adds.
#[inline(always)]
pub fn _mm512_dpbusd_epi32(src: __m512i, a: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        let (s, a, b): ([avx::__m256i; 2], [avx::__m256i; 2], [avx::__m256i; 2]) =
            (cast(src), cast(a), cast(b));
        let mut r = s;
        let mut i = 0;
        while i < 2 {
            // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
            r[i] = unsafe {
                use avx::*;
                let lo8 = _mm256_set1_epi16(0xff);
                let (ae, ao) = (_mm256_and_si256(a[i], lo8), _mm256_srli_epi16::<8>(a[i]));
                let (be, bo) =
                    (_mm256_srai_epi16::<8>(_mm256_slli_epi16::<8>(b[i])), _mm256_srai_epi16::<8>(b[i]));
                _mm256_add_epi32(s[i], _mm256_add_epi32(_mm256_madd_epi16(ae, be), _mm256_madd_epi16(ao, bo)))
            };
            i += 1;
        }
        cast(r)
    }
    #[cfg(target_arch = "aarch64")]
    {
        // Per quarter: the bytes widened to 16 bits (a by zeros, b by its sign), four widening multiplies give the
        // sixteen products as 32-bit lanes, and two rounds of pairwise adds sum each group of four.
        let (s, a, b): ([neon::int32x4_t; 4], [neon::uint8x16_t; 4], [neon::int8x16_t; 4]) =
            (cast(src), cast(a), cast(b));
        let mut r = s;
        let mut i = 0;
        while i < 4 {
            // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
            r[i] = unsafe {
                use neon::*;
                let (al, ah) = (
                    vreinterpretq_s16_u16(vmovl_u8(vget_low_u8(a[i]))),
                    vreinterpretq_s16_u16(vmovl_high_u8(a[i])),
                );
                let (bl, bh) = (vmovl_s8(vget_low_s8(b[i])), vmovl_high_s8(b[i]));
                let (p0, p1) = (vmull_s16(vget_low_s16(al), vget_low_s16(bl)), vmull_high_s16(al, bl));
                let (p2, p3) = (vmull_s16(vget_low_s16(ah), vget_low_s16(bh)), vmull_high_s16(ah, bh));
                vaddq_s32(s[i], vpaddq_s32(vpaddq_s32(p0, p1), vpaddq_s32(p2, p3)))
            };
            i += 1;
        }
        cast(r)
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
    {
        let s: [i32; 16] = cast(src);
        let a: [u8; 64] = cast(a);
        let b: [i8; 64] = cast(b);
        let mut r = s;
        let mut i = 0;
        while i < 64 {
            r[i / 4] = r[i / 4].wrapping_add(a[i] as i32 * b[i] as i32);
            i += 1;
        }
        cast(r)
    }
}

const M52: u64 = (1 << 52) - 1;
const M26: u64 = (1 << 26) - 1;
/// The low and high 52 bits of the 104-bit product of the low 52 bits of x and y, from four products of 26-bit
/// halves. Every partial product is below 2^52, so each is a 32 by 32 bit multiply (VPMULUDQ on AVX2, UMULL on NEON).
/// With x = xh 2^26 + xl and y = yh 2^26 + yl: P = xh yh 2^52 + mid 2^26 + lo, where mid = xh yl + xl yh < 2^53 and
/// lo = xl yl < 2^52. So P mod 2^52 = (mid 2^26 + lo) mod 2^52, and floor(P / 2^52) = xh yh + floor((mid + floor(lo / 2^26)) / 2^26).
#[inline(always)]
#[allow(dead_code)]
fn mul52(x: u64, y: u64) -> (u64, u64) {
    let (xl, xh, yl, yh) = (x & M26, (x >> 26) & M26, y & M26, (y >> 26) & M26);
    let (lo, mid, hi) = (xl * yl, xh * yl + xl * yh, xh * yh);
    ((mid << 26).wrapping_add(lo) & M52, hi + ((mid + (lo >> 26)) >> 26))
}
/// mul52 on four 64-bit lanes.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn mul52_avx2(x: avx::__m256i, y: avx::__m256i) -> (avx::__m256i, avx::__m256i) {
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        use avx::*;
        let m26 = _mm256_set1_epi64x(M26 as i64);
        let (xl, xh) = (_mm256_and_si256(x, m26), _mm256_and_si256(_mm256_srli_epi64::<26>(x), m26));
        let (yl, yh) = (_mm256_and_si256(y, m26), _mm256_and_si256(_mm256_srli_epi64::<26>(y), m26));
        let lo = _mm256_mul_epu32(xl, yl);
        let mid = _mm256_add_epi64(_mm256_mul_epu32(xh, yl), _mm256_mul_epu32(xl, yh));
        let hi = _mm256_mul_epu32(xh, yh);
        let low = _mm256_and_si256(
            _mm256_add_epi64(_mm256_slli_epi64::<26>(mid), lo),
            _mm256_set1_epi64x(M52 as i64),
        );
        let high =
            _mm256_add_epi64(hi, _mm256_srli_epi64::<26>(_mm256_add_epi64(mid, _mm256_srli_epi64::<26>(lo))));
        (low, high)
    }
}
/// mul52 on two 64-bit lanes.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn mul52_neon(x: neon::uint64x2_t, y: neon::uint64x2_t) -> (neon::uint64x2_t, neon::uint64x2_t) {
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        use neon::*;
        let m26 = vdupq_n_u64(M26);
        let (xl, xh) = (vmovn_u64(vandq_u64(x, m26)), vmovn_u64(vandq_u64(vshrq_n_u64::<26>(x), m26)));
        let (yl, yh) = (vmovn_u64(vandq_u64(y, m26)), vmovn_u64(vandq_u64(vshrq_n_u64::<26>(y), m26)));
        let lo = vmull_u32(xl, yl);
        let mid = vaddq_u64(vmull_u32(xh, yl), vmull_u32(xl, yh));
        let hi = vmull_u32(xh, yh);
        // The low half needs mid only modulo 2^26, so it takes it from 32-bit multiplies: written from mid itself, LLVM
        // narrowed the widening multiplies into 64-bit ones, which NEON lacks, and made them scalar.
        let mid26 = vand_u32(vmla_u32(vmul_u32(xh, yl), xl, yh), vdup_n_u32(M26 as u32));
        let low = vandq_u64(vaddq_u64(vshll_n_u32::<26>(mid26), lo), vdupq_n_u64(M52));
        let high = vaddq_u64(hi, vshrq_n_u64::<26>(vaddq_u64(mid, vshrq_n_u64::<26>(lo))));
        (low, high)
    }
}
/// a plus the low ($hi = false) or high ($hi = true) 52 bits of the products of the low 52 bits of b and c, per 64-bit lane.
macro_rules! madd52 {
    ($name:ident, $hi:expr) => {
        #[inline(always)]
        pub fn $name(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                let (a, b, c): ([avx::__m256i; 2], [avx::__m256i; 2], [avx::__m256i; 2]) = (cast(a), cast(b), cast(c));
                let (l0, h0) = mul52_avx2(b[0], c[0]);
                let (l1, h1) = mul52_avx2(b[1], c[1]);
                let (p0, p1) = if $hi { (h0, h1) } else { (l0, l1) };
                // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
                cast(unsafe { [avx::_mm256_add_epi64(a[0], p0), avx::_mm256_add_epi64(a[1], p1)] })
            }
            #[cfg(target_arch = "aarch64")]
            {
                let (a, b, c): ([neon::uint64x2_t; 4], [neon::uint64x2_t; 4], [neon::uint64x2_t; 4]) = (cast(a), cast(b), cast(c));
                let mut r = a;
                let mut i = 0;
                while i < 4 {
                    let (l, h) = mul52_neon(b[i], c[i]);
                    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
                    r[i] = unsafe { neon::vaddq_u64(a[i], if $hi { h } else { l }) };
                    i += 1;
                }
                cast(r)
            }
            #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
            {
                lanes!(u64; 8; a, b, c => |x, y, z| { let (l, h) = mul52(y, z); x.wrapping_add(if $hi { h } else { l }) })
            }
        }
    };
}
madd52!(_mm512_madd52lo_epu64, false);
madd52!(_mm512_madd52hi_epu64, true);
/// The 256-bit low form (an AVX-512 IFMA and VL instruction, so emulated on AVX2 builds too).
#[inline(always)]
pub fn _mm256_madd52lo_epu64(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { avx::_mm256_add_epi64(a, mul52_avx2(b, c).0) }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        lanes!(u64; 4; a, b, c => |x, y, z| x.wrapping_add(mul52(y, z).0))
    }
}

#[inline(always)]
pub fn _mm512_reduce_add_epi32(a: __m512i) -> i32 {
    let a: [i32; 16] = cast(a);
    let (mut s, mut i) = (0i32, 0);
    while i < 16 {
        s = s.wrapping_add(a[i]);
        i += 1;
    }
    s
}
#[inline(always)]
pub fn _mm512_reduce_add_epi64(a: __m512i) -> i64 {
    let a: [i64; 8] = cast(a);
    let (mut s, mut i) = (0i64, 0);
    while i < 8 {
        s = s.wrapping_add(a[i]);
        i += 1;
    }
    s
}
