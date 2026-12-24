//! Data movement: set and broadcast, casts, integer widenings and truncations, unpacks, shuffles, permutes, compress,
//! blends and masked moves. Every function gives the instruction's exact bits. The hot ones have AVX2 paths (two
//! 256-bit halves) and NEON paths (four 128-bit quarters); the rest, and other targets, use plain loops.
//! No function here depends on the inliner: no closures, iterators or helpers that are not #[inline(always)].
//!
//! Timing: the plain paths of the permutes and byte shuffles index arrays by the index vectors, and compress writes at
//! positions that the mask decides, so their time may depend on those values (the AVX2 and NEON paths of the permutes
//! look up in registers).
#![allow(unreachable_code)]
use super::*;
#[cfg(target_arch = "aarch64")]
use core::arch::aarch64 as arm;
#[cfg(target_arch = "x86_64")]
#[allow(unused_imports)]
use core::arch::x86_64 as x86;

/// AVX2 helpers on halves.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod v {
    use core::arch::x86_64::*;
    /// All ones in 64-bit lane i (of eight, over two halves) where bit i of k is set.
    #[inline(always)]
    pub fn m64(k: u8) -> [__m256i; 2] {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let v = _mm256_set1_epi64x(k as i64);
            let (b0, b1) = (_mm256_setr_epi64x(1, 2, 4, 8), _mm256_setr_epi64x(16, 32, 64, 128));
            [_mm256_cmpeq_epi64(_mm256_and_si256(v, b0), b0), _mm256_cmpeq_epi64(_mm256_and_si256(v, b1), b1)]
        }
    }
    /// All ones in 32-bit lane i (of sixteen) where bit i of k is set.
    #[inline(always)]
    pub fn m32(k: u16) -> [__m256i; 2] {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let v = _mm256_set1_epi32(k as i32);
            let b0 = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
            let b1 = _mm256_setr_epi32(256, 512, 1024, 2048, 4096, 8192, 16384, 32768);
            [_mm256_cmpeq_epi32(_mm256_and_si256(v, b0), b0), _mm256_cmpeq_epi32(_mm256_and_si256(v, b1), b1)]
        }
    }
    /// Dword indices for a 64-bit permute within 256 bits: lane i of the result takes qword (x_i mod 4).
    #[inline(always)]
    pub fn qidx(x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let j2 = _mm256_slli_epi64::<1>(_mm256_and_si256(x, _mm256_set1_epi64x(3)));
            _mm256_or_si256(j2, _mm256_slli_epi64::<32>(_mm256_add_epi64(j2, _mm256_set1_epi64x(1))))
        }
    }
    /// All ones in the 64-bit lanes of x that have bit `bit` set.
    #[inline(always)]
    pub fn qbit(x: __m256i, bit: i64) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let b = _mm256_set1_epi64x(bit);
            _mm256_cmpeq_epi64(_mm256_and_si256(x, b), b)
        }
    }
    /// Where the top bit of each byte of m is set, b; elsewhere a.
    #[inline(always)]
    pub fn sel(a: __m256i, b: __m256i, m: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe { _mm256_blendv_epi8(a, b, m) }
    }
    /// Where the top bit of each 32-bit lane of m is set, b; elsewhere a.
    #[inline(always)]
    pub fn sel32(a: __m256i, b: __m256i, m: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            _mm256_castps_si256(_mm256_blendv_ps(
                _mm256_castsi256_ps(a),
                _mm256_castsi256_ps(b),
                _mm256_castsi256_ps(m),
            ))
        }
    }
    /// 32-bit lane i of the result is lane (x_i mod 16) of the 512-bit vector h.
    #[inline(always)]
    pub fn perm32(h: [__m256i; 2], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            sel32(
                _mm256_permutevar8x32_epi32(h[0], x),
                _mm256_permutevar8x32_epi32(h[1], x),
                _mm256_slli_epi32::<28>(x),
            )
        }
    }
    /// 64-bit lane i of the result is lane (x_i mod 8) of h.
    #[inline(always)]
    pub fn perm64(h: [__m256i; 2], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let d = qidx(x);
            sel(_mm256_permutevar8x32_epi32(h[0], d), _mm256_permutevar8x32_epi32(h[1], d), qbit(x, 4))
        }
    }
    /// 64-bit lane i of the result is lane (x_i mod 16) of the concatenation a:b.
    #[inline(always)]
    pub fn perm2x64(a: [__m256i; 2], b: [__m256i; 2], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let (d, hi) = (qidx(x), qbit(x, 4));
            let pa = sel(_mm256_permutevar8x32_epi32(a[0], d), _mm256_permutevar8x32_epi32(a[1], d), hi);
            let pb = sel(_mm256_permutevar8x32_epi32(b[0], d), _mm256_permutevar8x32_epi32(b[1], d), hi);
            sel(pa, pb, qbit(x, 8))
        }
    }
    /// 32-bit lane i of the result is lane (x_i mod 32) of the concatenation a:b.
    #[inline(always)]
    pub fn perm2x32(a: [__m256i; 2], b: [__m256i; 2], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let hi = _mm256_slli_epi32::<28>(x);
            let pa = sel32(_mm256_permutevar8x32_epi32(a[0], x), _mm256_permutevar8x32_epi32(a[1], x), hi);
            let pb = sel32(_mm256_permutevar8x32_epi32(b[0], x), _mm256_permutevar8x32_epi32(b[1], x), hi);
            sel32(pa, pb, _mm256_slli_epi32::<27>(x))
        }
    }
    /// Byte lookup in a 128-byte table (eight 16-byte lanes, each broadcast): byte i is table byte (x_i mod 128).
    #[inline(always)]
    pub fn look128(t: &[__m256i; 8], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let lo = _mm256_and_si256(x, _mm256_set1_epi8(0x0f));
            let (b4, b5, b6) =
                (_mm256_slli_epi16::<3>(x), _mm256_slli_epi16::<2>(x), _mm256_slli_epi16::<1>(x));
            let s01 = sel(_mm256_shuffle_epi8(t[0], lo), _mm256_shuffle_epi8(t[1], lo), b4);
            let s23 = sel(_mm256_shuffle_epi8(t[2], lo), _mm256_shuffle_epi8(t[3], lo), b4);
            let s45 = sel(_mm256_shuffle_epi8(t[4], lo), _mm256_shuffle_epi8(t[5], lo), b4);
            let s67 = sel(_mm256_shuffle_epi8(t[6], lo), _mm256_shuffle_epi8(t[7], lo), b4);
            sel(sel(s01, s23, b5), sel(s45, s67, b5), b6)
        }
    }
    /// The 128-bit lane of a 512-bit vector (given as halves) broadcast to both lanes of a 256-bit vector.
    #[inline(always)]
    pub fn bcast(h: [__m256i; 2], s: usize) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let l = if s & 1 == 0 {
                _mm256_castsi256_si128(h[s >> 1])
            } else {
                _mm256_extracti128_si256::<1>(h[s >> 1])
            };
            _mm256_broadcastsi128_si256(l)
        }
    }
    /// Byte lookup in a 64-byte table (four 16-byte lanes t[0..4], each broadcast): byte i is table byte (x_i mod 64).
    #[inline(always)]
    pub fn look64(t: &[__m256i; 4], x: __m256i) -> __m256i {
        // SAFETY: module v is compiled only when the build has AVX2 (its cfg), so these instructions exist on every CPU the build runs on.
        unsafe {
            let lo = _mm256_and_si256(x, _mm256_set1_epi8(0x0f));
            let (b4, b5) = (_mm256_slli_epi16::<3>(x), _mm256_slli_epi16::<2>(x));
            let s01 = sel(_mm256_shuffle_epi8(t[0], lo), _mm256_shuffle_epi8(t[1], lo), b4);
            let s23 = sel(_mm256_shuffle_epi8(t[2], lo), _mm256_shuffle_epi8(t[3], lo), b4);
            sel(s01, s23, b5)
        }
    }
}

/// NEON helpers on quarters.
#[cfg(target_arch = "aarch64")]
mod n {
    use super::cast;
    use core::arch::aarch64::*;
    /// All ones in 64-bit lane i (of eight, over four quarters) where bit i of k is set.
    #[inline(always)]
    pub fn m64(k: u8) -> [uint64x2_t; 4] {
        let c: [uint64x2_t; 4] = cast([1u64, 2, 4, 8, 16, 32, 64, 128]);
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        let v = unsafe { vdupq_n_u64(k as u64) };
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { [vtstq_u64(v, c[0]), vtstq_u64(v, c[1]), vtstq_u64(v, c[2]), vtstq_u64(v, c[3])] }
    }
    /// All ones in 32-bit lane i (of sixteen) where bit i of k is set.
    #[inline(always)]
    pub fn m32(k: u16) -> [uint32x4_t; 4] {
        let c: [uint32x4_t; 4] =
            cast([1u32, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768]);
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        let v = unsafe { vdupq_n_u32(k as u32) };
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { [vtstq_u32(v, c[0]), vtstq_u32(v, c[1]), vtstq_u32(v, c[2]), vtstq_u32(v, c[3])] }
    }
    /// The four quarters of a 512-bit value as a table for TBL/TBX.
    #[inline(always)]
    pub fn tab(a: [uint8x16_t; 4]) -> uint8x16x4_t {
        uint8x16x4_t(a[0], a[1], a[2], a[3])
    }
    /// Byte indices into a table of 8-byte elements: element index j (in the low byte of each 64-bit lane, already
    /// reduced) becomes the bytes 8j .. 8j + 7.
    #[inline(always)]
    pub fn bytes_of_q(j: uint8x16_t) -> uint8x16_t {
        let rep: uint8x16_t = cast([0u8, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8]);
        let off: uint8x16_t = cast([0u8, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]);
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vaddq_u8(vshlq_n_u8::<3>(vqtbl1q_u8(j, rep)), off) }
    }
    /// The same for 4-byte elements, index in the low byte of each 32-bit lane.
    #[inline(always)]
    pub fn bytes_of_d(j: uint8x16_t) -> uint8x16_t {
        let rep: uint8x16_t = cast([0u8, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12]);
        let off: uint8x16_t = cast([0u8, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]);
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vaddq_u8(vshlq_n_u8::<2>(vqtbl1q_u8(j, rep)), off) }
    }
    /// Byte i from the 128-byte table a:b (index already reduced mod 128).
    #[inline(always)]
    pub fn look128(a: uint8x16x4_t, b: uint8x16x4_t, x: uint8x16_t) -> uint8x16_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vqtbx4q_u8(vqtbl4q_u8(a, x), b, vsubq_u8(x, vdupq_n_u8(64))) }
    }
}

// --- masks and selection (each byte of a mask is all ones or all zeros)

/// All ones in the 64-bit lanes whose bit of k is set.
#[inline(always)]
fn mask64(k: u8) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return cast(v::m64(k));
    #[cfg(target_arch = "aarch64")]
    return cast(n::m64(k));
    cast(lanes!(u64; 8; |i| 0u64.wrapping_sub((k as u64 >> i) & 1)))
}
/// All ones in the 32-bit lanes whose bit of k is set.
#[inline(always)]
fn mask32(k: u16) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return cast(v::m32(k));
    #[cfg(target_arch = "aarch64")]
    return cast(n::m32(k));
    cast(lanes!(u32; 16; |i| 0u32.wrapping_sub((k as u32 >> i) & 1)))
}
/// b where m is all ones, a elsewhere.
#[inline(always)]
fn select(m: __m512i, a: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return h3!(v::sel, a, b, m);
    #[cfg(target_arch = "aarch64")]
    return {
        let (m, a, b): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) =
            (cast(m), cast(a), cast(b));
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            cast([
                arm::vbslq_u8(m[0], b[0], a[0]),
                arm::vbslq_u8(m[1], b[1], a[1]),
                arm::vbslq_u8(m[2], b[2], a[2]),
                arm::vbslq_u8(m[3], b[3], a[3]),
            ])
        }
    };
    lanes!(u64; 8; a, b, m => |x, y, z| (y & z) | (x & !z))
}
/// a where m is all ones, zero elsewhere.
#[inline(always)]
fn keep(a: __m512i, m: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe { h2!(x86::_mm256_and_si256, a, m) };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe { q2!(arm::uint64x2_t, arm::vandq_u64, a, m) };
    lanes!(u64; 8; a, m => |x, y| x & y)
}

// --- set, set1, setr, setzero, cvtsi, extract

#[inline(always)]
pub fn _mm256_set1_epi32(a: i32) -> __m256i {
    cast([a; 8])
}
#[inline(always)]
pub fn _mm256_set1_epi64x(a: i64) -> __m256i {
    cast([a; 4])
}
#[inline(always)]
pub fn _mm256_set1_epi8(a: i8) -> __m256i {
    cast([a; 32])
}
#[inline(always)]
pub fn _mm256_set_epi32(e0: i32, e1: i32, e2: i32, e3: i32, e4: i32, e5: i32, e6: i32, e7: i32) -> __m256i {
    cast([e7, e6, e5, e4, e3, e2, e1, e0])
}
#[inline(always)]
pub fn _mm256_setr_epi32(e0: i32, e1: i32, e2: i32, e3: i32, e4: i32, e5: i32, e6: i32, e7: i32) -> __m256i {
    cast([e0, e1, e2, e3, e4, e5, e6, e7])
}
#[inline(always)]
pub fn _mm256_setzero_si256() -> __m256i {
    cast([0u64; 4])
}
#[inline(always)]
pub fn _mm512_set1_epi32(a: i32) -> __m512i {
    cast([a; 16])
}
#[inline(always)]
pub fn _mm512_set1_epi64(a: i64) -> __m512i {
    cast([a; 8])
}
#[inline(always)]
pub fn _mm512_set1_epi8(a: i8) -> __m512i {
    cast([a; 64])
}
#[inline(always)]
pub fn _mm512_set_epi64(e0: i64, e1: i64, e2: i64, e3: i64, e4: i64, e5: i64, e6: i64, e7: i64) -> __m512i {
    cast([e7, e6, e5, e4, e3, e2, e1, e0])
}
/// As in core::arch, the first argument (named e15) is element 0.
#[inline(always)]
pub fn _mm512_setr_epi32(
    e15: i32,
    e14: i32,
    e13: i32,
    e12: i32,
    e11: i32,
    e10: i32,
    e9: i32,
    e8: i32,
    e7: i32,
    e6: i32,
    e5: i32,
    e4: i32,
    e3: i32,
    e2: i32,
    e1: i32,
    e0: i32,
) -> __m512i {
    cast([e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0])
}
#[inline(always)]
pub fn _mm512_setr_epi64(e0: i64, e1: i64, e2: i64, e3: i64, e4: i64, e5: i64, e6: i64, e7: i64) -> __m512i {
    cast([e0, e1, e2, e3, e4, e5, e6, e7])
}
#[inline(always)]
pub fn _mm512_setzero_si512() -> __m512i {
    cast([0u64; 8])
}
#[inline(always)]
pub fn _mm512_maskz_set1_epi64(k: __mmask8, a: i64) -> __m512i {
    keep(_mm512_set1_epi64(a), mask64(k))
}

#[inline(always)]
pub fn _mm_set_epi64x(e1: i64, e0: i64) -> __m128i {
    cast([e0, e1])
}
/// As in core::arch, the first argument (named e15) is element 0.
#[inline(always)]
pub fn _mm_setr_epi8(
    e15: i8,
    e14: i8,
    e13: i8,
    e12: i8,
    e11: i8,
    e10: i8,
    e9: i8,
    e8: i8,
    e7: i8,
    e6: i8,
    e5: i8,
    e4: i8,
    e3: i8,
    e2: i8,
    e1: i8,
    e0: i8,
) -> __m128i {
    cast([e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0])
}
#[inline(always)]
pub fn _mm_setzero_si128() -> __m128i {
    cast([0u64; 2])
}
#[inline(always)]
pub fn _mm_cvtsi128_si64(a: __m128i) -> i64 {
    let a: [i64; 2] = cast(a);
    a[0]
}
#[inline(always)]
pub fn _mm_cvtsi32_si128(a: i32) -> __m128i {
    cast([a, 0, 0, 0])
}
#[inline(always)]
pub fn _mm_cvtsi64_si128(a: i64) -> __m128i {
    cast([a, 0])
}
#[inline(always)]
pub fn _mm_extract_epi64<const IMM1: i32>(a: __m128i) -> i64 {
    const { assert!(IMM1 >= 0 && IMM1 <= 1) };
    let a: [i64; 2] = cast(a);
    a[(IMM1 & 1) as usize]
}

// --- casts, broadcasts, extract and insert of halves

#[inline(always)]
pub fn _mm512_broadcast_i32x4(a: __m128i) -> __m512i {
    let a: [u64; 2] = cast(a);
    cast([a[0], a[1], a[0], a[1], a[0], a[1], a[0], a[1]])
}
#[inline(always)]
pub fn _mm512_broadcast_i64x4(a: __m256i) -> __m512i {
    let a: [u64; 4] = cast(a);
    cast([a[0], a[1], a[2], a[3], a[0], a[1], a[2], a[3]])
}
/// Intel and core::arch leave the upper half indeterminate; this gives zeros (as the real intrinsic did in every test).
#[inline(always)]
pub fn _mm512_castsi256_si512(a: __m256i) -> __m512i {
    let a: [u64; 4] = cast(a);
    cast([a, [0u64; 4]])
}
#[inline(always)]
pub fn _mm512_castsi512_si256(a: __m512i) -> __m256i {
    let a: [[u64; 4]; 2] = cast(a);
    cast(a[0])
}
#[inline(always)]
pub fn _mm512_extracti64x4_epi64<const IMM1: i32>(a: __m512i) -> __m256i {
    const { assert!(IMM1 >= 0 && IMM1 <= 1) };
    let a: [[u64; 4]; 2] = cast(a);
    cast(a[(IMM1 & 1) as usize])
}
#[inline(always)]
pub fn _mm512_inserti64x4<const IMM8: i32>(a: __m512i, b: __m256i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 1) };
    let (a, b): ([[u64; 4]; 2], [u64; 4]) = (cast(a), cast(b));
    if IMM8 & 1 == 0 { cast([b, a[1]]) } else { cast([a[0], b]) }
}

// --- integer widenings (sign or zero extension) and truncations

#[inline(always)]
pub fn _mm256_cvtepi8_epi32(a: __m128i) -> __m256i {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let a: arm::int8x16_t = cast(a);
        let w = arm::vmovl_s8(arm::vget_low_s8(a));
        cast([arm::vmovl_s16(arm::vget_low_s16(w)), arm::vmovl_high_s16(w)])
    };
    let a: [i8; 16] = cast(a);
    cast(lanes!(i32; 8; |i| a[i] as i32))
}
#[inline(always)]
pub fn _mm512_cvtepi16_epi32(a: __m256i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m128i; 2] = cast(a);
        cast([x86::_mm256_cvtepi16_epi32(h[0]), x86::_mm256_cvtepi16_epi32(h[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::int16x8_t; 2] = cast(a);
        cast([
            arm::vmovl_s16(arm::vget_low_s16(q[0])),
            arm::vmovl_high_s16(q[0]),
            arm::vmovl_s16(arm::vget_low_s16(q[1])),
            arm::vmovl_high_s16(q[1]),
        ])
    };
    let a: [i16; 16] = cast(a);
    cast(lanes!(i32; 16; |i| a[i] as i32))
}
#[inline(always)]
pub fn _mm512_cvtepi32_epi64(a: __m256i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m128i; 2] = cast(a);
        cast([x86::_mm256_cvtepi32_epi64(h[0]), x86::_mm256_cvtepi32_epi64(h[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::int32x4_t; 2] = cast(a);
        cast([
            arm::vmovl_s32(arm::vget_low_s32(q[0])),
            arm::vmovl_high_s32(q[0]),
            arm::vmovl_s32(arm::vget_low_s32(q[1])),
            arm::vmovl_high_s32(q[1]),
        ])
    };
    let a: [i32; 8] = cast(a);
    cast(lanes!(i64; 8; |i| a[i] as i64))
}
#[inline(always)]
pub fn _mm512_cvtepi8_epi16(a: __m256i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m128i; 2] = cast(a);
        cast([x86::_mm256_cvtepi8_epi16(h[0]), x86::_mm256_cvtepi8_epi16(h[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::int8x16_t; 2] = cast(a);
        cast([
            arm::vmovl_s8(arm::vget_low_s8(q[0])),
            arm::vmovl_high_s8(q[0]),
            arm::vmovl_s8(arm::vget_low_s8(q[1])),
            arm::vmovl_high_s8(q[1]),
        ])
    };
    let a: [i8; 32] = cast(a);
    cast(lanes!(i16; 32; |i| a[i] as i16))
}
#[inline(always)]
pub fn _mm512_cvtepu32_epi64(a: __m256i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m128i; 2] = cast(a);
        cast([x86::_mm256_cvtepu32_epi64(h[0]), x86::_mm256_cvtepu32_epi64(h[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::uint32x4_t; 2] = cast(a);
        cast([
            arm::vmovl_u32(arm::vget_low_u32(q[0])),
            arm::vmovl_high_u32(q[0]),
            arm::vmovl_u32(arm::vget_low_u32(q[1])),
            arm::vmovl_high_u32(q[1]),
        ])
    };
    let a: [u32; 8] = cast(a);
    cast(lanes!(u64; 8; |i| a[i] as u64))
}
#[inline(always)]
pub fn _mm512_cvtepu8_epi32(a: __m128i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let a: x86::__m128i = cast(a);
        cast([x86::_mm256_cvtepu8_epi32(a), x86::_mm256_cvtepu8_epi32(x86::_mm_unpackhi_epi64(a, a))])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let a: arm::uint8x16_t = cast(a);
        let (l, h) = (arm::vmovl_u8(arm::vget_low_u8(a)), arm::vmovl_high_u8(a));
        cast([
            arm::vmovl_u16(arm::vget_low_u16(l)),
            arm::vmovl_high_u16(l),
            arm::vmovl_u16(arm::vget_low_u16(h)),
            arm::vmovl_high_u16(h),
        ])
    };
    let a: [u8; 16] = cast(a);
    cast(lanes!(u32; 16; |i| a[i] as u32))
}
#[inline(always)]
pub fn _mm512_cvtepi32_epi16(a: __m512i) -> __m256i {
    // Masked to 16 bits, the values pass unsigned saturation unchanged; PACKUSDW interleaves 128-bit lanes, which VPERMQ undoes.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m256i; 2] = cast(a);
        let m = x86::_mm256_set1_epi32(0xffff);
        cast(x86::_mm256_permute4x64_epi64::<0xd8>(x86::_mm256_packus_epi32(
            x86::_mm256_and_si256(h[0], m),
            x86::_mm256_and_si256(h[1], m),
        )))
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::uint16x8_t; 4] = cast(a);
        cast([arm::vuzp1q_u16(q[0], q[1]), arm::vuzp1q_u16(q[2], q[3])])
    };
    let a: [i32; 16] = cast(a);
    cast(lanes!(i16; 16; |i| a[i] as i16))
}
#[inline(always)]
pub fn _mm512_cvtepi32_epi8(a: __m512i) -> __m128i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m256i; 2] = cast(a);
        let m = x86::_mm256_set1_epi32(0xff);
        let w = x86::_mm256_packus_epi32(x86::_mm256_and_si256(h[0], m), x86::_mm256_and_si256(h[1], m));
        let b = x86::_mm256_packus_epi16(w, w);
        cast(x86::_mm256_castsi256_si128(x86::_mm256_permutevar8x32_epi32(
            b,
            x86::_mm256_setr_epi32(0, 4, 1, 5, 0, 4, 1, 5),
        )))
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::uint8x16_t; 4] = cast(a);
        let i: arm::uint8x16_t = cast([0u8, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60]);
        cast(arm::vqtbl4q_u8(n::tab(q), i))
    };
    let a: [i32; 16] = cast(a);
    cast(lanes!(i8; 16; |i| a[i] as i8))
}
#[inline(always)]
pub fn _mm512_cvtepi64_epi32(a: __m512i) -> __m256i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [x86::__m256i; 2] = cast(a);
        let s = x86::_mm256_shuffle_ps::<0b10_00_10_00>(
            x86::_mm256_castsi256_ps(h[0]),
            x86::_mm256_castsi256_ps(h[1]),
        );
        cast(x86::_mm256_permute4x64_epi64::<0xd8>(x86::_mm256_castps_si256(s)))
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::uint32x4_t; 4] = cast(a);
        cast([arm::vuzp1q_u32(q[0], q[1]), arm::vuzp1q_u32(q[2], q[3])])
    };
    let a: [i64; 8] = cast(a);
    cast(lanes!(i32; 8; |i| a[i] as i32))
}
/// The eight bytes go to the low half; the high half is zero.
#[inline(always)]
pub fn _mm512_cvtepi64_epi8(a: __m512i) -> __m128i {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [arm::uint8x16_t; 4] = cast(a);
        let i: arm::uint8x16_t =
            cast([0u8, 8, 16, 24, 32, 40, 48, 56, 255, 255, 255, 255, 255, 255, 255, 255]);
        cast(arm::vqtbl4q_u8(n::tab(q), i))
    };
    let a: [i64; 8] = cast(a);
    cast(lanes!(i8; 16; |i| if i < 8 { a[i] as i8 } else { 0 }))
}

// --- unpacks (within each 128-bit lane)

/// The unpacks of 512 bits: within each 128-bit lane, interleave the low (or high) halves of a and b element by element.
macro_rules! unpack512 {
    ($name:ident, $t:ty, $n:expr, $hi:expr, $avx2:ident, $neon_t:ident, $neon:ident) => {
        #[inline(always)] pub fn $name(a: __m512i, b: __m512i) -> __m512i {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
            return unsafe { h2!(x86::$avx2, a, b) };
            #[cfg(target_arch = "aarch64")]
            // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
            return unsafe { q2!(arm::$neon_t, arm::$neon, a, b) };
            let (a, b): ([$t; $n], [$t; $n]) = (cast(a), cast(b));
            const PER: usize = $n / 4;
            cast(lanes!($t; $n; |i| { let (l, p) = (i / PER, i % PER); let j = l * PER + p / 2 + if $hi { PER / 2 } else { 0 }; if p % 2 == 0 { a[j] } else { b[j] } }))
        }
    };
}
unpack512!(_mm512_unpackhi_epi8, u8, 64, true, _mm256_unpackhi_epi8, uint8x16_t, vzip2q_u8);
unpack512!(_mm512_unpacklo_epi8, u8, 64, false, _mm256_unpacklo_epi8, uint8x16_t, vzip1q_u8);
unpack512!(_mm512_unpackhi_epi16, u16, 32, true, _mm256_unpackhi_epi16, uint16x8_t, vzip2q_u16);
unpack512!(_mm512_unpacklo_epi16, u16, 32, false, _mm256_unpacklo_epi16, uint16x8_t, vzip1q_u16);
unpack512!(_mm512_unpackhi_epi32, u32, 16, true, _mm256_unpackhi_epi32, uint32x4_t, vzip2q_u32);
unpack512!(_mm512_unpacklo_epi32, u32, 16, false, _mm256_unpacklo_epi32, uint32x4_t, vzip1q_u32);
unpack512!(_mm512_unpackhi_epi64, u64, 8, true, _mm256_unpackhi_epi64, uint64x2_t, vzip2q_u64);
unpack512!(_mm512_unpacklo_epi64, u64, 8, false, _mm256_unpacklo_epi64, uint64x2_t, vzip1q_u64);

// --- shuffles with immediates

#[inline(always)]
pub fn _mm_shuffle_epi32<const IMM8: i32>(a: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let a: [u32; 4] = cast(a);
    cast([
        a[(IMM8 & 3) as usize],
        a[((IMM8 >> 2) & 3) as usize],
        a[((IMM8 >> 4) & 3) as usize],
        a[((IMM8 >> 6) & 3) as usize],
    ])
}

#[inline(always)]
pub fn _mm512_shuffle_epi32<const MASK: _MM_PERM_ENUM>(a: __m512i) -> __m512i {
    const { assert!(MASK >= 0 && MASK <= 255) };
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe { h1!(x86::_mm256_shuffle_epi32::<MASK>, a) };
    let a: [[u32; 4]; 4] = cast(a);
    let s = [
        (MASK & 3) as usize,
        ((MASK >> 2) & 3) as usize,
        ((MASK >> 4) & 3) as usize,
        ((MASK >> 6) & 3) as usize,
    ];
    cast([
        [a[0][s[0]], a[0][s[1]], a[0][s[2]], a[0][s[3]]],
        [a[1][s[0]], a[1][s[1]], a[1][s[2]], a[1][s[3]]],
        [a[2][s[0]], a[2][s[1]], a[2][s[2]], a[2][s[3]]],
        [a[3][s[0]], a[3][s[1]], a[3][s[2]], a[3][s[3]]],
    ])
}
#[inline(always)]
pub fn _mm512_mask_shuffle_epi32<const MASK: _MM_PERM_ENUM>(
    src: __m512i,
    k: __mmask16,
    a: __m512i,
) -> __m512i {
    const { assert!(MASK >= 0 && MASK <= 255) };
    select(mask32(k), src, _mm512_shuffle_epi32::<MASK>(a))
}
/// Lanes 0 and 1 (of 128 bits) come from a, lanes 2 and 3 from b, each chosen by two bits of MASK.
#[inline(always)]
pub fn _mm512_shuffle_i64x2<const MASK: i32>(a: __m512i, b: __m512i) -> __m512i {
    const { assert!(MASK >= 0 && MASK <= 255) };
    let (a, b): ([u128; 4], [u128; 4]) = (cast(a), cast(b));
    cast([
        a[(MASK & 3) as usize],
        a[((MASK >> 2) & 3) as usize],
        b[((MASK >> 4) & 3) as usize],
        b[((MASK >> 6) & 3) as usize],
    ])
}

// --- byte shuffle within 128-bit lanes, and permutes across the vector

/// Within each 128-bit lane: byte i is a's byte (b_i mod 16) of the same lane, or zero when b_i has its sign bit set.
#[inline(always)]
pub fn _mm512_shuffle_epi8(a: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe { h2!(x86::_mm256_shuffle_epi8, a, b) };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (a, b): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) = (cast(a), cast(b));
        let m = arm::vdupq_n_u8(0x8f);
        cast([
            arm::vqtbl1q_u8(a[0], arm::vandq_u8(b[0], m)),
            arm::vqtbl1q_u8(a[1], arm::vandq_u8(b[1], m)),
            arm::vqtbl1q_u8(a[2], arm::vandq_u8(b[2], m)),
            arm::vqtbl1q_u8(a[3], arm::vandq_u8(b[3], m)),
        ])
    };
    let (a, b): ([u8; 64], [u8; 64]) = (cast(a), cast(b));
    cast(lanes!(u8; 64; |i| if b[i] & 0x80 != 0 { 0 } else { a[(i & !15) | (b[i] & 15) as usize] }))
}

#[inline(always)]
pub fn _mm512_permutexvar_epi8(idx: __m512i, a: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, h): ([x86::__m256i; 2], [x86::__m256i; 2]) = (cast(idx), cast(a));
        let t = [v::bcast(h, 0), v::bcast(h, 1), v::bcast(h, 2), v::bcast(h, 3)];
        cast([v::look64(&t, x[0]), v::look64(&t, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) = (cast(idx), cast(a));
        let (t, m) = (n::tab(a), arm::vdupq_n_u8(63));
        cast([
            arm::vqtbl4q_u8(t, arm::vandq_u8(x[0], m)),
            arm::vqtbl4q_u8(t, arm::vandq_u8(x[1], m)),
            arm::vqtbl4q_u8(t, arm::vandq_u8(x[2], m)),
            arm::vqtbl4q_u8(t, arm::vandq_u8(x[3], m)),
        ])
    };
    let (x, a): ([u8; 64], [u8; 64]) = (cast(idx), cast(a));
    cast(lanes!(u8; 64; |i| a[(x[i] & 63) as usize]))
}
#[inline(always)]
pub fn _mm512_permutexvar_epi32(idx: __m512i, a: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, h): ([x86::__m256i; 2], [x86::__m256i; 2]) = (cast(idx), cast(a));
        cast([v::perm32(h, x[0]), v::perm32(h, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) = (cast(idx), cast(a));
        let (t, m) = (n::tab(a), arm::vdupq_n_u8(15));
        cast([
            arm::vqtbl4q_u8(t, n::bytes_of_d(arm::vandq_u8(x[0], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_d(arm::vandq_u8(x[1], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_d(arm::vandq_u8(x[2], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_d(arm::vandq_u8(x[3], m))),
        ])
    };
    let (x, a): ([u32; 16], [u32; 16]) = (cast(idx), cast(a));
    cast(lanes!(u32; 16; |i| a[(x[i] & 15) as usize]))
}
#[inline(always)]
pub fn _mm512_permutexvar_epi64(idx: __m512i, a: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, h): ([x86::__m256i; 2], [x86::__m256i; 2]) = (cast(idx), cast(a));
        cast([v::perm64(h, x[0]), v::perm64(h, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) = (cast(idx), cast(a));
        let (t, m) = (n::tab(a), arm::vdupq_n_u8(7));
        cast([
            arm::vqtbl4q_u8(t, n::bytes_of_q(arm::vandq_u8(x[0], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_q(arm::vandq_u8(x[1], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_q(arm::vandq_u8(x[2], m))),
            arm::vqtbl4q_u8(t, n::bytes_of_q(arm::vandq_u8(x[3], m))),
        ])
    };
    let (x, a): ([u64; 8], [u64; 8]) = (cast(idx), cast(a));
    cast(lanes!(u64; 8; |i| a[(x[i] & 7) as usize]))
}
#[inline(always)]
pub fn _mm512_mask_permutexvar_epi64(src: __m512i, k: __mmask8, idx: __m512i, a: __m512i) -> __m512i {
    select(mask64(k), src, _mm512_permutexvar_epi64(idx, a))
}
#[inline(always)]
pub fn _mm512_maskz_permutexvar_epi8(k: __mmask64, idx: __m512i, a: __m512i) -> __m512i {
    keep(_mm512_permutexvar_epi8(idx, a), _mm512_movm_epi8(k))
}
/// Element i is element (idx_i mod 2N) of the concatenation a:b, N being the element count.
#[inline(always)]
pub fn _mm512_permutex2var_epi8(a: __m512i, idx: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, ha, hb): ([x86::__m256i; 2], [x86::__m256i; 2], [x86::__m256i; 2]) =
            (cast(idx), cast(a), cast(b));
        let t = [
            v::bcast(ha, 0),
            v::bcast(ha, 1),
            v::bcast(ha, 2),
            v::bcast(ha, 3),
            v::bcast(hb, 0),
            v::bcast(hb, 1),
            v::bcast(hb, 2),
            v::bcast(hb, 3),
        ];
        cast([v::look128(&t, x[0]), v::look128(&t, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a, b): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) =
            (cast(idx), cast(a), cast(b));
        let (ta, tb, m) = (n::tab(a), n::tab(b), arm::vdupq_n_u8(127));
        cast([
            n::look128(ta, tb, arm::vandq_u8(x[0], m)),
            n::look128(ta, tb, arm::vandq_u8(x[1], m)),
            n::look128(ta, tb, arm::vandq_u8(x[2], m)),
            n::look128(ta, tb, arm::vandq_u8(x[3], m)),
        ])
    };
    let (a, x, b): ([u8; 64], [u8; 64], [u8; 64]) = (cast(a), cast(idx), cast(b));
    cast(lanes!(u8; 64; |i| { let j = (x[i] & 127) as usize; if j < 64 { a[j] } else { b[j - 64] } }))
}
#[inline(always)]
pub fn _mm512_permutex2var_epi32(a: __m512i, idx: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, ha, hb): ([x86::__m256i; 2], [x86::__m256i; 2], [x86::__m256i; 2]) =
            (cast(idx), cast(a), cast(b));
        cast([v::perm2x32(ha, hb, x[0]), v::perm2x32(ha, hb, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a, b): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) =
            (cast(idx), cast(a), cast(b));
        let (ta, tb, m) = (n::tab(a), n::tab(b), arm::vdupq_n_u8(31));
        cast([
            n::look128(ta, tb, n::bytes_of_d(arm::vandq_u8(x[0], m))),
            n::look128(ta, tb, n::bytes_of_d(arm::vandq_u8(x[1], m))),
            n::look128(ta, tb, n::bytes_of_d(arm::vandq_u8(x[2], m))),
            n::look128(ta, tb, n::bytes_of_d(arm::vandq_u8(x[3], m))),
        ])
    };
    let (a, x, b): ([u32; 16], [u32; 16], [u32; 16]) = (cast(a), cast(idx), cast(b));
    cast(lanes!(u32; 16; |i| { let j = (x[i] & 31) as usize; if j < 16 { a[j] } else { b[j - 16] } }))
}
#[inline(always)]
pub fn _mm512_permutex2var_epi64(a: __m512i, idx: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return {
        let (x, ha, hb): ([x86::__m256i; 2], [x86::__m256i; 2], [x86::__m256i; 2]) =
            (cast(idx), cast(a), cast(b));
        cast([v::perm2x64(ha, hb, x[0]), v::perm2x64(ha, hb, x[1])])
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let (x, a, b): ([arm::uint8x16_t; 4], [arm::uint8x16_t; 4], [arm::uint8x16_t; 4]) =
            (cast(idx), cast(a), cast(b));
        let (ta, tb, m) = (n::tab(a), n::tab(b), arm::vdupq_n_u8(15));
        cast([
            n::look128(ta, tb, n::bytes_of_q(arm::vandq_u8(x[0], m))),
            n::look128(ta, tb, n::bytes_of_q(arm::vandq_u8(x[1], m))),
            n::look128(ta, tb, n::bytes_of_q(arm::vandq_u8(x[2], m))),
            n::look128(ta, tb, n::bytes_of_q(arm::vandq_u8(x[3], m))),
        ])
    };
    let (a, x, b): ([u64; 8], [u64; 8], [u64; 8]) = (cast(a), cast(idx), cast(b));
    cast(lanes!(u64; 8; |i| { let j = (x[i] & 15) as usize; if j < 8 { a[j] } else { b[j - 8] } }))
}

// --- compress, blend and masked moves

/// Packs the elements of a whose mask bits are set into the low lanes, in order, and zeroes the rest.
macro_rules! compress {
    ($t:ty, $n:expr, $k:expr, $a:expr) => {{
        let (k, a): (u64, [$t; $n]) = ($k as u64, cast($a));
        let mut r = [0 as $t; $n + 1];
        let (mut i, mut j) = (0usize, 0usize);
        while i < $n {
            r[j] = a[i];
            j += ((k >> i) & 1) as usize;
            i += 1;
        }
        r[j] = 0;
        let mut o = [0 as $t; $n];
        let mut i = 0usize;
        while i < $n {
            o[i] = r[i];
            i += 1;
        }
        cast(o)
    }};
}
#[inline(always)]
pub fn _mm512_maskz_compress_epi32(k: __mmask16, a: __m512i) -> __m512i {
    compress!(u32, 16, k, a)
}
#[inline(always)]
pub fn _mm512_maskz_compress_epi64(k: __mmask8, a: __m512i) -> __m512i {
    compress!(u64, 8, k, a)
}
/// Element i is b's where bit i of k is set, else a's.
#[inline(always)]
pub fn _mm512_mask_blend_epi64(k: __mmask8, a: __m512i, b: __m512i) -> __m512i {
    select(mask64(k), a, b)
}
#[inline(always)]
pub fn _mm512_mask_mov_epi32(src: __m512i, k: __mmask16, a: __m512i) -> __m512i {
    select(mask32(k), src, a)
}

#[inline(always)]
pub fn _mm512_maskz_mov_epi8(k: __mmask64, a: __m512i) -> __m512i {
    keep(a, _mm512_movm_epi8(k))
}
#[inline(always)]
pub fn _mm512_maskz_mov_epi32(k: __mmask16, a: __m512i) -> __m512i {
    keep(a, mask32(k))
}
#[inline(always)]
pub fn _mm512_maskz_mov_epi64(k: __mmask8, a: __m512i) -> __m512i {
    keep(a, mask64(k))
}
