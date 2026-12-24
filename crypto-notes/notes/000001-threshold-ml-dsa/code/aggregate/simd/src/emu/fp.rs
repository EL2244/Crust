//! Double-precision intrinsics on __m512d. The arithmetic is IEEE-754 double arithmetic in round-to-nearest-even
//! (x86's default MXCSR), so plain Rust operators give the same bits; the fused forms are one rounding, as VFMADD is
//! (VFMADD on AVX2 halves where the build has FMA, FMLA on aarch64, and f64::mul_add, a libm call, on targets with
//! neither, correct but slow).
//!
//! NaN results. x86 returns the first NaN operand, quieted (for the fused forms the order is that of the instruction's
//! operands, which depends on the form the compiler picks, so with two NaN inputs even the real intrinsic has no fixed
//! answer), and the default NaN 0xFFF8000000000000 for an invalid operation such as inf - inf. On x86 the vector
//! instructions give these results themselves. Elsewhere (aarch64's default NaN is positive, and its negated fused
//! forms negate a NaN addend; the no-FMA fallback is libm) a NaN result is replaced by x86's: the first NaN in argument
//! order, quieted, else the default NaN. That path is taken only when some lane of the result is NaN, after one vector
//! test, so code that makes no NaN pays for the test alone.
//!
//! Every function is written without closures, iterators or helper calls that the inliner might leave outlined in a
//! large kernel (see lanes! in the parent module); the AVX2 and NEON paths spell out the 256-bit and 128-bit
//! instructions.
//!
//! Timing: the NaN fix-up is a branch on whether any lane of the result is NaN. On AVX2, _mm512_cvtpd_epi64
//! and _mm512_cvtpd_epu64 take their plain path when a lane is outside the fast range. That path and the
//! plain roundscale branch on each lane's value. So the time of these depends on the data.
#![allow(dead_code)] // each build uses only the helpers of its own paths
use super::*;
#[cfg(target_arch = "aarch64")]
use core::arch::aarch64::*;
#[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
use core::arch::x86_64::__m256d;

/// Whether the operations already give x86's NaN results (x86 itself), and whether the fused ones do (x86 with FMA).
const HW_NAN: bool = cfg!(target_arch = "x86_64");
const HW_FUSED_NAN: bool = cfg!(all(target_arch = "x86_64", target_feature = "fma"));
const DEFAULT_NAN: u64 = 0xfff8_0000_0000_0000;
#[inline(always)]
fn quiet(x: f64) -> f64 {
    f64::from_bits(x.to_bits() | 1 << 51)
}
/// x86's NaN result for operands a, b (in argument order) when the operation's result r is NaN.
#[inline(always)]
fn nan2(r: f64, a: f64, b: f64) -> f64 {
    if !r.is_nan() {
        r
    } else if a.is_nan() {
        quiet(a)
    } else if b.is_nan() {
        quiet(b)
    } else {
        f64::from_bits(DEFAULT_NAN)
    }
}
#[inline(always)]
fn nan3(r: f64, a: f64, b: f64, c: f64) -> f64 {
    if !r.is_nan() {
        r
    } else if a.is_nan() {
        quiet(a)
    } else if b.is_nan() {
        quiet(b)
    } else if c.is_nan() {
        quiet(c)
    } else {
        f64::from_bits(DEFAULT_NAN)
    }
}
/// Whether any lane of r is NaN: one vector compare per quarter on aarch64, where the answer gates the NaN fix-up.
#[inline(always)]
fn any_nan(r: [f64; 8]) -> bool {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let q: [float64x2_t; 4] = cast(r);
        let ok = vandq_u64(
            vandq_u64(vceqq_f64(q[0], q[0]), vceqq_f64(q[1], q[1])),
            vandq_u64(vceqq_f64(q[2], q[2]), vceqq_f64(q[3], q[3])),
        );
        vminvq_u32(vreinterpretq_u32_u64(ok)) == 0
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut n = false;
        let mut i = 0;
        while i < 8 {
            n |= r[i].is_nan();
            i += 1;
        }
        n
    }
}
/// The result r of a two-operand operation, with x86's NaN rules applied where this target's differ.
#[inline(always)]
fn fix2(r: [f64; 8], a: [f64; 8], b: [f64; 8]) -> [f64; 8] {
    if HW_NAN || !any_nan(r) { r } else { lanes!(f64; 8; |i| nan2(r[i], a[i], b[i])) }
}
#[inline(always)]
fn fix3(r: [f64; 8], a: [f64; 8], b: [f64; 8], c: [f64; 8]) -> [f64; 8] {
    if HW_FUSED_NAN || !any_nan(r) { r } else { lanes!(f64; 8; |i| nan3(r[i], a[i], b[i], c[i])) }
}

#[inline(always)]
fn pd(a: __m512d) -> [f64; 8] {
    cast(a)
}
#[inline(always)]
fn bits(a: __m512d) -> [u64; 8] {
    cast(a)
}

/// Round to nearest, ties to even, without a library call: below 2^52 in magnitude, adding and subtracting 2^52
/// rounds to an integer (2^52 is even, so ties go to even); at or above it every double is an integer. NaN stays NaN.
#[inline(always)]
fn rne(x: f64) -> f64 {
    let a = x.abs();
    if a < 4503599627370496.0 { ((a + 4503599627370496.0) - 4503599627370496.0).copysign(x) } else { x }
}
#[inline(always)]
fn floor(x: f64) -> f64 {
    let r = rne(x);
    if r > x { (r - 1.0).copysign(x) } else { r }
}
#[inline(always)]
fn ceil(x: f64) -> f64 {
    let r = rne(x);
    if r < x { (r + 1.0).copysign(x) } else { r }
}
#[inline(always)]
fn trunc(x: f64) -> f64 {
    if x < 0.0 { ceil(x) } else { floor(x) }
}

/// Lane i of the result is lane i of x where bit i of k is set, else lane i of y.
#[inline(always)]
fn select(k: __mmask8, x: __m512d, y: __m512d) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let (x, y): ([__m256d; 2], [__m256d; 2]) = (cast(x), cast(y));
        let bit = _mm256_setr_epi64x(1, 2, 4, 8);
        let lo = _mm256_set1_epi64x(k as i64);
        let hi = _mm256_srli_epi64::<4>(lo);
        let m0 = _mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(lo, bit), bit));
        let m1 = _mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(hi, bit), bit));
        cast([_mm256_blendv_pd(y[0], x[0], m0), _mm256_blendv_pd(y[1], x[1], m1)])
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let (x, y): ([float64x2_t; 4], [float64x2_t; 4]) = (cast(x), cast(y));
        let kk = vdupq_n_u64(k as u64);
        let b: [uint64x2_t; 4] = cast([1u64, 2, 4, 8, 16, 32, 64, 128]);
        cast([
            vbslq_f64(vtstq_u64(kk, b[0]), x[0], y[0]),
            vbslq_f64(vtstq_u64(kk, b[1]), x[1], y[1]),
            vbslq_f64(vtstq_u64(kk, b[2]), x[2], y[2]),
            vbslq_f64(vtstq_u64(kk, b[3]), x[3], y[3]),
        ])
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
    {
        let (x, y) = (bits(x), bits(y));
        cast(lanes!(u64; 8; |i| if k >> i & 1 == 1 { x[i] } else { y[i] }))
    }
}

/// A two-operand arithmetic intrinsic: $avx on AVX halves, $neon on NEON quarters (then x86's NaN results), $op in
/// plain Rust elsewhere.
macro_rules! arith2 {
    ($a:expr, $b:expr, $avx:ident, $neon:ident, |$x:ident, $y:ident| $op:expr) => {{
        #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
        // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
        unsafe {
            let (x, y): ([__m256d; 2], [__m256d; 2]) = (cast($a), cast($b));
            cast([core::arch::x86_64::$avx(x[0], y[0]), core::arch::x86_64::$avx(x[1], y[1])])
        }
        #[cfg(target_arch = "aarch64")]
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let (x, y): ([float64x2_t; 4], [float64x2_t; 4]) = (cast($a), cast($b));
            let r: [f64; 8] = cast([$neon(x[0], y[0]), $neon(x[1], y[1]), $neon(x[2], y[2]), $neon(x[3], y[3])]);
            cast(fix2(r, pd($a), pd($b)))
        }
        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx"), target_arch = "aarch64")))]
        {
            let (a, b) = (pd($a), pd($b));
            cast(fix2(lanes!(f64; 8; |i| { let ($x, $y) = (a[i], b[i]); $op }), a, b))
        }
    }};
}

#[inline(always)]
pub fn _mm512_add_pd(a: __m512d, b: __m512d) -> __m512d {
    arith2!(a, b, _mm256_add_pd, vaddq_f64, |x, y| x + y)
}
#[inline(always)]
pub fn _mm512_sub_pd(a: __m512d, b: __m512d) -> __m512d {
    arith2!(a, b, _mm256_sub_pd, vsubq_f64, |x, y| x - y)
}
#[inline(always)]
pub fn _mm512_mul_pd(a: __m512d, b: __m512d) -> __m512d {
    arith2!(a, b, _mm256_mul_pd, vmulq_f64, |x, y| x * y)
}

/// The fused forms. NEG_PRODUCT negates a * b, NEG_ADDEND negates c (both exact), then one rounding: fmadd is
/// (false, false), fmsub (false, true), fnmadd (true, false). On aarch64 FMLA and FMLS compute c + a * b and c - a * b,
/// so fmsub is FMLA with -c (terms that cancel then give +0, and each zero has the sign that x86 gives it).
#[inline(always)]
fn fused<const NEG_PRODUCT: bool, const NEG_ADDEND: bool>(a: __m512d, b: __m512d, c: __m512d) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "fma"))]
    // SAFETY: this path is compiled only when the build has FMA, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let (x, y, z): ([__m256d; 2], [__m256d; 2], [__m256d; 2]) = (cast(a), cast(b), cast(c));
        if NEG_PRODUCT {
            cast([_mm256_fnmadd_pd(x[0], y[0], z[0]), _mm256_fnmadd_pd(x[1], y[1], z[1])])
        } else if NEG_ADDEND {
            cast([_mm256_fmsub_pd(x[0], y[0], z[0]), _mm256_fmsub_pd(x[1], y[1], z[1])])
        } else {
            cast([_mm256_fmadd_pd(x[0], y[0], z[0]), _mm256_fmadd_pd(x[1], y[1], z[1])])
        }
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let (x, y, z): ([float64x2_t; 4], [float64x2_t; 4], [float64x2_t; 4]) = (cast(a), cast(b), cast(c));
        let mut r = z;
        let mut i = 0;
        while i < 4 {
            r[i] = if NEG_PRODUCT {
                vfmsq_f64(z[i], x[i], y[i])
            } else if NEG_ADDEND {
                vfmaq_f64(vnegq_f64(z[i]), x[i], y[i])
            } else {
                vfmaq_f64(z[i], x[i], y[i])
            };
            i += 1;
        }
        cast(fix3(cast(r), pd(a), pd(b), pd(c)))
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "fma"), target_arch = "aarch64")))]
    {
        let (x, y, z) = (pd(a), pd(b), pd(c));
        let r = lanes!(f64; 8; |i| {
            let p = if NEG_PRODUCT { -x[i] } else { x[i] };
            p.mul_add(y[i], if NEG_ADDEND { -z[i] } else { z[i] })
        });
        cast(fix3(r, x, y, z))
    }
}
/// a * b + c with one rounding.
#[inline(always)]
pub fn _mm512_fmadd_pd(a: __m512d, b: __m512d, c: __m512d) -> __m512d {
    fused::<false, false>(a, b, c)
}
/// a * b - c with one rounding.
#[inline(always)]
pub fn _mm512_fmsub_pd(a: __m512d, b: __m512d, c: __m512d) -> __m512d {
    fused::<false, true>(a, b, c)
}
/// -(a * b) + c with one rounding.
#[inline(always)]
pub fn _mm512_fnmadd_pd(a: __m512d, b: __m512d, c: __m512d) -> __m512d {
    fused::<true, false>(a, b, c)
}
#[inline(always)]
pub fn _mm512_mask_add_pd(src: __m512d, k: __mmask8, a: __m512d, b: __m512d) -> __m512d {
    select(k, _mm512_add_pd(a, b), src)
}
#[inline(always)]
pub fn _mm512_mask_sub_pd(src: __m512d, k: __mmask8, a: __m512d, b: __m512d) -> __m512d {
    select(k, _mm512_sub_pd(a, b), src)
}
#[inline(always)]
pub fn _mm512_maskz_mov_pd(k: __mmask8, a: __m512d) -> __m512d {
    select(k, a, _mm512_setzero_pd())
}
#[inline(always)]
pub fn _mm512_set1_pd(a: f64) -> __m512d {
    cast([a; 8])
}
#[inline(always)]
pub fn _mm512_setzero_pd() -> __m512d {
    cast([0u64; 8])
}

/// VRNDSCALEPD: rounds each lane to a multiple of 2^-M, M = IMM8[7:4], in the rounding mode IMM8[1:0]
/// (0 nearest even, 1 down, 2 up, 3 toward zero), or MXCSR's mode (nearest even by default) when IMM8[2] is set.
/// IMM8[3] only suppresses the precision exception. The result is exact: |a| >= 2^(52 - M) is already such a
/// multiple (or infinite) and is returned as it is; a NaN comes back quieted. With M = 0, AVX's VROUNDPD and
/// NEON's FRINT give the same bits.
#[inline(always)]
pub fn _mm512_roundscale_pd<const IMM8: i32>(a: __m512d) -> __m512d {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let mode = if IMM8 & 4 != 0 { 0 } else { IMM8 & 3 };
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    if IMM8 >> 4 == 0 {
        use core::arch::x86_64::*;
        let x: [__m256d; 2] = cast(a);
        // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
        return unsafe {
            match mode {
                0 => cast([_mm256_round_pd::<0x08>(x[0]), _mm256_round_pd::<0x08>(x[1])]),
                1 => cast([_mm256_round_pd::<0x09>(x[0]), _mm256_round_pd::<0x09>(x[1])]),
                2 => cast([_mm256_round_pd::<0x0a>(x[0]), _mm256_round_pd::<0x0a>(x[1])]),
                _ => cast([_mm256_round_pd::<0x0b>(x[0]), _mm256_round_pd::<0x0b>(x[1])]),
            }
        };
    }
    #[cfg(target_arch = "aarch64")]
    if IMM8 >> 4 == 0 {
        let x: [float64x2_t; 4] = cast(a);
        let mut r = x;
        let mut i = 0;
        while i < 4 {
            // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
            r[i] = unsafe {
                match mode {
                    0 => vrndnq_f64(x[i]),
                    1 => vrndmq_f64(x[i]),
                    2 => vrndpq_f64(x[i]),
                    _ => vrndq_f64(x[i]),
                }
            };
            i += 1;
        }
        let (r, x): ([f64; 8], [f64; 8]) = (cast(r), pd(a));
        return cast(if any_nan(r) {
            lanes!(f64; 8; |i| if x[i].is_nan() { quiet(x[i]) } else { r[i] })
        } else {
            r
        });
    }
    let m = (IMM8 >> 4 & 15) as u64;
    let up = f64::from_bits((1023 + m) << 52);
    let down = f64::from_bits((1023 - m) << 52);
    let lim = f64::from_bits((1023 + 52 - m) << 52);
    let a = pd(a);
    cast(lanes!(f64; 8; |i| {
        let x = a[i];
        if x.is_nan() {
            quiet(x)
        } else if x.abs() >= lim {
            x
        } else {
            let y = x * up;
            let r = match mode { 0 => rne(y), 1 => floor(y), 2 => ceil(y), _ => trunc(y) };
            r * down
        }
    }))
}

/// 2^51 + 2^52: adding it to |x| < 2^51 gives a double in [2^52, 2^53], where each integer has the next bit
/// pattern, so a 64-bit subtraction of the two patterns yields round-to-nearest-even of x as an integer.
const MAGIC: f64 = 6755399441055744.0;
const TWO51: f64 = 2251799813685248.0;

/// VCVTPD2QQ in MXCSR's default mode: round to nearest even; NaN and out-of-range give 0x8000000000000000.
#[inline(always)]
pub fn _mm512_cvtpd_epi64(a: __m512d) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let x: [__m256d; 2] = cast(a);
        let (lim, sign, magic) = (_mm256_set1_pd(TWO51), _mm256_set1_pd(-0.0), _mm256_set1_pd(MAGIC));
        let ok = _mm256_movemask_pd(_mm256_cmp_pd::<_CMP_LT_OQ>(_mm256_andnot_pd(sign, x[0]), lim))
            & _mm256_movemask_pd(_mm256_cmp_pd::<_CMP_LT_OQ>(_mm256_andnot_pd(sign, x[1]), lim));
        if ok == 15 {
            let m = _mm256_castpd_si256(magic);
            return cast([
                _mm256_sub_epi64(_mm256_castpd_si256(_mm256_add_pd(x[0], magic)), m),
                _mm256_sub_epi64(_mm256_castpd_si256(_mm256_add_pd(x[1], magic)), m),
            ]);
        }
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let x: [float64x2_t; 4] = cast(a);
        let (lim, min) = (vdupq_n_f64(9223372036854775808.0), vdupq_n_s64(i64::MIN));
        let mut r: [int64x2_t; 4] = [min; 4];
        let mut i = 0;
        while i < 4 {
            // FCVTNS saturates; x86 gives the minimum for NaN and for anything out of range.
            r[i] = vbslq_s64(vcaltq_f64(x[i], lim), vcvtnq_s64_f64(x[i]), min);
            i += 1;
        }
        cast(r)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let a = pd(a);
        cast(lanes!(i64; 8; |i| {
            let r = rne(a[i]);
            if (-9223372036854775808.0..9223372036854775808.0).contains(&r) { r as i64 } else { i64::MIN }
        }))
    }
}
/// VCVTPD2UQQ in MXCSR's default mode: round to nearest even; NaN and out-of-range (including negative results)
/// give all ones.
#[inline(always)]
pub fn _mm512_cvtpd_epu64(a: __m512d) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let x: [__m256d; 2] = cast(a);
        let (lim, zero, magic) = (_mm256_set1_pd(TWO51), _mm256_setzero_pd(), _mm256_set1_pd(MAGIC));
        let in0 =
            _mm256_and_pd(_mm256_cmp_pd::<_CMP_GE_OQ>(x[0], zero), _mm256_cmp_pd::<_CMP_LT_OQ>(x[0], lim));
        let in1 =
            _mm256_and_pd(_mm256_cmp_pd::<_CMP_GE_OQ>(x[1], zero), _mm256_cmp_pd::<_CMP_LT_OQ>(x[1], lim));
        if _mm256_movemask_pd(in0) & _mm256_movemask_pd(in1) == 15 {
            let m = _mm256_castpd_si256(magic);
            return cast([
                _mm256_sub_epi64(_mm256_castpd_si256(_mm256_add_pd(x[0], magic)), m),
                _mm256_sub_epi64(_mm256_castpd_si256(_mm256_add_pd(x[1], magic)), m),
            ]);
        }
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let x: [float64x2_t; 4] = cast(a);
        let (lo, hi, ones) = (vdupq_n_f64(-0.5), vdupq_n_f64(18446744073709551616.0), vdupq_n_u64(u64::MAX));
        let mut r: [uint64x2_t; 4] = [ones; 4];
        let mut i = 0;
        while i < 4 {
            // In range exactly when the rounded value is at least 0 (x >= -0.5) and below 2^64; FCVTNU saturates instead.
            let ok = vandq_u64(vcgeq_f64(x[i], lo), vcltq_f64(x[i], hi));
            r[i] = vbslq_u64(ok, vcvtnq_u64_f64(x[i]), ones);
            i += 1;
        }
        cast(r)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let a = pd(a);
        cast(lanes!(u64; 8; |i| {
            let r = rne(a[i]);
            if (0.0..18446744073709551616.0).contains(&r) { r as u64 } else { u64::MAX }
        }))
    }
}
/// Eight signed 32-bit integers to doubles (exact).
#[inline(always)]
pub fn _mm512_cvtepi32_pd(a: __m256i) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let h: [__m128i; 2] = cast(a);
        cast([_mm256_cvtepi32_pd(h[0]), _mm256_cvtepi32_pd(h[1])])
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let h: [int32x4_t; 2] = cast(a);
        cast([
            vcvtq_f64_s64(vmovl_s32(vget_low_s32(h[0]))),
            vcvtq_f64_s64(vmovl_high_s32(h[0])),
            vcvtq_f64_s64(vmovl_s32(vget_low_s32(h[1]))),
            vcvtq_f64_s64(vmovl_high_s32(h[1])),
        ])
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx"), target_arch = "aarch64")))]
    {
        let a: [i32; 8] = cast(a);
        cast(lanes!(f64; 8; |i| a[i] as f64))
    }
}
/// Eight unsigned 32-bit integers to doubles (exact). On AVX2, each widened integer is ORed into the significand of
/// 2^52 and 2^52 is subtracted.
#[inline(always)]
pub fn _mm512_cvtepu32_pd(a: __m256i) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        use core::arch::x86_64::*;
        let h: [__m128i; 2] = cast(a);
        let (e, two52) = (_mm256_set1_epi64x(0x4330_0000_0000_0000), _mm256_set1_pd(4503599627370496.0));
        cast([
            _mm256_sub_pd(_mm256_castsi256_pd(_mm256_or_si256(_mm256_cvtepu32_epi64(h[0]), e)), two52),
            _mm256_sub_pd(_mm256_castsi256_pd(_mm256_or_si256(_mm256_cvtepu32_epi64(h[1]), e)), two52),
        ])
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let h: [uint32x4_t; 2] = cast(a);
        cast([
            vcvtq_f64_u64(vmovl_u32(vget_low_u32(h[0]))),
            vcvtq_f64_u64(vmovl_high_u32(h[0])),
            vcvtq_f64_u64(vmovl_u32(vget_low_u32(h[1]))),
            vcvtq_f64_u64(vmovl_high_u32(h[1])),
        ])
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
    {
        let a: [u32; 8] = cast(a);
        cast(lanes!(f64; 8; |i| a[i] as f64))
    }
}

/// 128-bit blocks: the low two from a, chosen by MASK[1:0] and MASK[3:2]; the high two from b, by MASK[5:4] and MASK[7:6].
#[inline(always)]
pub fn _mm512_shuffle_f64x2<const MASK: i32>(a: __m512d, b: __m512d) -> __m512d {
    const { assert!(MASK >= 0 && MASK <= 255) };
    let (a, b) = (bits(a), bits(b));
    cast(lanes!(u64; 8; |i| {
        let blk = (MASK >> (2 * (i / 2)) & 3) as usize;
        if i < 4 { a[2 * blk + i % 2] } else { b[2 * blk + i % 2] }
    }))
}
/// Within each 128-bit block: the low lane of a, then the low lane of b.
#[inline(always)]
pub fn _mm512_unpacklo_pd(a: __m512d, b: __m512d) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
    unsafe {
        let (x, y): ([__m256d; 2], [__m256d; 2]) = (cast(a), cast(b));
        cast([
            core::arch::x86_64::_mm256_unpacklo_pd(x[0], y[0]),
            core::arch::x86_64::_mm256_unpacklo_pd(x[1], y[1]),
        ])
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx")))]
    {
        let (a, b) = (bits(a), bits(b));
        cast(lanes!(u64; 8; |i| if i.is_multiple_of(2) { a[i] } else { b[i - 1] }))
    }
}
/// Within each 128-bit block: the high lane of a, then the high lane of b.
#[inline(always)]
pub fn _mm512_unpackhi_pd(a: __m512d, b: __m512d) -> __m512d {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
    unsafe {
        let (x, y): ([__m256d; 2], [__m256d; 2]) = (cast(a), cast(b));
        cast([
            core::arch::x86_64::_mm256_unpackhi_pd(x[0], y[0]),
            core::arch::x86_64::_mm256_unpackhi_pd(x[1], y[1]),
        ])
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx")))]
    {
        let (a, b) = (bits(a), bits(b));
        cast(lanes!(u64; 8; |i| if i.is_multiple_of(2) { a[i + 1] } else { b[i] }))
    }
}
