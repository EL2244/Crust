//! Bitwise logic, ternary logic, shifts and rotates, byte shifts within 128-bit lanes, bit deposit and extract,
//! and the test and sign-bit masks.
//!
//! Nothing here relies on the inliner beyond #[inline(always)]: no closures, iterators or helper calls (see lanes! in
//! the parent module). The hot operations are spelled out with AVX2 on x86_64 builds that have it (two 256-bit halves) and with
//! NEON on aarch64 (four 128-bit quarters); other builds use plain loops, but for x86_64's sign-bit gathers.
//!
//! Timing: without BMI2, _pdep_u64 and _pext_u64 loop over the set bits of the mask and branch on bits of a.
//! The plain test masks branch on each lane, and without AVX2 a shift by a run-time count can branch on it.
#![allow(unused_imports, unused_variables, unused_macros, dead_code)]
use super::*;
#[cfg(target_arch = "aarch64")]
use core::arch::aarch64 as N;
#[cfg(target_arch = "x86_64")]
use core::arch::x86_64 as X;

/// Picks the AVX2 expression on x86_64 builds with AVX2, the NEON expression on aarch64, and the plain one elsewhere.
/// Only the chosen expression is compiled, so the others may name intrinsics that this target lacks.
macro_rules! pick {
    (avx2: $x:expr, neon: $n:expr, soft: $s:expr $(,)?) => {{
        let r;
        // Some callers' expressions call only safe helpers, so the unsafe block is unneeded for them.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        #[allow(unused_unsafe)]
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions;
        // the callers' expressions call only intrinsics that take no pointers, and this crate's safe helpers.
        { r = unsafe { $x }; }
        #[cfg(target_arch = "aarch64")]
        #[allow(unused_unsafe)]
        // SAFETY: this path is compiled only for aarch64, where NEON is available (see the crate root); the callers'
        // expressions call only intrinsics that take no pointers, and this crate's safe helpers.
        { r = unsafe { $n }; }
        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
        { r = $s; }
        r
    }};
}

/// The bitwise operations that ternary logic is built from, on a plain 64-bit lane and on one SIMD register.
trait Bits: Copy {
    fn and(self, o: Self) -> Self;
    fn or(self, o: Self) -> Self;
    fn xor(self, o: Self) -> Self;
    /// self & !o
    fn andn(self, o: Self) -> Self;
    fn ones() -> Self;
    fn zero() -> Self;
    #[inline(always)]
    fn not(self) -> Self {
        self.xor(Self::ones())
    }
}
impl Bits for u64 {
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        self & o
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        self | o
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        self ^ o
    }
    #[inline(always)]
    fn andn(self, o: Self) -> Self {
        self & !o
    }
    #[inline(always)]
    fn ones() -> Self {
        !0
    }
    #[inline(always)]
    fn zero() -> Self {
        0
    }
    #[inline(always)]
    fn not(self) -> Self {
        !self
    }
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
impl Bits for X::__m256i {
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_and_si256(self, o) }
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_or_si256(self, o) }
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_xor_si256(self, o) }
    }
    #[inline(always)]
    fn andn(self, o: Self) -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_andnot_si256(o, self) }
    }
    #[inline(always)]
    fn ones() -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_set1_epi64x(-1) }
    }
    #[inline(always)]
    fn zero() -> Self {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { X::_mm256_setzero_si256() }
    }
}
#[cfg(target_arch = "x86_64")]
impl Bits for X::__m128i {
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_and_si128(self, o) }
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_or_si128(self, o) }
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_xor_si128(self, o) }
    }
    #[inline(always)]
    fn andn(self, o: Self) -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_andnot_si128(o, self) }
    }
    #[inline(always)]
    fn ones() -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_set1_epi64x(-1) }
    }
    #[inline(always)]
    fn zero() -> Self {
        // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
        unsafe { X::_mm_setzero_si128() }
    }
}
#[cfg(target_arch = "aarch64")]
impl Bits for N::uint64x2_t {
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::vandq_u64(self, o) }
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::vorrq_u64(self, o) }
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::veorq_u64(self, o) }
    }
    #[inline(always)]
    fn andn(self, o: Self) -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::vbicq_u64(self, o) }
    }
    #[inline(always)]
    fn ones() -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::vdupq_n_u64(!0) }
    }
    #[inline(always)]
    fn zero() -> Self {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { N::vdupq_n_u64(0) }
    }
}

/// One two-input Boolean function of (b, c), given by its truth table t (bit (b << 1) | c of t is the value).
#[inline(always)]
fn f2<T: Bits>(t: i32, b: T, c: T) -> T {
    match t & 15 {
        0x0 => T::zero(),
        0x1 => b.or(c).not(),
        0x2 => c.andn(b),
        0x3 => b.not(),
        0x4 => b.andn(c),
        0x5 => c.not(),
        0x6 => b.xor(c),
        0x7 => b.and(c).not(),
        0x8 => b.and(c),
        0x9 => b.xor(c).not(),
        0xa => c,
        0xb => c.or(b.not()),
        0xc => b,
        0xd => b.or(c.not()),
        0xe => b.or(c),
        _ => T::ones(),
    }
}
/// VPTERNLOGQ: bit j of the result is bit ((a_j << 2) | (b_j << 1) | c_j) of imm. Split on a (Shannon expansion): the
/// low nibble of imm is the function f0 of (b, c) where a is 0, the high nibble f1 where a is 1. imm is a constant, so
/// the branches fold away; the common cases need one or two operations (0x96 is a ^ b ^ c, 0xd2 is a ^ (c & !b),
/// 0x78 is a ^ (b & c)), and the general case f0 ^ (a & (f0 ^ f1)) takes up to seven (0x71, for one).
#[inline(always)]
fn tern<const IMM: i32, T: Bits>(a: T, b: T, c: T) -> T {
    let (lo, hi) = (IMM & 15, (IMM >> 4) & 15);
    if lo == hi {
        f2(lo, b, c)
    } else if lo == hi ^ 15 {
        a.xor(f2(lo, b, c))
    } else if lo == 0 {
        a.and(f2(hi, b, c))
    } else if hi == 0 {
        f2(lo, b, c).andn(a)
    } else if hi == 15 {
        a.or(f2(lo, b, c))
    } else if lo == 15 {
        f2(hi, b, c).or(a.not())
    } else {
        let f0 = f2(lo, b, c);
        f0.xor(a.and(f0.xor(f2(hi, b, c))))
    }
}

// ---- masks of eight 64-bit lanes: lane i is all ones when bit i of k is set ----
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn kexpand64(k: __mmask8) -> [X::__m256i; 2] {
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    unsafe {
        let (w0, w1) = (X::_mm256_setr_epi64x(1, 2, 4, 8), X::_mm256_setr_epi64x(16, 32, 64, 128));
        let kk = X::_mm256_set1_epi64x(k as i64);
        [
            X::_mm256_cmpeq_epi64(X::_mm256_and_si256(kk, w0), w0),
            X::_mm256_cmpeq_epi64(X::_mm256_and_si256(kk, w1), w1),
        ]
    }
}
#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn kexpand64(k: __mmask8) -> [N::uint64x2_t; 4] {
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    unsafe {
        let (kk, w): (N::uint64x2_t, [N::uint64x2_t; 4]) =
            (N::vdupq_n_u64(k as u64), cast([1u64, 2, 4, 8, 16, 32, 64, 128]));
        [N::vtstq_u64(kk, w[0]), N::vtstq_u64(kk, w[1]), N::vtstq_u64(kk, w[2]), N::vtstq_u64(kk, w[3])]
    }
}
#[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
#[inline(always)]
fn kexpand64(k: __mmask8) -> [u64; 8] {
    lanes!(u64; 8; |i| 0u64.wrapping_sub((k as u64 >> i) & 1))
}

/// Lane i of the result is x's where bit i of k is set and src's elsewhere (src all zero for the maskz forms).
#[inline(always)]
fn select64(k: __mmask8, x: __m512i, src: __m512i) -> __m512i {
    let m = kexpand64(k);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let (x, s): ([X::__m256i; 2], [X::__m256i; 2]) = (cast(x), cast(src));
    #[cfg(target_arch = "aarch64")]
    let (x, s): ([N::uint64x2_t; 4], [N::uint64x2_t; 4]) = (cast(x), cast(src));
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
    let (x, s): ([u64; 8], [u64; 8]) = (cast(x), cast(src));
    let mut r = x;
    let mut i = 0;
    while i < m.len() {
        r[i] = x[i].and(m[i]).or(s[i].andn(m[i]));
        i += 1;
    }
    cast(r)
}
#[inline(always)]
fn zeroes512() -> __m512i {
    cast([0u64; 8])
}

// ---- plain logic ----
#[inline(always)]
pub fn _mm256_xor_si256(a: __m256i, b: __m256i) -> __m256i {
    pick!(
        avx2: X::_mm256_xor_si256(a, b),
        neon: { let (a, b): ([N::uint64x2_t; 2], [N::uint64x2_t; 2]) = (cast(a), cast(b)); cast([N::veorq_u64(a[0], b[0]), N::veorq_u64(a[1], b[1])]) },
        soft: lanes!(u64; 4; a, b => |x, y| x ^ y),
    )
}
#[inline(always)]
pub fn _mm_xor_si128(a: __m128i, b: __m128i) -> __m128i {
    pick!(
        avx2: X::_mm_xor_si128(a, b),
        neon: cast(N::veorq_u64(cast(a), cast(b))),
        soft: lanes!(u64; 2; a, b => |x, y| x ^ y),
    )
}
#[inline(always)]
pub fn _mm512_and_si512(a: __m512i, b: __m512i) -> __m512i {
    pick!(avx2: h2!(X::_mm256_and_si256, a, b), neon: q2!(N::uint64x2_t, N::vandq_u64, a, b), soft: lanes!(u64; 8; a, b => |x, y| x & y))
}
/// (!a) & b, as VPANDNQ.
#[inline(always)]
pub fn _mm512_andnot_si512(a: __m512i, b: __m512i) -> __m512i {
    pick!(avx2: h2!(X::_mm256_andnot_si256, a, b), neon: q2!(N::uint64x2_t, N::vbicq_u64, b, a), soft: lanes!(u64; 8; a, b => |x, y| !x & y))
}
#[inline(always)]
pub fn _mm512_or_si512(a: __m512i, b: __m512i) -> __m512i {
    pick!(avx2: h2!(X::_mm256_or_si256, a, b), neon: q2!(N::uint64x2_t, N::vorrq_u64, a, b), soft: lanes!(u64; 8; a, b => |x, y| x | y))
}
#[inline(always)]
pub fn _mm512_xor_si512(a: __m512i, b: __m512i) -> __m512i {
    pick!(avx2: h2!(X::_mm256_xor_si256, a, b), neon: q2!(N::uint64x2_t, N::veorq_u64, a, b), soft: lanes!(u64; 8; a, b => |x, y| x ^ y))
}
#[inline(always)]
pub fn _mm512_maskz_and_epi64(k: __mmask8, a: __m512i, b: __m512i) -> __m512i {
    select64(k, _mm512_and_si512(a, b), zeroes512())
}
#[inline(always)]
pub fn _mm512_maskz_xor_epi64(k: __mmask8, a: __m512i, b: __m512i) -> __m512i {
    select64(k, _mm512_xor_si512(a, b), zeroes512())
}
/// Lanes whose bit of k is clear keep src (used by extra.rs).
#[inline(always)]
pub(crate) fn mask_xor64(src: __m512i, k: __mmask8, a: __m512i, b: __m512i) -> __m512i {
    select64(k, _mm512_xor_si512(a, b), src)
}

// ---- ternary logic ----
#[inline(always)]
pub fn _mm_ternarylogic_epi64<const IMM8: i32>(a: __m128i, b: __m128i, c: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    pick!(
        avx2: tern::<IMM8, X::__m128i>(a, b, c),
        neon: cast(tern::<IMM8, N::uint64x2_t>(cast(a), cast(b), cast(c))),
        soft: lanes!(u64; 2; a, b, c => |x, y, z| tern::<IMM8, u64>(x, y, z)),
    )
}
#[inline(always)]
pub fn _mm256_ternarylogic_epi64<const IMM8: i32>(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    pick!(
        avx2: tern::<IMM8, X::__m256i>(a, b, c),
        neon: {
            let (a, b, c): ([N::uint64x2_t; 2], [N::uint64x2_t; 2], [N::uint64x2_t; 2]) = (cast(a), cast(b), cast(c));
            cast([tern::<IMM8, N::uint64x2_t>(a[0], b[0], c[0]), tern::<IMM8, N::uint64x2_t>(a[1], b[1], c[1])])
        },
        soft: lanes!(u64; 4; a, b, c => |x, y, z| tern::<IMM8, u64>(x, y, z)),
    )
}
#[inline(always)]
pub fn _mm512_ternarylogic_epi64<const IMM8: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    pick!(
        avx2: h3!(tern::<IMM8, X::__m256i>, a, b, c),
        neon: {
            let (a, b, c): ([N::uint64x2_t; 4], [N::uint64x2_t; 4], [N::uint64x2_t; 4]) = (cast(a), cast(b), cast(c));
            cast([tern::<IMM8, N::uint64x2_t>(a[0], b[0], c[0]), tern::<IMM8, N::uint64x2_t>(a[1], b[1], c[1]),
                  tern::<IMM8, N::uint64x2_t>(a[2], b[2], c[2]), tern::<IMM8, N::uint64x2_t>(a[3], b[3], c[3])])
        },
        soft: lanes!(u64; 8; a, b, c => |x, y, z| tern::<IMM8, u64>(x, y, z)),
    )
}

/// Replaces each register of a vector viewed as the array type t (two AVX2 halves, four NEON quarters, ...) by the
/// expression e of that register, named h.
macro_rules! each {
    ($t:ty, $a:expr, |$h:ident| $e:expr) => {{ let mut v: $t = cast($a); let mut i = 0usize; while i < v.len() { let $h = v[i]; v[i] = $e; i += 1; } cast(v) }};
}

/// Shifts of one AVX2 register by a count n that is a constant at the call site (so the count register folds into the
/// immediate form). The hardware takes the whole 64-bit count: logical shifts give 0 from the lane width on, 32-bit
/// arithmetic shifts fill with the sign.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod av {
    use core::arch::x86_64::*;
    #[inline(always)]
    pub fn cnt(n: u64) -> __m128i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm_cvtsi64_si128(n as i64) }
    }
    #[inline(always)]
    pub fn sll64(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_sll_epi64(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn srl64(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_srl_epi64(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn sll32(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_sll_epi32(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn srl32(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_srl_epi32(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn sra32(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_sra_epi32(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn sll16(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_sll_epi16(h, cnt(n)) }
    }
    #[inline(always)]
    pub fn srl16(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe { _mm256_srl_epi16(h, cnt(n)) }
    }
    /// AVX2 has no 64-bit arithmetic shift: the logical shift, with the sign mask shifted into the vacated bits.
    #[inline(always)]
    pub fn sra64(h: __m256i, n: u64) -> __m256i {
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let sign = _mm256_cmpgt_epi64(_mm256_setzero_si256(), h);
            if n >= 63 {
                sign
            } else if n == 0 {
                h
            } else {
                _mm256_or_si256(srl64(h, n), sll64(sign, 64 - n))
            }
        }
    }
    /// Rotate left by n mod 64.
    #[inline(always)]
    pub fn rol64(h: __m256i, n: u64) -> __m256i {
        let n = n & 63;
        if n == 0 {
            h
        } else {
            // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
            unsafe { _mm256_or_si256(sll64(h, n), srl64(h, 64 - n)) }
        }
    }
    #[inline(always)]
    pub fn rol64x(h: __m128i, n: u64) -> __m128i {
        let n = n & 63;
        if n == 0 {
            h
        } else {
            // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
            unsafe { _mm_or_si128(_mm_sll_epi64(h, cnt(n)), _mm_srl_epi64(h, cnt(64 - n))) }
        }
    }
}

/// The same shifts of one NEON register. USHL and SSHL shift left by a signed count and right by a negative one;
/// counts are clamped to the lane width, where they give 0 or the sign.
#[cfg(target_arch = "aarch64")]
mod ne {
    use core::arch::aarch64::*;
    #[inline(always)]
    fn c64(n: u64) -> i64 {
        if n > 64 { 64 } else { n as i64 }
    }
    #[inline(always)]
    fn c32(n: u64) -> i32 {
        if n > 32 { 32 } else { n as i32 }
    }
    #[inline(always)]
    fn c16(n: u64) -> i16 {
        if n > 16 { 16 } else { n as i16 }
    }
    #[inline(always)]
    pub fn sll64(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vshlq_u64(q, vdupq_n_s64(c64(n))) }
    }
    #[inline(always)]
    pub fn srl64(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vshlq_u64(q, vdupq_n_s64(-c64(n))) }
    }
    #[inline(always)]
    pub fn sra64(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_s64(vshlq_s64(vreinterpretq_s64_u64(q), vdupq_n_s64(-c64(n)))) }
    }
    #[inline(always)]
    pub fn sll32(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_u32(vshlq_u32(vreinterpretq_u32_u64(q), vdupq_n_s32(c32(n)))) }
    }
    #[inline(always)]
    pub fn srl32(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_u32(vshlq_u32(vreinterpretq_u32_u64(q), vdupq_n_s32(-c32(n)))) }
    }
    #[inline(always)]
    pub fn sra32(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_s32(vshlq_s32(vreinterpretq_s32_u64(q), vdupq_n_s32(-c32(n)))) }
    }
    #[inline(always)]
    pub fn sll16(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_u16(vshlq_u16(vreinterpretq_u16_u64(q), vdupq_n_s16(c16(n)))) }
    }
    #[inline(always)]
    pub fn srl16(q: uint64x2_t, n: u64) -> uint64x2_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe { vreinterpretq_u64_u16(vshlq_u16(vreinterpretq_u16_u64(q), vdupq_n_s16(-c16(n)))) }
    }
    /// Rotate left by n mod 64.
    #[inline(always)]
    pub fn rol64(q: uint64x2_t, n: u64) -> uint64x2_t {
        let n = n & 63;
        if n == 0 {
            q
        } else {
            // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
            unsafe { vorrq_u64(sll64(q, n), srl64(q, 64 - n)) }
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
type H2 = [X::__m256i; 2];
#[cfg(target_arch = "aarch64")]
type Q1 = N::uint64x2_t;
#[cfg(target_arch = "aarch64")]
type Q4 = [N::uint64x2_t; 4];

// ---- shifts by an immediate: logical shifts give 0 once the count reaches the lane width, arithmetic ones fill with the sign ----
#[inline(always)]
pub fn _mm256_slli_epi32<const IMM8: i32>(a: __m256i) -> __m256i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = IMM8 as u32 as u64;
    pick!(avx2: av::sll32(a, n), neon: each!([Q1; 2], a, |q| ne::sll32(q, n)), soft: lanes!(u32; 8; a => |x| if n >= 32 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm256_slli_epi64<const IMM8: i32>(a: __m256i) -> __m256i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = IMM8 as u32 as u64;
    pick!(avx2: av::sll64(a, n), neon: each!([Q1; 2], a, |q| ne::sll64(q, n)), soft: lanes!(u64; 4; a => |x| if n >= 64 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm256_srli_epi64<const IMM8: i32>(a: __m256i) -> __m256i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = IMM8 as u32 as u64;
    pick!(avx2: av::srl64(a, n), neon: each!([Q1; 2], a, |q| ne::srl64(q, n)), soft: lanes!(u64; 4; a => |x| if n >= 64 { 0 } else { x >> n }))
}
#[inline(always)]
pub fn _mm256_srai_epi32<const IMM8: i32>(a: __m256i) -> __m256i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = IMM8 as u32 as u64;
    pick!(avx2: av::sra32(a, n), neon: each!([Q1; 2], a, |q| ne::sra32(q, n)), soft: lanes!(i32; 8; a => |x| x >> if n > 31 { 31 } else { n }))
}

#[inline(always)]
pub fn _mm512_slli_epi16<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::sll16(h, n)), neon: each!(Q4, a, |q| ne::sll16(q, n)), soft: lanes!(u16; 32; a => |x| if n >= 16 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm512_slli_epi32<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::sll32(h, n)), neon: each!(Q4, a, |q| ne::sll32(q, n)), soft: lanes!(u32; 16; a => |x| if n >= 32 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm512_slli_epi64<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::sll64(h, n)), neon: each!(Q4, a, |q| ne::sll64(q, n)), soft: lanes!(u64; 8; a => |x| if n >= 64 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm512_srli_epi16<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::srl16(h, n)), neon: each!(Q4, a, |q| ne::srl16(q, n)), soft: lanes!(u16; 32; a => |x| if n >= 16 { 0 } else { x >> n }))
}
#[inline(always)]
pub fn _mm512_srli_epi32<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::srl32(h, n)), neon: each!(Q4, a, |q| ne::srl32(q, n)), soft: lanes!(u32; 16; a => |x| if n >= 32 { 0 } else { x >> n }))
}
#[inline(always)]
pub fn _mm512_srli_epi64<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::srl64(h, n)), neon: each!(Q4, a, |q| ne::srl64(q, n)), soft: lanes!(u64; 8; a => |x| if n >= 64 { 0 } else { x >> n }))
}
#[inline(always)]
pub fn _mm512_srai_epi32<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::sra32(h, n)), neon: each!(Q4, a, |q| ne::sra32(q, n)), soft: lanes!(i32; 16; a => |x| x >> if n > 31 { 31 } else { n }))
}
#[inline(always)]
pub fn _mm512_srai_epi64<const IMM8: u32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    let n = IMM8 as u64;
    pick!(avx2: each!(H2, a, |h| av::sra64(h, n)), neon: each!(Q4, a, |q| ne::sra64(q, n)), soft: lanes!(i64; 8; a => |x| x >> if n > 63 { 63 } else { n }))
}
#[inline(always)]
pub fn _mm512_mask_srli_epi64<const IMM8: u32>(src: __m512i, k: __mmask8, a: __m512i) -> __m512i {
    const { assert!(IMM8 <= 255) };
    select64(k, _mm512_srli_epi64::<IMM8>(a), src)
}

/// Replaces each pair of registers of two vectors viewed as the array type t by the expression e of the pair (x, y).
macro_rules! each2 {
    ($t:ty, $a:expr, $b:expr, |$x:ident, $y:ident| $e:expr) => {{ let mut v: $t = cast($a); let w: $t = cast($b); let mut i = 0usize; while i < v.len() { let ($x, $y) = (v[i], w[i]); v[i] = $e; i += 1; } cast(v) }};
}

// ---- shifts by the low 64 bits of a vector: 0 once the count reaches the lane width ----
#[inline(always)]
pub fn _mm512_sll_epi64(a: __m512i, count: __m128i) -> __m512i {
    let n = cast::<__m128i, [u64; 2]>(count)[0];
    pick!(avx2: each!(H2, a, |h| X::_mm256_sll_epi64(h, count)), neon: each!(Q4, a, |q| ne::sll64(q, n)), soft: lanes!(u64; 8; a => |x| if n >= 64 { 0 } else { x << n }))
}
#[inline(always)]
pub fn _mm512_srl_epi64(a: __m512i, count: __m128i) -> __m512i {
    let n = cast::<__m128i, [u64; 2]>(count)[0];
    pick!(avx2: each!(H2, a, |h| X::_mm256_srl_epi64(h, count)), neon: each!(Q4, a, |q| ne::srl64(q, n)), soft: lanes!(u64; 8; a => |x| if n >= 64 { 0 } else { x >> n }))
}
#[inline(always)]
pub fn _mm512_srl_epi16(a: __m512i, count: __m128i) -> __m512i {
    let n = cast::<__m128i, [u64; 2]>(count)[0];
    pick!(avx2: each!(H2, a, |h| X::_mm256_srl_epi16(h, count)), neon: each!(Q4, a, |q| ne::srl16(q, n)), soft: lanes!(u16; 32; a => |x| if n >= 16 { 0 } else { x >> n }))
}

// ---- shifts by per-lane counts (the whole lane; 0 from the lane width on), rotates and shldi (mod 64) ----
#[inline(always)]
pub fn _mm512_sllv_epi64(a: __m512i, count: __m512i) -> __m512i {
    pick!(
        avx2: h2!(X::_mm256_sllv_epi64, a, count),
        neon: each2!(Q4, a, count, |x, c| {
            let c = N::vbslq_u64(N::vcgtq_u64(c, N::vdupq_n_u64(64)), N::vdupq_n_u64(64), c);
            N::vshlq_u64(x, N::vreinterpretq_s64_u64(c))
        }),
        soft: lanes!(u64; 8; a, count => |x, n| if n >= 64 { 0 } else { x << n }),
    )
}
#[inline(always)]
pub fn _mm512_srlv_epi64(a: __m512i, count: __m512i) -> __m512i {
    pick!(
        avx2: h2!(X::_mm256_srlv_epi64, a, count),
        neon: each2!(Q4, a, count, |x, c| {
            let c = N::vbslq_u64(N::vcgtq_u64(c, N::vdupq_n_u64(64)), N::vdupq_n_u64(64), c);
            N::vshlq_u64(x, N::vnegq_s64(N::vreinterpretq_s64_u64(c)))
        }),
        soft: lanes!(u64; 8; a, count => |x, n| if n >= 64 { 0 } else { x >> n }),
    )
}
#[inline(always)]
pub fn _mm512_srlv_epi32(a: __m512i, count: __m512i) -> __m512i {
    pick!(
        avx2: h2!(X::_mm256_srlv_epi32, a, count),
        neon: each2!(Q4, a, count, |x, c| {
            let c = N::vminq_u32(N::vreinterpretq_u32_u64(c), N::vdupq_n_u32(32));
            N::vreinterpretq_u64_u32(N::vshlq_u32(N::vreinterpretq_u32_u64(x), N::vnegq_s32(N::vreinterpretq_s32_u32(c))))
        }),
        soft: lanes!(u32; 16; a, count => |x, n| if n >= 32 { 0 } else { x >> n }),
    )
}
/// VPROLVQ rotates by the count modulo 64.
#[inline(always)]
pub fn _mm512_rolv_epi64(a: __m512i, b: __m512i) -> __m512i {
    pick!(
        avx2: each2!(H2, a, b, |x, c| {
            let n = X::_mm256_and_si256(c, X::_mm256_set1_epi64x(63));
            X::_mm256_or_si256(X::_mm256_sllv_epi64(x, n), X::_mm256_srlv_epi64(x, X::_mm256_sub_epi64(X::_mm256_set1_epi64x(64), n)))
        }),
        neon: each2!(Q4, a, b, |x, c| {
            let n = N::vreinterpretq_s64_u64(N::vandq_u64(c, N::vdupq_n_u64(63)));
            N::vorrq_u64(N::vshlq_u64(x, n), N::vshlq_u64(x, N::vsubq_s64(n, N::vdupq_n_s64(64))))
        }),
        soft: lanes!(u64; 8; a, b => |x, n| x.rotate_left((n & 63) as u32)),
    )
}
#[inline(always)]
pub fn _mm512_rol_epi64<const IMM8: i32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = (IMM8 & 63) as u64;
    pick!(avx2: each!(H2, a, |h| av::rol64(h, n)), neon: each!(Q4, a, |q| ne::rol64(q, n)), soft: lanes!(u64; 8; a => |x| x.rotate_left(n as u32)))
}
#[inline(always)]
pub fn _mm_rol_epi64<const IMM8: i32>(a: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = (IMM8 & 63) as u64;
    pick!(avx2: av::rol64x(a, n), neon: cast(ne::rol64(cast(a), n)), soft: lanes!(u64; 2; a => |x| x.rotate_left(n as u32)))
}
/// VPSHLDQ: the upper 64 bits of (a:b) << (imm mod 64).
#[inline(always)]
pub fn _mm512_shldi_epi64<const IMM8: i32>(a: __m512i, b: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let s = (IMM8 & 63) as u64;
    if s == 0 {
        return a;
    }
    pick!(
        avx2: each2!(H2, a, b, |x, y| X::_mm256_or_si256(av::sll64(x, s), av::srl64(y, 64 - s))),
        neon: each2!(Q4, a, b, |x, y| N::vorrq_u64(ne::sll64(x, s), ne::srl64(y, 64 - s))),
        soft: lanes!(u64; 8; a, b => |x, y| (x << s) | (y >> (64 - s))),
    )
}

// ---- byte shifts within each 128-bit lane; counts above 15 give zero ----
#[inline(always)]
pub fn _mm512_bslli_epi128<const IMM8: i32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = (IMM8 & 0xff) as u32;
    pick!(
        avx2: h1!(X::_mm256_bslli_epi128::<IMM8>, a),
        neon: lanes!(u128; 4; a => |x| if n > 15 { 0 } else { x << (8 * n) }),
        soft: lanes!(u128; 4; a => |x| if n > 15 { 0 } else { x << (8 * n) }),
    )
}
#[inline(always)]
pub fn _mm_slli_si128<const IMM8: i32>(a: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let n = (IMM8 & 0xff) as u32;
    pick!(
        avx2: X::_mm_bslli_si128::<IMM8>(a),
        neon: lanes!(u128; 1; a => |x| if n > 15 { 0 } else { x << (8 * n) }),
        soft: lanes!(u128; 1; a => |x| if n > 15 { 0 } else { x << (8 * n) }),
    )
}

// ---- lane masks gathered into mask registers ----
/// NEON has no movemask: AND each all-ones-or-zero lane with its bit weight and add across the register.
#[cfg(target_arch = "aarch64")]
mod nm {
    use super::cast;
    use core::arch::aarch64::*;
    /// Lanes all ones or zero; bit i of the result is lane i.
    #[inline(always)]
    pub fn bits64(v: [uint64x2_t; 4]) -> u8 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let w: [uint64x2_t; 4] = cast([1u64, 2, 4, 8, 16, 32, 64, 128]);
            (vaddvq_u64(vandq_u64(v[0], w[0]))
                | vaddvq_u64(vandq_u64(v[1], w[1]))
                | vaddvq_u64(vandq_u64(v[2], w[2]))
                | vaddvq_u64(vandq_u64(v[3], w[3]))) as u8
        }
    }
    #[inline(always)]
    pub fn bits32(v: [uint32x4_t; 4]) -> u16 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let w: uint32x4_t = cast([1u32, 2, 4, 8]);
            (vaddvq_u32(vandq_u32(v[0], w))
                | vaddvq_u32(vandq_u32(v[1], w)) << 4
                | vaddvq_u32(vandq_u32(v[2], w)) << 8
                | vaddvq_u32(vandq_u32(v[3], w)) << 12) as u16
        }
    }
    /// Byte i is all ones when bit i of m is set.
    #[inline(always)]
    pub fn movm16(m: u16) -> uint8x16_t {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let w: uint8x16_t = cast([1u8, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]);
            vtstq_u8(vcombine_u8(vdup_n_u8(m as u8), vdup_n_u8((m >> 8) as u8)), w)
        }
    }
    #[inline(always)]
    pub fn bits8(v: [uint8x16_t; 4]) -> u64 {
        // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
        unsafe {
            let w: uint8x16_t = cast([1u8, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]);
            let mut r = 0u64;
            let mut j = 0;
            while j < 4 {
                let t = vandq_u8(v[j], w);
                r |= (vaddv_u8(vget_low_u8(t)) as u64 | (vaddv_u8(vget_high_u8(t)) as u64) << 8) << (16 * j);
                j += 1;
            }
            r
        }
    }
}

// Sign bits of lanes gathered into a mask. On x86_64 these are MOVMSKPD and MOVMSKPS (256-bit with AVX) and
// PMOVMSKB (256-bit with AVX2), else 128-bit; on aarch64 a compare with zero and the weighted sums above.
/// Bit i of the result is the sign bit of lane i.
#[inline(always)]
pub(crate) fn signs64(v: [u64; 8]) -> u8 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [X::__m256d; 2] = cast(v);
        (X::_mm256_movemask_pd(h[0]) | X::_mm256_movemask_pd(h[1]) << 4) as u8
    };
    #[cfg(all(target_arch = "x86_64", not(target_feature = "avx")))]
    // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
    return unsafe {
        let q: [X::__m128d; 4] = cast(v);
        (X::_mm_movemask_pd(q[0])
            | X::_mm_movemask_pd(q[1]) << 2
            | X::_mm_movemask_pd(q[2]) << 4
            | X::_mm_movemask_pd(q[3]) << 6) as u8
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [N::int64x2_t; 4] = cast(v);
        nm::bits64([N::vcltzq_s64(q[0]), N::vcltzq_s64(q[1]), N::vcltzq_s64(q[2]), N::vcltzq_s64(q[3])])
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return signs64_soft(v);
}
#[inline(always)]
pub(crate) fn signs64_soft(v: [u64; 8]) -> u8 {
    let (mut m, mut i) = (0u8, 0);
    while i < 8 {
        m |= ((v[i] >> 63) as u8) << i;
        i += 1;
    }
    m
}
/// Bit i of the result is the sign bit of lane i.
#[inline(always)]
pub(crate) fn signs32(v: [u32; 16]) -> u16 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx"))]
    // SAFETY: this path is compiled only when the build has AVX, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [X::__m256; 2] = cast(v);
        (X::_mm256_movemask_ps(h[0]) | X::_mm256_movemask_ps(h[1]) << 8) as u16
    };
    #[cfg(all(target_arch = "x86_64", not(target_feature = "avx")))]
    // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
    return unsafe {
        let q: [X::__m128; 4] = cast(v);
        (X::_mm_movemask_ps(q[0])
            | X::_mm_movemask_ps(q[1]) << 4
            | X::_mm_movemask_ps(q[2]) << 8
            | X::_mm_movemask_ps(q[3]) << 12) as u16
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [N::int32x4_t; 4] = cast(v);
        nm::bits32([N::vcltzq_s32(q[0]), N::vcltzq_s32(q[1]), N::vcltzq_s32(q[2]), N::vcltzq_s32(q[3])])
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return signs32_soft(v);
}
#[inline(always)]
pub(crate) fn signs32_soft(v: [u32; 16]) -> u16 {
    let (mut m, mut i) = (0u16, 0);
    while i < 16 {
        m |= ((v[i] >> 31) as u16) << i;
        i += 1;
    }
    m
}
/// Bit i of the result is the sign bit of byte i.
#[inline(always)]
pub(crate) fn signs8(v: [u8; 64]) -> u64 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h: [X::__m256i; 2] = cast(v);
        (X::_mm256_movemask_epi8(h[0]) as u32 as u64) | (X::_mm256_movemask_epi8(h[1]) as u32 as u64) << 32
    };
    #[cfg(all(target_arch = "x86_64", not(target_feature = "avx2")))]
    // SAFETY: this path uses only SSE and SSE2 instructions, which every x86_64 CPU has.
    return unsafe {
        let q: [X::__m128i; 4] = cast(v);
        (X::_mm_movemask_epi8(q[0]) as u32 as u64)
            | (X::_mm_movemask_epi8(q[1]) as u32 as u64) << 16
            | (X::_mm_movemask_epi8(q[2]) as u32 as u64) << 32
            | (X::_mm_movemask_epi8(q[3]) as u32 as u64) << 48
    };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: this path is compiled only for aarch64, and NEON is part of every aarch64 target.
    return unsafe {
        let q: [N::int8x16_t; 4] = cast(v);
        nm::bits8([N::vcltzq_s8(q[0]), N::vcltzq_s8(q[1]), N::vcltzq_s8(q[2]), N::vcltzq_s8(q[3])])
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return signs8_soft(v);
}
#[inline(always)]
pub(crate) fn signs8_soft(v: [u8; 64]) -> u64 {
    let (mut m, mut i) = (0u64, 0);
    while i < 64 {
        m |= ((v[i] >> 7) as u64) << i;
        i += 1;
    }
    m
}

// ---- masks from tests: test sets bit i when lane i of a & b is nonzero, testn when it is zero ----
#[inline(always)]
pub fn _mm512_test_epi32_mask(a: __m512i, b: __m512i) -> __mmask16 {
    !_mm512_testn_epi32_mask(a, b)
}
#[inline(always)]
pub fn _mm512_test_epi64_mask(a: __m512i, b: __m512i) -> __mmask8 {
    !_mm512_testn_epi64_mask(a, b)
}
#[inline(always)]
pub fn _mm512_testn_epi32_mask(a: __m512i, b: __m512i) -> __mmask16 {
    pick!(
        avx2: {
            let (a, b): (H2, H2) = (cast(a), cast(b));
            let z = X::_mm256_setzero_si256();
            let e0 = X::_mm256_movemask_ps(X::_mm256_castsi256_ps(X::_mm256_cmpeq_epi32(X::_mm256_and_si256(a[0], b[0]), z)));
            let e1 = X::_mm256_movemask_ps(X::_mm256_castsi256_ps(X::_mm256_cmpeq_epi32(X::_mm256_and_si256(a[1], b[1]), z)));
            (e0 | e1 << 8) as u16
        },
        neon: { let (a, b): ([N::uint32x4_t; 4], [N::uint32x4_t; 4]) = (cast(a), cast(b)); !nm::bits32([N::vtstq_u32(a[0], b[0]), N::vtstq_u32(a[1], b[1]), N::vtstq_u32(a[2], b[2]), N::vtstq_u32(a[3], b[3])]) },
        soft: signs32(lanes!(u32; 16; a, b => |x, y| if x & y == 0 { !0 } else { 0 })),
    )
}
#[inline(always)]
pub fn _mm512_testn_epi64_mask(a: __m512i, b: __m512i) -> __mmask8 {
    pick!(
        avx2: {
            let (a, b): (H2, H2) = (cast(a), cast(b));
            let z = X::_mm256_setzero_si256();
            let e0 = X::_mm256_movemask_pd(X::_mm256_castsi256_pd(X::_mm256_cmpeq_epi64(X::_mm256_and_si256(a[0], b[0]), z)));
            let e1 = X::_mm256_movemask_pd(X::_mm256_castsi256_pd(X::_mm256_cmpeq_epi64(X::_mm256_and_si256(a[1], b[1]), z)));
            (e0 | e1 << 4) as u8
        },
        neon: { let (a, b): (Q4, Q4) = (cast(a), cast(b)); !nm::bits64([N::vtstq_u64(a[0], b[0]), N::vtstq_u64(a[1], b[1]), N::vtstq_u64(a[2], b[2]), N::vtstq_u64(a[3], b[3])]) },
        soft: signs64(lanes!(u64; 8; a, b => |x, y| if x & y == 0 { !0 } else { 0 })),
    )
}
#[inline(always)]
pub fn _mm512_testn_epi8_mask(a: __m512i, b: __m512i) -> __mmask64 {
    pick!(
        avx2: {
            let (a, b): (H2, H2) = (cast(a), cast(b));
            let z = X::_mm256_setzero_si256();
            let e0 = X::_mm256_movemask_epi8(X::_mm256_cmpeq_epi8(X::_mm256_and_si256(a[0], b[0]), z)) as u32 as u64;
            let e1 = X::_mm256_movemask_epi8(X::_mm256_cmpeq_epi8(X::_mm256_and_si256(a[1], b[1]), z)) as u32 as u64;
            e0 | e1 << 32
        },
        neon: { let (a, b): ([N::uint8x16_t; 4], [N::uint8x16_t; 4]) = (cast(a), cast(b)); !nm::bits8([N::vtstq_u8(a[0], b[0]), N::vtstq_u8(a[1], b[1]), N::vtstq_u8(a[2], b[2]), N::vtstq_u8(a[3], b[3])]) },
        soft: signs8(lanes!(u8; 64; a, b => |x, y| if x & y == 0 { !0 } else { 0 })),
    )
}
#[inline(always)]
pub fn _mm512_movepi64_mask(a: __m512i) -> __mmask8 {
    signs64(cast(a))
}
/// Byte i is all ones when bit i of k is set.
#[inline(always)]
pub fn _mm512_movm_epi8(k: __mmask64) -> __m512i {
    pick!(
        avx2: {
            let idx = X::_mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3);
            let w = X::_mm256_set1_epi64x(0x8040201008040201u64 as i64);
            let lo = X::_mm256_and_si256(X::_mm256_shuffle_epi8(X::_mm256_set1_epi32(k as u32 as i32), idx), w);
            let hi = X::_mm256_and_si256(X::_mm256_shuffle_epi8(X::_mm256_set1_epi32((k >> 32) as u32 as i32), idx), w);
            cast([X::_mm256_cmpeq_epi8(lo, w), X::_mm256_cmpeq_epi8(hi, w)])
        },
        neon: {
            cast([nm::movm16(k as u16), nm::movm16((k >> 16) as u16), nm::movm16((k >> 32) as u16), nm::movm16((k >> 48) as u16)])
        },
        soft: cast(lanes!(u8; 64; |i| 0u8.wrapping_sub((k >> i) as u8 & 1))),
    )
}

// ---- bit deposit and extract (BMI2), one set bit of the mask at a time ----
#[inline(always)]
pub fn _pdep_u64(a: u64, mask: u64) -> u64 {
    let (mut m, mut k, mut r) = (mask, 1u64, 0u64);
    while m != 0 {
        let low = m & m.wrapping_neg();
        if a & k != 0 {
            r |= low;
        }
        m ^= low;
        k <<= 1;
    }
    r
}
#[inline(always)]
pub fn _pext_u64(a: u64, mask: u64) -> u64 {
    let (mut m, mut k, mut r) = (mask, 1u64, 0u64);
    while m != 0 {
        let low = m & m.wrapping_neg();
        if a & low != 0 {
            r |= k;
        }
        m ^= low;
        k <<= 1;
    }
    r
}

/// The plain sign-bit gathers (used off x86_64 and aarch64) against this target's paths, so that both are exercised.
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signs_soft_equal_the_arch_paths() {
        let mut x = 0x9e3779b97f4a7c15u64;
        let mut n = 0;
        while n < 100_000 {
            let mut v = [0u64; 8];
            let mut i = 0;
            while i < 8 {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                let y = x;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                v[i] = y & [!0, 1 << 63, 0, !0 >> 1][(x % 4) as usize];
                i += 1;
            }
            assert_eq!(signs64(v), signs64_soft(v));
            assert_eq!(signs32(cast(v)), signs32_soft(cast(v)));
            assert_eq!(signs8(cast(v)), signs8_soft(cast(v)));
            n += 1;
        }
        assert_eq!(signs8_soft(cast([1u64 << 7, 0, 0, 0, 0, 0, 0, 1 << 63])), 1 | 1 << 63);
        assert_eq!(signs32_soft(cast([1u64 << 31, 0, 0, 0, 0, 0, 0, 1 << 63])), 1 | 1 << 15);
        assert_eq!(signs64_soft([1 << 63, 0, 0, 0, 0, 0, 0, 1 << 63]), 0x81);
    }
}
