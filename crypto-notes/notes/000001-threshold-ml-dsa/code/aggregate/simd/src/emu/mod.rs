//! Emulations with core::arch's names and signatures. Each gives the instruction's bits for every input, except for
//! the sign and payload of NaN results, which Rust does not fix.
//! On x86_64 the vector types are core::arch's own (they exist whatever the target features); elsewhere they are
//! aligned arrays of the same size and alignment.
#![allow(non_camel_case_types, clippy::too_many_arguments)]

#[cfg(target_arch = "x86_64")]
pub use core::arch::x86_64::{__m128i, __m256i, __m512d, __m512i};
#[cfg(not(target_arch = "x86_64"))]
mod types;
#[cfg(not(target_arch = "x86_64"))]
pub use types::*;

pub type __mmask8 = u8;
pub type __mmask16 = u16;
pub type __mmask32 = u32;
pub type __mmask64 = u64;
pub type _MM_PERM_ENUM = i32;
pub const _MM_HINT_T0: i32 = 3;
pub const _MM_HINT_T1: i32 = 2;
pub const _MM_FROUND_TO_NEAREST_INT: i32 = 0x00;
pub const _MM_FROUND_TO_NEG_INF: i32 = 0x01;
pub const _MM_FROUND_TO_POS_INF: i32 = 0x02;
pub const _MM_FROUND_TO_ZERO: i32 = 0x03;
pub const _MM_FROUND_CUR_DIRECTION: i32 = 0x04;
pub const _MM_FROUND_NO_EXC: i32 = 0x08;

mod arith;
mod bits;
mod crypto;
mod extra;
mod fp;
mod mem;
mod perm;
pub use arith::*;
pub use bits::*;
pub use crypto::*;
pub use extra::*;
pub use fp::*;
pub use mem::*;
pub use perm::*;

/// Types whose every bit pattern is a value: integers, floats, the vector types and arrays of them. Only such types may
/// go through cast, so that no reinterpretation makes an invalid value.
///
/// # Safety
/// An implementer has no padding and no invalid bit pattern.
pub(crate) unsafe trait Raw: Copy {}
macro_rules! raw {
    ($($t:ty),*) => {$(
        // SAFETY: every bit pattern of this type is a value, and it has no padding.
        unsafe impl Raw for $t {}
    )*};
}
raw!(u8, i8, u16, i16, u32, i32, u64, i64, u128, i128, f32, f64, __m128i, __m256i, __m512i, __m512d);
#[cfg(target_arch = "x86_64")]
raw!(
    core::arch::x86_64::__m128d,
    core::arch::x86_64::__m256d,
    core::arch::x86_64::__m128,
    core::arch::x86_64::__m256
);
#[cfg(target_arch = "aarch64")]
raw!(
    core::arch::aarch64::uint8x16_t,
    core::arch::aarch64::uint16x8_t,
    core::arch::aarch64::uint32x4_t,
    core::arch::aarch64::uint64x2_t,
    core::arch::aarch64::int8x16_t,
    core::arch::aarch64::int16x8_t,
    core::arch::aarch64::int32x4_t,
    core::arch::aarch64::int64x2_t,
    core::arch::aarch64::float64x2_t,
    core::arch::aarch64::poly64x2_t
);
// SAFETY: an array of such values has no padding, and each of its bit patterns is an array of values.
unsafe impl<T: Raw, const N: usize> Raw for [T; N] {}

/// Reinterprets the bits of a value as another type of the same size (a vector as an array of lanes, or back).
#[inline(always)]
pub(crate) fn cast<A: Raw, B: Raw>(a: A) -> B {
    const { assert!(core::mem::size_of::<A>() == core::mem::size_of::<B>()) };
    // SAFETY: A and B have the same size (asserted above at compile time), and every bit pattern of B is a value (Raw).
    unsafe { core::mem::transmute_copy(&a) }
}

/// Lane-wise maps written as while loops over arrays, with no closure, iterator or helper call. Emulations must not
/// rely on the inliner for anything but #[inline(always)] functions: in a large kernel LLVM left core::array::from_fn's
/// closures and small helpers outlined, which turned each emulated instruction into function calls for each lane.
///   lanes!(u64; 8; a => |x| x >> 3)                 one input vector, cast to [u64; 8]
///   lanes!(u64; 8; a, b => |x, y| x ^ y)            two inputs
///   lanes!(u64; 8; a, b, c => |x, y, z| x ^ y ^ z)  three inputs
///   lanes!(u64; 8; |i| expression of i)             an index map; gives the array itself (no cast)
/// The input forms cast the result back to the caller's return type.
macro_rules! lanes {
    ($t:ty; $n:expr; |$i:ident| $e:expr) => {{ let mut r = [0 as $t; $n]; let mut $i = 0usize; while $i < $n { r[$i] = $e; $i += 1; } r }};
    ($t:ty; $n:expr; $a:expr => |$x:ident| $e:expr) => {{ let a: [$t; $n] = cast($a); let mut r = [0 as $t; $n]; let mut i = 0usize; while i < $n { let $x = a[i]; r[i] = $e; i += 1; } cast(r) }};
    ($t:ty; $n:expr; $a:expr, $b:expr => |$x:ident, $y:ident| $e:expr) => {{ let a: [$t; $n] = cast($a); let b: [$t; $n] = cast($b); let mut r = [0 as $t; $n]; let mut i = 0usize; while i < $n { let ($x, $y) = (a[i], b[i]); r[i] = $e; i += 1; } cast(r) }};
    ($t:ty; $n:expr; $a:expr, $b:expr, $c:expr => |$x:ident, $y:ident, $z:ident| $e:expr) => {{ let a: [$t; $n] = cast($a); let b: [$t; $n] = cast($b); let c: [$t; $n] = cast($c); let mut r = [0 as $t; $n]; let mut i = 0usize; while i < $n { let ($x, $y, $z) = (a[i], b[i], c[i]); r[i] = $e; i += 1; } cast(r) }};
}
pub(crate) use lanes;

/// A 512-bit vector as two AVX2 halves, for emulations that spell out the 256-bit instructions: h2!(f, a, b) applies the
/// 256-bit intrinsic f to each half of a and b; h1! and h3! take one and three vectors.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[allow(unused_macros)]
macro_rules! h2 {
    ($f:expr, $a:expr, $b:expr) => {{
        let a: [core::arch::x86_64::__m256i; 2] = cast($a);
        let b: [core::arch::x86_64::__m256i; 2] = cast($b);
        cast([$f(a[0], b[0]), $f(a[1], b[1])])
    }};
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[allow(unused_macros)]
macro_rules! h1 {
    ($f:expr, $a:expr) => {{
        let a: [core::arch::x86_64::__m256i; 2] = cast($a);
        cast([$f(a[0]), $f(a[1])])
    }};
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[allow(unused_macros)]
macro_rules! h3 {
    ($f:expr, $a:expr, $b:expr, $c:expr) => {{
        let a: [core::arch::x86_64::__m256i; 2] = cast($a);
        let b: [core::arch::x86_64::__m256i; 2] = cast($b);
        let c: [core::arch::x86_64::__m256i; 2] = cast($c);
        cast([$f(a[0], b[0], c[0]), $f(a[1], b[1], c[1])])
    }};
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[allow(unused_imports)]
pub(crate) use {h1, h2, h3};

/// A 512-bit vector as four NEON quarters: q2!(t, f, a, b) casts a and b to four values of the 16-byte NEON
/// type t and applies the 128-bit intrinsic f to each quarter; q1! takes one vector.
#[cfg(target_arch = "aarch64")]
#[allow(unused_macros)]
macro_rules! q2 {
    ($t:ty, $f:expr, $a:expr, $b:expr) => {{
        let a: [$t; 4] = cast($a);
        let b: [$t; 4] = cast($b);
        cast([$f(a[0], b[0]), $f(a[1], b[1]), $f(a[2], b[2]), $f(a[3], b[3])])
    }};
}
#[cfg(target_arch = "aarch64")]
#[allow(unused_macros)]
macro_rules! q1 {
    ($t:ty, $f:expr, $a:expr) => {{
        let a: [$t; 4] = cast($a);
        cast([$f(a[0]), $f(a[1]), $f(a[2]), $f(a[3])])
    }};
}
#[cfg(target_arch = "aarch64")]
#[allow(unused_imports)]
pub(crate) use {q1, q2};
