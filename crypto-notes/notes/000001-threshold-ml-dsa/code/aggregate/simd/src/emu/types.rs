//! The vector types on targets other than x86_64: plain arrays with core::arch's sizes and alignments.
#[repr(C, align(16))]
#[derive(Clone, Copy, Debug)]
pub struct __m128i(pub(crate) [i64; 2]);
#[repr(C, align(32))]
#[derive(Clone, Copy, Debug)]
pub struct __m256i(pub(crate) [i64; 4]);
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug)]
pub struct __m512i(pub(crate) [i64; 8]);
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug)]
pub struct __m512d(pub(crate) [f64; 8]);
