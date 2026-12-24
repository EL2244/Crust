//! GF(2^128) modulo X^128 + X^7 + X^2 + X + 1, and little-endian reads.
use std::arch::x86_64::*;
use std::cell::Cell;
thread_local! { pub static MULS: Cell<u64> = Cell::new(0); }

/// Carry-less product with reduction.
#[inline(always)]
pub fn mul(a: u128, b: u128) -> u128 {
    unsafe {
        #[cfg(feature = "count")]
        MULS.with(|c| c.set(c.get() + 1));
        let a: __m128i = std::mem::transmute(a);
        let b: __m128i = std::mem::transmute(b);
        let lo = _mm_clmulepi64_si128(a, b, 0);
        let hi = _mm_clmulepi64_si128(a, b, 0x11);
        let mid = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 1), _mm_clmulepi64_si128(a, b, 0x10));
        let p = _mm_set_epi64x(0, 0x87);
        let mid = _mm_xor_si128(mid, _mm_clmulepi64_si128(hi, p, 1));
        let hi = _mm_xor_si128(hi, _mm_srli_si128(mid, 8));
        let lo = _mm_xor_si128(lo, _mm_slli_si128(mid, 8));
        std::mem::transmute(_mm_xor_si128(lo, _mm_clmulepi64_si128(hi, p, 0)))
    }
}

/// Multiplication by X.
#[inline(always)]
pub fn mulx(a: u128) -> u128 {
    (a << 1) ^ ((a >> 127) * 0x87)
}

/// a^(2^128 - 2), the inverse of a nonzero a.
pub fn inv(a: u128) -> u128 {
    let mut r = 1;
    let mut x = a;
    for _ in 0..127 {
        x = mul(x, x);
        r = mul(r, x);
    }
    r
}
pub fn u128le(b: &[u8]) -> u128 {
    let mut x = [0u8; 16];
    let n = b.len().min(16);
    x[..n].copy_from_slice(&b[..n]);
    u128::from_le_bytes(x)
}
pub fn u64le(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

/// Bit i of a byte string.
pub fn bit(b: &[u8], i: usize) -> u8 {
    (b[i >> 3] >> (i & 7)) & 1
}
