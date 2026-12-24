//! Casts, an extract and a broadcast between 128- and 256-bit halves, a masked XOR, a byte set, a byte shift
//! within 128-bit lanes, a multishift and a widening of bytes.
use super::*;

#[inline(always)]
pub fn _mm256_castsi256_si128(a: __m256i) -> __m128i {
    let a: [u64; 4] = cast(a);
    cast([a[0], a[1]])
}
#[inline(always)]
pub fn _mm256_extracti128_si256<const IMM1: i32>(a: __m256i) -> __m128i {
    const { assert!(IMM1 >= 0 && IMM1 <= 1) };
    let a: [u64; 4] = cast(a);
    let i = 2 * (IMM1 as usize & 1);
    cast([a[i], a[i + 1]])
}
#[inline(always)]
pub fn _mm512_broadcast_i64x2(a: __m128i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
    return unsafe {
        let h = core::arch::x86_64::_mm256_broadcastsi128_si256(a);
        cast([h, h])
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    return {
        let a: [u64; 2] = cast(a);
        cast([a[0], a[1], a[0], a[1], a[0], a[1], a[0], a[1]])
    };
}
#[inline(always)]
pub fn _mm512_mask_xor_epi64(src: __m512i, k: __mmask8, a: __m512i, b: __m512i) -> __m512i {
    bits::mask_xor64(src, k, a, b)
}
#[inline(always)]
pub fn _mm_set_epi8(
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
    cast([e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15])
}
/// Within each 128-bit lane, shifts right by IMM8 bytes (zero when IMM8 > 15).
#[inline(always)]
pub fn _mm512_bsrli_epi128<const IMM8: i32>(a: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    let (a, s): ([u8; 64], usize) = (cast(a), IMM8 as usize);
    cast(lanes!(u8; 64; |i| if i % 16 + s < 16 { a[i + s] } else { 0 }))
}
/// VPMULTISHIFTQB: byte j of each quadword is the eight bits of b's quadword starting at bit (a's byte j) mod 64, wrapping.
#[inline(always)]
pub fn _mm512_multishift_epi64_epi8(a: __m512i, b: __m512i) -> __m512i {
    let (c, q): ([u8; 64], [u64; 8]) = (cast(a), cast(b));
    cast(lanes!(u8; 64; |i| q[i / 8].rotate_right((c[i] & 63) as u32) as u8))
}
/// Zero-extends 32 bytes to 32 words.
#[inline(always)]
pub fn _mm512_cvtepu8_epi16(a: __m256i) -> __m512i {
    let a: [u8; 32] = cast(a);
    cast(lanes!(u16; 32; |i| a[i] as u16))
}
