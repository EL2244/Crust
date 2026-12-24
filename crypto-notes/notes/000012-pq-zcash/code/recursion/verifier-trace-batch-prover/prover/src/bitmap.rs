//! Sums of elements of F weighted by bits, eight bits at a time: each byte of the sum is an 8 x 8 matrix applied to a byte of bits.
use crate::{f8::*, F};
use std::arch::x86_64::*;
/// For each run of eight coefficients, the 24 matrices. Input bit k selects coefficient k.
pub fn matrices(co: &[F]) -> Vec<[u64; 24]> { co.chunks(8).map(|c| unsafe { let b = |k: usize, j: usize| (c[k].0[j / 8] >> (8 * (j % 8)) & 255) << (8 * (7 - k));
    std::array::from_fn(|j| _mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080), _mm_set1_epi64x((0..8).fold(0, |s, k| s | b(k, j)) as i64), 0)) as u64) }).collect() }
/// Transposes the 8 x 8 bits of each 64-bit lane: bit i of byte j becomes bit j of byte 7 - i of the input.
#[inline(always)] pub fn bit_transpose(x: V) -> V { unsafe { _mm512_gf2p8affine_epi64_epi8(bc(0x8040201008040201), x, 0) } }
pub fn bytes(f: impl Fn(usize) -> usize) -> V { let a: [u8; 64] = std::array::from_fn(|i| f(i) as u8); unsafe { _mm512_loadu_si512(a.as_ptr() as _) } }
/// The values u-bar_0[x] of step 7. A level-0 symbol lists the rows in order, two bytes each.
pub fn combine(co: &[F], columns: &[&[u64]]) -> Vec<[F; 16]> { unsafe { let ms = matrices(co);
    let mv: Vec<[V; 24]> = ms.chunks(4).map(|g| std::array::from_fn(|j| { let a: [u64; 8] = std::array::from_fn(|q| g[q / 2][j]); _mm512_loadu_si512(a.as_ptr() as _) })).collect();
    let px = bytes(|i| 2 * (8 * (i / 16) + 7 - i % 8) + i / 8 % 2); // lane (g, h): byte h of rows 8 g + 7, ..., 8 g
    columns.iter().map(|c| { let mut a = [zero(); 24];
        for (s, mm) in mv.iter().enumerate() { let x = bit_transpose(_mm512_permutexvar_epi8(px, _mm512_loadu_si512(c[8 * s..8 * s + 8].as_ptr() as _)));
            for j in 0..24 { a[j] = x2(a[j], _mm512_gf2p8affine_epi64_epi8(x, mm[j], 0)); } }
        let mut o = [F::ZERO; 16];
        for j in 0..24 { let b: [[u8; 16]; 4] = std::mem::transmute(a[j]); for i in 0..16 { o[i].0[j / 8] |= ((b[0][i] ^ b[1][i] ^ b[2][i] ^ b[3][i]) as u64) << (8 * (j % 8)); } } o }).collect() } }
