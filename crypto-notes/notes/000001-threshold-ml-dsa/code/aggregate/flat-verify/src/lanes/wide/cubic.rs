//! AVX-512 kernels that depend on the field E = K[Y]/(Y^3 + Y + 1) of three words.
//! This field carries the registered form at category 1 (moraine-flat.md, section 2).
use super::E;
use super::V;
use super::Wide;
use super::reduce_k;
use super::splat;
use super::split;
use super::vector;
use super::xor;
use super::xor3;
use core::arch::x86_64::*;

/// The count of word products that Karatsuba's method takes for one product in E.
pub const PRODUCTS: usize = 6;
/// Returns the six operands of Karatsuba's method: a, b, c, a + b, a + c and b + c.
#[inline(always)]
pub fn operands(a: Wide) -> [V; PRODUCTS] {
    let [a, b, c] = a.0;
    [a, b, c, xor(a, b), xor(a, c), xor(b, c)]
}
/// Combines the six products into the three words of the product, reduced by Y^3 = Y + 1.
///
/// With c_i the coefficient of Y^i before the reduction, the words are c0 + c3, c1 + c3 + c4 and c2 + c4.
#[inline(always)]
pub fn combine(p: &[V; PRODUCTS]) -> [V; 3] {
    let low = xor(p[0], p[5]);
    [xor3(low, p[1], p[2]), xor(low, p[3]), xor3(p[4], p[0], p[1])]
}
/// Reduces in K the words of the even and the odd lanes, each of degree at most 126.
#[inline(always)]
pub fn finish(even: [V; 3], odd: [V; 3]) -> Wide {
    let word = |l: usize| {
        let (low, high) = split(even[l], odd[l]);
        reduce_k(low, splat(0), high)
    };
    Wide([word(0), word(1), word(2)])
}
/// Gives lane k the word `at[k]` of the three vectors, counted as one row of 24 words.
#[inline(always)]
fn take(from: [V; 3], at: [u64; 8]) -> V {
    // Lanes whose index is 16 or more read from the third vector.
    let third = (0..8).fold(0, |m, k| m | u8::from(at[k] >= 16) << k);
    // SAFETY: the intrinsics work on registers alone and touch no memory.
    unsafe {
        let first = _mm512_permutex2var_epi64(from[0], vector(&at), from[1]);
        _mm512_mask_permutexvar_epi64(first, third, vector(&at), from[2])
    }
}
/// Word l of element k stands at 3 k + l in memory and at 8 l + k in the form by words.
const fn places(to_words: bool) -> [[u64; 8]; 3] {
    let (mut t, mut i) = ([[0; 8]; 3], 0);
    while i < 24 {
        t[i / 8][i % 8] = if to_words { 3 * (i % 8) + i / 8 } else { 8 * (i % 3) + i / 3 } as u64;
        i += 1
    }
    t
}
/// Loads eight elements, stored one after another, into the form by words.
#[inline(always)]
pub fn load(e: &[E; 8]) -> Wide {
    const AT: [[u64; 8]; 3] = places(true);
    // SAFETY: both types are 192 bytes of plain integers, so every bit pattern is valid.
    let v: [V; 3] = unsafe { core::mem::transmute(*e) };
    Wide([take(v, AT[0]), take(v, AT[1]), take(v, AT[2])])
}
/// Stores the form by words as eight elements, one after another.
#[inline(always)]
pub fn store(a: Wide, to: &mut [E; 8]) {
    const AT: [[u64; 8]; 3] = places(false);
    let v = [take(a.0, AT[0]), take(a.0, AT[1]), take(a.0, AT[2])];
    // SAFETY: both types are 192 bytes of plain integers, so every bit pattern is valid.
    *to = unsafe { core::mem::transmute::<[V; 3], [E; 8]>(v) }
}
/// Puts two elements in one vector, at words 0 to 2 and 4 to 6, with zeros at words 3 and 7.
#[inline(always)]
pub fn two(a: &E, b: &E) -> V {
    // SAFETY: each masked load reads the three words of one element, and the mask keeps it from a fourth word.
    unsafe {
        let mask = _mm256_setr_epi64x(-1, -1, -1, 0);
        let low = _mm256_maskload_epi64(a.0.as_ptr().cast(), mask);
        let high = _mm256_maskload_epi64(b.0.as_ptr().cast(), mask);
        _mm512_inserti64x4::<1>(_mm512_castsi256_si512(low), high)
    }
}
/// Turns four vectors of two elements each, as `two` makes them, into the form by words of eight elements.
#[inline(always)]
pub fn by_words(a: V, b: V, c: V, d: V) -> Wide {
    let (i, j) = (vector(&[0, 4, 8, 12, 1, 5, 9, 13]), vector(&[2, 6, 10, 14, 2, 6, 10, 14]));
    // SAFETY: the intrinsics work on registers alone and touch no memory.
    unsafe {
        let (u, v) = (_mm512_permutex2var_epi64(a, i, b), _mm512_permutex2var_epi64(c, i, d));
        Wide([
            _mm512_shuffle_i64x2::<0x44>(u, v),
            _mm512_shuffle_i64x2::<0xee>(u, v),
            _mm512_mask_blend_epi64(
                0xf0,
                _mm512_permutex2var_epi64(a, j, b),
                _mm512_permutex2var_epi64(c, j, d),
            ),
        ])
    }
}
