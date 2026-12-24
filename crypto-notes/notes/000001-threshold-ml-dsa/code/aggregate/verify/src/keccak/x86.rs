//! Eight states with AVX-512 F, four with AVX2, and one with AVX-512 VL.
use crate::keccak::Lanes;
use crate::keccak::Wide;
use crate::keccak::rounds;
use core::arch::x86_64::*;
#[derive(Clone, Copy)]
struct Z(__m512i);
#[derive(Clone, Copy)]
struct Y(__m256i);
#[derive(Clone, Copy)]
struct X(__m128i);
impl Lanes for X {
    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        // SAFETY: reached only from one(), which runs where AVX-512 F and VL are available.
        unsafe { Self(_mm_xor_si128(a.0, b.0)) }
    }
    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        // SAFETY: as xor.
        unsafe {
            Self(_mm_ternarylogic_epi64::<0x96>(_mm_ternarylogic_epi64::<0x96>(a.0, b.0, c.0), d.0, e.0))
        }
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(a: Self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        // SAFETY: as xor.
        unsafe { Self(_mm_rol_epi64::<L>(a.0)) }
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        // SAFETY: as xor.
        unsafe { Self(_mm_ternarylogic_epi64::<0xd2>(a.0, b.0, c.0)) }
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        // SAFETY: as xor.
        unsafe { Self(_mm_cvtsi64_si128(x as i64)) }
    }
}
impl Lanes for Z {
    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        // SAFETY: reached only from eight(), which runs where AVX-512 F is available (level 3).
        unsafe { Self(_mm512_xor_si512(a.0, b.0)) }
    }
    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        // SAFETY: as xor.
        unsafe {
            Self(_mm512_ternarylogic_epi64::<0x96>(
                _mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0),
                d.0,
                e.0,
            ))
        }
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(a: Self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        // SAFETY: as xor.
        unsafe { Self(_mm512_rol_epi64::<L>(a.0)) }
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        // 0xd2 is the truth table of a ^ (!b & c).
        // SAFETY: as xor.
        unsafe { Self(_mm512_ternarylogic_epi64::<0xd2>(a.0, b.0, c.0)) }
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        // SAFETY: as xor.
        unsafe { Self(_mm512_set1_epi64(x as i64)) }
    }
}
impl Lanes for Y {
    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        // SAFETY: reached only from four_at, whose callers four and four_vl enable AVX2.
        unsafe { Self(_mm256_xor_si256(a.0, b.0)) }
    }
    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        // SAFETY: as xor.
        unsafe {
            Self(_mm256_xor_si256(
                _mm256_xor_si256(_mm256_xor_si256(a.0, b.0), _mm256_xor_si256(c.0, d.0)),
                e.0,
            ))
        }
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(a: Self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        // SAFETY: as xor.
        unsafe { Self(_mm256_or_si256(_mm256_slli_epi64::<L>(a.0), _mm256_srli_epi64::<R>(a.0))) }
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        // SAFETY: as xor.
        unsafe { Self(_mm256_xor_si256(a.0, _mm256_andnot_si256(b.0, c.0))) }
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        // SAFETY: as xor.
        unsafe { Self(_mm256_set1_epi64x(x as i64)) }
    }
}
/// One state, each word in the low half of a register.
///
/// # Safety
/// The processor executes AVX-512 F and VL instructions and those that they imply, and the operating system
/// saves their registers.
#[target_feature(enable = "avx512f,avx512vl")]
pub(crate) unsafe fn one(s: &mut [u64; 25], rc: &[u64]) {
    let mut v = [X(_mm_setzero_si128()); 25];
    for w in 0..25 {
        v[w] = X(_mm_cvtsi64_si128(s[w] as i64))
    }
    rounds::<X>(&mut v, rc);
    for w in 0..25 {
        s[w] = _mm_cvtsi128_si64(v[w].0) as u64
    }
}
/// All eight states of s.
///
/// # Safety
/// The processor executes AVX-512 F instructions and those that avx512f implies (AVX2, FMA,
/// F16C, and AVX's SSE3 to SSE4.2), and the operating system saves their registers.
#[target_feature(enable = "avx512f")]
pub(crate) unsafe fn eight(s: &mut Wide, rc: &[u64]) {
    let mut v = [Z(_mm512_setzero_si512()); 25];
    for w in 0..25 {
        // SAFETY: each row s[w] is eight words, 64 bytes, which an unaligned 512-bit load and store may
        // touch.
        v[w] = Z(unsafe { _mm512_loadu_si512(s[w].as_ptr().cast()) })
    }
    rounds::<Z>(&mut v, rc);
    for w in 0..25 {
        // SAFETY: as the loads: 64 bytes within row s[w].
        unsafe { _mm512_storeu_si512(s[w].as_mut_ptr().cast(), v[w].0) }
    }
}
/// Four states of s from at on.
///
/// # Safety
/// The processor executes AVX2 instructions and those that avx2 implies (AVX, SSE3 to SSE4.2), and the
/// operating system saves their registers; at is 0 or 4.
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn four(s: &mut Wide, at: usize, rc: &[u64]) {
    // SAFETY: this function's contract is four_at's.
    unsafe { four_at(s, at, rc) }
}
/// The states 0 to 3 of s, with the rotations and three-input logic of AVX-512 VL.
///
/// # Safety
/// As one's, with AVX2.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
pub(crate) unsafe fn four_vl(s: &mut Wide, rc: &[u64]) {
    // SAFETY: this function's contract includes four_at's.
    unsafe { four_at(s, 0, rc) }
}
/// Word l of output i is word i of input l.
#[target_feature(enable = "avx512f")]
#[inline]
fn turned(r: [__m512i; 8]) -> [__m512i; 8] {
    let mut out = r;
    for h in 0..2 {
        let pair = |i: usize| {
            if h == 0 { _mm512_unpacklo_epi64(r[i], r[i + 1]) } else { _mm512_unpackhi_epi64(r[i], r[i + 1]) }
        };
        let x = [pair(0), pair(2), pair(4), pair(6)];
        let even = [_mm512_shuffle_i64x2::<0x88>(x[0], x[1]), _mm512_shuffle_i64x2::<0x88>(x[2], x[3])];
        let odd = [_mm512_shuffle_i64x2::<0xdd>(x[0], x[1]), _mm512_shuffle_i64x2::<0xdd>(x[2], x[3])];
        out[h] = _mm512_shuffle_i64x2::<0x88>(even[0], even[1]);
        out[4 + h] = _mm512_shuffle_i64x2::<0xdd>(even[0], even[1]);
        out[2 + h] = _mm512_shuffle_i64x2::<0x88>(odd[0], odd[1]);
        out[6 + h] = _mm512_shuffle_i64x2::<0xdd>(odd[0], odd[1])
    }
    out
}
/// Writes block k over the first 16 words of state k and zero over the next word.
///
/// # Safety
/// As eight's.
#[target_feature(enable = "avx512f")]
pub(crate) unsafe fn put_eight(s: &mut Wide, blocks: [&[u64; 16]; 8]) {
    for g in 0..2 {
        // SAFETY: each load reads eight words of a block, and each store writes a row of s.
        unsafe {
            let r = blocks.map(|x| _mm512_loadu_si512(x[8 * g..8 * g + 8].as_ptr().cast()));
            for (row, v) in s[8 * g..].iter_mut().zip(turned(r)) {
                _mm512_storeu_si512(row.as_mut_ptr().cast(), v)
            }
        }
    }
    s[16] = [0; 8]
}
/// Adds block k to the first 17 words of state k.
///
/// # Safety
/// As eight's.
#[target_feature(enable = "avx512f")]
pub(crate) unsafe fn add_eight(s: &mut Wide, blocks: [&[u8; 136]; 8]) {
    for g in 0..2 {
        // SAFETY: each load reads 64 bytes of a block or a row of s, and each store writes a row of s.
        unsafe {
            let r = blocks.map(|x| _mm512_loadu_si512(x[64 * g..64 * g + 64].as_ptr().cast()));
            for (row, v) in s[8 * g..].iter_mut().zip(turned(r)) {
                let row = row.as_mut_ptr().cast();
                _mm512_storeu_si512(row, _mm512_xor_si512(_mm512_loadu_si512(row), v))
            }
        }
    }
    let last = blocks.map(|x| i64::from_le_bytes(core::array::from_fn(|i| x[128 + i])));
    let last = _mm512_setr_epi64(last[0], last[1], last[2], last[3], last[4], last[5], last[6], last[7]);
    // SAFETY: the load and the store touch row 16 of s, whole.
    unsafe {
        let row = s[16].as_mut_ptr().cast();
        _mm512_storeu_si512(row, _mm512_xor_si512(_mm512_loadu_si512(row), last))
    }
}
/// put_eight for four states.
///
/// # Safety
/// As four's.
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn put_four(s: &mut Wide, blocks: [&[u64; 16]; 4]) {
    for g in 0..4 {
        // SAFETY: each load reads four words of a block, and each store writes the first four words of a row
        // of s.
        unsafe {
            let [a, b, c, d] = blocks.map(|x| _mm256_loadu_si256(x[4 * g..4 * g + 4].as_ptr().cast()));
            let (ab, cd) = (
                [_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b)],
                [_mm256_unpacklo_epi64(c, d), _mm256_unpackhi_epi64(c, d)],
            );
            for h in 0..2 {
                _mm256_storeu_si256(
                    s[4 * g + h].as_mut_ptr().cast(),
                    _mm256_permute2x128_si256::<0x20>(ab[h], cd[h]),
                );
                _mm256_storeu_si256(
                    s[4 * g + 2 + h].as_mut_ptr().cast(),
                    _mm256_permute2x128_si256::<0x31>(ab[h], cd[h]),
                )
            }
        }
    }
    s[16] = [0; 8]
}
/// # Safety
/// As four's.
#[inline(always)]
unsafe fn four_at(s: &mut Wide, at: usize, rc: &[u64]) {
    // The mask keeps at in {0, 4}.
    let at = at & 4;
    // SAFETY: AVX2 is available (this function's contract).
    let mut v = [Y(unsafe { _mm256_setzero_si256() }); 25];
    for w in 0..25 {
        // SAFETY: at is 0 or 4, so words at..at + 4 of each eight-word row lie within it (32 bytes, unaligned
        // access).
        v[w] = Y(unsafe { _mm256_loadu_si256(s[w][at..].as_ptr().cast()) })
    }
    rounds::<Y>(&mut v, rc);
    for w in 0..25 {
        // SAFETY: as the loads: 32 bytes within row s[w].
        unsafe { _mm256_storeu_si256(s[w][at..].as_mut_ptr().cast(), v[w].0) }
    }
}
