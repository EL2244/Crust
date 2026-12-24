//! h_t(k, m): first 32 bytes of output block t of keyed BLAKE3 on a 64-byte message (one compression).
use std::arch::x86_64::*;
pub type Dg = [u64; 4];
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const GI: [[usize; 4]; 8] = [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
/// block length 64; flags CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
pub const LF: u64 = 64 | (27 << 32);
const fn sched() -> [[usize; 16]; 7] { let mut s = [[0; 16]; 7]; let mut i = 0; while i < 16 { s[0][i] = i; i += 1; }
    let mut r = 1; while r < 7 { let mut i = 0; while i < 16 { s[r][i] = s[r - 1][PERM[i]]; i += 1; } r += 1; } s }
pub const SCHED: [[usize; 16]; 7] = sched();

pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg {
    let k: [u32; 8] = unsafe { std::mem::transmute(*k) }; let m: [u32; 16] = unsafe { std::mem::transmute(*m) };
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],IV[0],IV[1],IV[2],IV[3],t as u32,(t >> 32) as u32,lf as u32,(lf >> 32) as u32];
    macro_rules! g { ($r:expr, $g:expr) => { let [a, b, c, d] = GI[$g];
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g]]); v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]); v[b] = (v[b] ^ v[c]).rotate_right(12);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g + 1]]); v[d] = (v[d] ^ v[a]).rotate_right(8);
        v[c] = v[c].wrapping_add(v[d]); v[b] = (v[b] ^ v[c]).rotate_right(7); } }
    macro_rules! r { ($r:expr) => { g!($r,0); g!($r,1); g!($r,2); g!($r,3); g!($r,4); g!($r,5); g!($r,6); g!($r,7); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    let o: [u32; 8] = std::array::from_fn(|i| v[i] ^ v[i + 8]);
    unsafe { std::mem::transmute(o) }
}

pub type V = __m512i;
/// 16 compressions; returns all 16 output words (the XOF block).
#[inline(always)]
pub unsafe fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 16] {
    let s = |x: u32| _mm512_set1_epi32(x as i32);
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],s(IV[0]),s(IV[1]),s(IV[2]),s(IV[3]),tlo,thi,s(64),s(27)];
    macro_rules! g { ($r:expr, $g:expr) => { let [a, b, c, d] = GI[$g];
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g]]), v[b]); v[d] = _mm512_ror_epi32(_mm512_xor_si512(v[d], v[a]), 16);
        v[c] = _mm512_add_epi32(v[c], v[d]); v[b] = _mm512_ror_epi32(_mm512_xor_si512(v[b], v[c]), 12);
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g + 1]]), v[b]); v[d] = _mm512_ror_epi32(_mm512_xor_si512(v[d], v[a]), 8);
        v[c] = _mm512_add_epi32(v[c], v[d]); v[b] = _mm512_ror_epi32(_mm512_xor_si512(v[b], v[c]), 7); } }
    macro_rules! r { ($r:expr) => { g!($r,0); g!($r,1); g!($r,2); g!($r,3); g!($r,4); g!($r,5); g!($r,6); g!($r,7); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    std::array::from_fn(|i| if i < 8 { _mm512_xor_si512(v[i], v[i + 8]) } else { _mm512_xor_si512(v[i], k[i - 8]) })
}
/// tweaks base + i for lanes i (callers keep index < 2^32, so no carry leaves the low word)
#[inline(always)]
pub unsafe fn tw16(base: u64) -> (V, V) {
    (_mm512_add_epi32(_mm512_set1_epi32(base as u32 as i32), _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)), _mm512_set1_epi32((base >> 32) as i32))
}
#[inline(always)]
pub unsafe fn transpose16(x: &mut [V; 16]) {
    let mut a = *x;
    for i in 0..8 { let (p, q) = (x[2 * i], x[2 * i + 1]); a[2 * i] = _mm512_unpacklo_epi32(p, q); a[2 * i + 1] = _mm512_unpackhi_epi32(p, q); }
    let mut b = a;
    for i in 0..4 { let o = 4 * i; b[o] = _mm512_unpacklo_epi64(a[o], a[o + 2]); b[o + 1] = _mm512_unpackhi_epi64(a[o], a[o + 2]);
        b[o + 2] = _mm512_unpacklo_epi64(a[o + 1], a[o + 3]); b[o + 3] = _mm512_unpackhi_epi64(a[o + 1], a[o + 3]); }
    for i in 0..4 {
        let l0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0x88); let h0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0xdd);
        let l1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0x88); let h1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0xdd);
        x[i] = _mm512_shuffle_i32x4(l0, l1, 0x88); x[8 + i] = _mm512_shuffle_i32x4(l0, l1, 0xdd);
        x[4 + i] = _mm512_shuffle_i32x4(h0, h1, 0x88); x[12 + i] = _mm512_shuffle_i32x4(h0, h1, 0xdd); }
}
#[inline(always)]
pub unsafe fn bcast(k: &Dg) -> [V; 8] { let k: [i32; 8] = std::mem::transmute(*k); std::array::from_fn(|i| _mm512_set1_epi32(k[i])) }
