//! The keyed calls of shared/blake3-proof, in the registry design's layout of tweaks, with a faster single compression.
#[path = "../../../../shared/blake3-proof/prover/src/hash.rs"] mod keyed; pub use keyed::*;
const _: () = assert!(TOWER);
use std::arch::x86_64::*;
const fn midx() -> [[u32; 16]; 7] { let mut o = [[0; 16]; 7]; let mut r = 0; while r < 7 { let mut i = 0; while i < 16 { o[r][i] = SCHED[r][(i / 8) * 8 + 2 * (i % 4) + i / 4 % 2] as u32; i += 1; } r += 1; } o }
/// the four G calls in one 128-bit vector
#[inline(always)] pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg { unsafe { const MI: [[u32; 16]; 7] = midx(); let m = _mm512_loadu_si512(m.as_ptr() as *const _); let p = k.as_ptr() as *const __m128i;
    let (mut a, mut b, mut c, mut d) = (_mm_loadu_si128(p), _mm_loadu_si128(p.add(1)), _mm_loadu_si128(IV.as_ptr() as *const _), _mm_set_epi64x(lf as i64, t as i64));
    macro_rules! g { ($x:expr, $y:expr) => { a = _mm_add_epi32(_mm_add_epi32(a, $x), b); d = _mm_ror_epi32(_mm_xor_si128(d, a), 16); c = _mm_add_epi32(c, d); b = _mm_ror_epi32(_mm_xor_si128(b, c), 12);
        a = _mm_add_epi32(_mm_add_epi32(a, $y), b); d = _mm_ror_epi32(_mm_xor_si128(d, a), 8); c = _mm_add_epi32(c, d); b = _mm_ror_epi32(_mm_xor_si128(b, c), 7); } }
    for r in 0..7 { let x: [__m128i; 4] = std::mem::transmute(_mm512_permutexvar_epi32(_mm512_loadu_si512(MI[r].as_ptr() as *const _), m));
        g!(x[0], x[1]); b = _mm_shuffle_epi32(b, 0x39); c = _mm_shuffle_epi32(c, 0x4e); d = _mm_shuffle_epi32(d, 0x93); g!(x[2], x[3]); b = _mm_shuffle_epi32(b, 0x93); c = _mm_shuffle_epi32(c, 0x4e); d = _mm_shuffle_epi32(d, 0x39); }
    std::mem::transmute([_mm_xor_si128(a, c), _mm_xor_si128(b, d)]) } }
/// BLAKE3's plain hash, for digests of circuits
pub fn plain(w: &[u64]) -> Dg { unsafe { std::mem::transmute(*blake3::hash(std::slice::from_raw_parts(w.as_ptr() as *const u8, 8 * w.len())).as_bytes()) } }
