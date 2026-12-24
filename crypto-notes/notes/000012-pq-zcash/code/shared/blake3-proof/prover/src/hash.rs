//! h_t(k, m): first 32 bytes of output block t of keyed BLAKE3 on a 64-byte message (one compression).
use crate::arch::*;
pub type Dg = [u64; 4];
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const GI: [[usize; 4]; 8] = [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
/// block length 64; flags CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
pub const LF: u64 = 64 | (27 << 32);
/// Without the feature "tower", tags below 8 belong to the proof system and tags from 8 to 15 to applications.
pub const T_TR: u64 = 1; pub const T_LEAF: u64 = 2; pub const T_NODE: u64 = 3; pub const T_ROOT: u64 = 4; pub const T_PRG: u64 = if TOWER { 9 } else { 5 }; pub const T_ACC: u64 = 6; pub const T_APP: u64 = 8;
/// With the feature "tower", proofs and folds use the families of the tower theorem, Section 1:
/// proofs 5 (7 for tile certificates) | gen(4) | level(4) | geometry(4) | kind(2) | code level(3) | step(7) | index(30),
/// folds 6 (8) | gen(4) | id(8) | zero(30) | call(12), the prover's randomness 9, and digests of circuits 14.
#[allow(unexpected_cfgs)] pub const TOWER: bool = cfg!(feature = "tower");
pub const T_SETUP: u64 = if TOWER { 14 } else { T_TR };
/// Bit positions of the recursion level and of the step, and the index of a transcript's first call.
pub const LEVEL_AT: u32 = if TOWER { 46 } else { 28 }; pub const STEP_AT: u32 = if TOWER { 30 } else { 40 }; pub const FIRST: u64 = !TOWER as u64;
/// A call of a proof, before the shape's identifier and the recursion level are added. kind: T_TR, T_LEAF, T_NODE or T_ROOT.
pub const fn proof_tweak(kind: u64, code_level: u64, step: u64, idx: u64) -> u64 { if !TOWER { return tweak(kind, code_level, step, idx); }
    assert!(code_level < 8 && step < 128 && idx < 1 << 30); 5 << 54 | (kind - T_TR) << 40 | code_level << 37 | step << 30 | idx }
/// The identifier of a shape in its tweaks. Under "tower", dom holds the geometry in bits 0 to 3, a certificate flag in bit 7 and gen in bits 8 to 11.
pub const fn shape_tweak(dom: u64) -> u64 { if TOWER { (dom >> 7 & 1) << 55 | (dom >> 8 & 15) << 50 | (dom & 15) << 42 } else { dom << 32 } }
/// The chain of a fold: family T_ACC, or T_ACC + 1 for tile certificates.
pub const fn fold_tweak(family: u64, sid: u64) -> u64 { if TOWER { assert!(sid >> 44 == 0); (6 + 2 * (family - T_ACC)) << 54 | sid >> 32 << 42 } else { tweak(family, 0, 0, sid) } }
/// tweak = tag(4) | level(4) | step(10) | index(40)
pub const fn tweak(tag: u64, level: u64, step: u64, idx: u64) -> u64 { tag << 54 | level << 50 | step << 40 | idx }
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
pub fn h(t: u64, k: &Dg, m: &[u64; 8]) -> Dg { compress(k, m, t, LF) }
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg { h(t, a, &[b[0],b[1],b[2],b[3],c[0],c[1],c[2],c[3]]) }

pub type V = __m512i;
#[cfg(target_arch = "aarch64")] #[inline(always)]
pub unsafe fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 16] { let mut o = std::mem::MaybeUninit::<[V; 16]>::uninit(); b3_full(o.as_mut_ptr() as _, k.as_ptr(), m.as_ptr(), [tlo, thi].as_ptr(), 64, 27); o.assume_init() }
/// The first eight output words.
#[cfg(target_arch = "aarch64")] #[inline(always)]
pub unsafe fn digest16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 8] { let mut o = std::mem::MaybeUninit::<[V; 8]>::uninit(); b3_half(o.as_mut_ptr() as _, k.as_ptr(), m.as_ptr(), [tlo, thi].as_ptr(), 64, 27); o.assume_init() }
#[cfg(target_arch = "x86_64")] #[inline(always)]
pub unsafe fn digest16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 8] { let o = compress16(k, m, tlo, thi); std::array::from_fn(|i| o[i]) }
/// 16 compressions; returns all 16 output words (the XOF block).
#[cfg(target_arch = "x86_64")]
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
/// tweaks base + i for lanes i (no carry out of the low 32 bits is assumed by callers: index < 2^32)
#[inline(always)]
pub unsafe fn tw16(base: u64) -> (V, V) {
    (_mm512_add_epi32(_mm512_set1_epi32(base as u32 as i32), _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)), _mm512_set1_epi32((base >> 32) as i32))
}
#[cfg(target_arch = "aarch64")] #[inline(always)]
pub unsafe fn transpose16(x: &mut [V; 16]) { let y = *x; for i in 0..4 { for j in 0..4 { let t = transpose4(std::array::from_fn(|k| y[4 * j + k].0[i])); for k in 0..4 { x[4 * i + k].0[j] = t[k]; } } } }
#[cfg(target_arch = "x86_64")] #[inline(always)]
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
/// 64 pseudorandom bytes in each of 16 lanes, under the tweaks t + lane: one output block, or with "tower" two 32-byte outputs.
#[inline(always)]
pub unsafe fn coins16(k: &[V; 8], m: &[V; 16], t: u64) -> [V; 16] { let (a, b) = tw16(t); let r = compress16(k, m, a, b); if !TOWER { return r; }
    let (a, b) = tw16(t | 1 << 49); let s = compress16(k, m, a, b); std::array::from_fn(|i| if i < 8 { r[i] } else { s[i - 8] }) }
/// n pseudorandom words from a seed (prover randomness).
pub fn prg(seed: &Dg, stream: u64, n: usize) -> Vec<u64> {
    let mut o = vec![0u64; (n + 127) / 128 * 128];
    unsafe { let k = bcast(seed); let z: [V; 16] = std::array::from_fn(|i| _mm512_set1_epi32(IV[i % 8].rotate_left(i as u32) as i32));
        for (c, ch) in o.chunks_mut(128).enumerate() { let r = coins16(&k, &z, tweak(T_PRG, 1, stream, 16 * c as u64));
            for i in 0..16 { _mm512_storeu_si512(ch.as_mut_ptr().add(8 * i) as *mut _, r[i]); } } }
    o.truncate(n); o
}
/// n words from the hardware random source.
pub fn true_words(n: usize) -> Vec<u64> { (0..n).map(|_| { let mut x = 0; while unsafe { _rdseed64_step(&mut x) } == 0 {} x }).collect() }
/// Least nonce in m[7] such that h(t,k,m) has g low zero bits.
pub fn grind(t: u64, k: &Dg, m: &[u64; 8], g: u32) -> Option<u64> {
    use rayon::prelude::*;
    if g == 0 { return Some(0); }
    let mask = ((1u64 << g) - 1) as u32 as i32; assert!(g <= 30);
    let nt = rayon::current_num_threads() as u64; let ch = 1u64 << 13;
    let cap = 1u64 << (g + 8).min(32); // fails with probability e^-256 for g <= 24, e^-16 at g = 28 (public proofs only)
    for round in 0..cap.div_ceil(ch * nt) {
        let r = (0..nt).into_par_iter().filter_map(|w| unsafe {
            let kk = bcast(k); let mm: [i32; 16] = std::mem::transmute(*m); let mut mv: [V; 16] = std::array::from_fn(|i| _mm512_set1_epi32(mm[i]));
            let s = (round * nt + w) * ch;
            for n in (s..s + ch).step_by(16) { let (a, b) = tw16(n); mv[14] = a; mv[15] = b;
                let o = digest16(&kk, &mv, _mm512_set1_epi32(t as u32 as i32), _mm512_set1_epi32((t >> 32) as i32));
                let z = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32(mask));
                if z != 0 { return Some(n + z.trailing_zeros() as u64); } }
            None }).min();
        if let Some(n) = r { return (n < cap).then_some(n); }
    }
    None
}
/// Digest of a region's text: a chain of compressions that starts from its length.
pub fn region_digest(v: &[u64]) -> Dg { let mut d = [v.len() as u64, 0, 0, 0]; for (i, c) in v.chunks(8).enumerate() { d = h(tweak(T_SETUP, 12, 0, i as u64), &d, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))); } d }
