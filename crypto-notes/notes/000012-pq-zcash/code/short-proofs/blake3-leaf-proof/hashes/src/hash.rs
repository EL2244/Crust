//! h_t(in): one call of the selected hash, NI words to DW words, tweak t < 2^56.
//! b3: XOF block t of keyed BLAKE3; b2s / b2b: BLAKE2 with the first input words in salt|personal and t in node_offset (and leaf_length);
//! k24 / k12: SHAKE256 / TurboSHAKE256 of in | t (135 bytes); sha: raw SHA-256 compression (cv, 56 bytes | t). Feature p2 needs b2b, k24 or k12.
//! The options exist to compare what each hash costs in a circuit (see ../../README.md).
use std::arch::x86_64::*;
const KC: bool = cfg!(any(feature = "k24", feature = "k12")); const B2B: bool = cfg!(feature = "b2b"); const B2S: bool = cfg!(feature = "b2s"); const SHA: bool = cfg!(feature = "sha");
#[cfg(any(feature = "k24", feature = "k12", feature = "b2b"))] pub type U = u64;
#[cfg(not(any(feature = "k24", feature = "k12", feature = "b2b")))] pub type U = u32;
pub const WB: usize = U::BITS as usize; pub const PW: usize = 64 / WB; pub const LN: usize = 512 / WB;
pub const DW: usize = if cfg!(feature = "p2") { 6 } else { 4 };
pub const NI: usize = if KC { 16 } else if B2B { 20 } else if B2S { 10 } else if SHA { 11 } else { 12 };
pub const MW: usize = NI - DW; pub const AR: usize = if NI / DW > 4 { 4 } else { NI / DW };
const KR: usize = if cfg!(feature = "k12") { 12 } else { 24 };
/// committed core words
pub const CW: usize = if KC { 25 * (KR - 1) + DW } else if B2B { 576 } else if B2S { 240 } else if SHA { 364 } else { 168 };
pub type Dg = [u64; DW]; pub type Seed = [u64; 4];
pub trait M { type W: Clone; fn k(&self, c: u64) -> Self::W; fn xor(&self, a: &Self::W, b: &Self::W) -> Self::W; fn ror(&self, a: &Self::W, n: u32) -> Self::W; fn shr(&self, a: &Self::W, n: u32) -> Self::W; fn shl(&self, a: &Self::W, n: u32) -> Self::W;
    /// (a & b) ^ c
    fn andx(&mut self, a: &Self::W, b: &Self::W, c: &Self::W) -> Self::W; fn add(&mut self, a: &Self::W, b: &Self::W) -> Self::W;
    #[inline(always)] fn sum(&mut self, v: &[&Self::W]) -> Self::W { let (mut s, mut y) = (v[0].clone(), v[1].clone());
        for m in &v[2..] { let (p, q) = (self.xor(&s, m), self.xor(&y, m)); let j = self.andx(&p, &q, m); s = self.xor(&p, &y); y = self.shl(&j, 1); } self.add(&s, &y) } }
macro_rules! rep { ($i:ident in $($n:literal)*; $b:block) => { $({ const $i: usize = $n; $b })* } }
const SIG: [[usize; 16]; 10] = [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
    [2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]];
const IV64: [u64; 8] = [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179];
const fn rcs() -> [u64; 24] { let mut o = [0; 24]; let mut r = 1u8; let mut i = 0; while i < 24 { let mut j = 0; while j < 7 { if r & 1 == 1 { o[i] |= 1 << ((1 << j) - 1); } r = if r & 0x80 != 0 { (r << 1) ^ 0x71 } else { r << 1 }; j += 1; } i += 1; } o }
const RC: [u64; 24] = rcs(); const RHO: [u32; 25] = [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];
const fn shak() -> [u64; 64] { let mut o = [0; 64]; let (mut n, mut p) = (0, 2u128); while n < 64 { let mut d = 2; while p % d != 0 { d += 1; }
    if d == p { let mut x = 0u128; let mut b = 36; while b > 0 { b -= 1; let y = x | 1 << b; if y * y * y <= p << 96 { x = y; } } o[n] = x as u32 as u64; n += 1; } p += 1; } o }
const SK: [u64; 64] = shak();
#[inline(always)]
pub fn core<X: M>(x: &mut X, inp: &[X::W; NI * PW], t: &[X::W; PW]) -> [X::W; DW * PW] {
    if KC { let mut a: [X::W; 25] = std::array::from_fn(|i| if i < 16 { inp[i].clone() } else if i == 16 { x.xor(&t[0], &x.k(0x9f << 56)) } else { x.k(0) });
        for r in 24 - KR..24 { let c: [X::W; 5] = std::array::from_fn(|i| x.xor(&x.xor(&x.xor(&a[i], &a[i + 5]), &a[i + 10]), &x.xor(&a[i + 15], &a[i + 20])));
            let d: [X::W; 5] = std::array::from_fn(|i| x.xor(&c[(i + 4) % 5], &x.ror(&c[(i + 1) % 5], 63))); let mut b = a.clone();
            rep!(I in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24; { b[I / 5 + 5 * ((2 * (I % 5) + 3 * (I / 5)) % 5)] = x.ror(&x.xor(&a[I], &d[I % 5]), (64 - RHO[I]) % 64); });
            rep!(I in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24; { if r < 23 || I < DW { let (p, q) = (&b[I / 5 * 5 + (I + 1) % 5], &b[I / 5 * 5 + (I + 2) % 5]); let u = x.xor(&b[I], q); a[I] = x.andx(p, q, &u); } });
            a[0] = x.xor(&a[0], &x.k(RC[r])); }
        return std::array::from_fn(|i| a[i].clone()); }
    if SHA { let mut w: [X::W; 16] = std::array::from_fn(|i| if i < 14 { inp[8 + i].clone() } else { t[(i - 14) % PW].clone() }); let mut s: [X::W; 8] = std::array::from_fn(|i| inp[i].clone());
        for o in 0..4 { rep!(I in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; {
            if o > 0 { let (p, q) = (&w[(I + 1) % 16], &w[(I + 14) % 16]); let s0 = x.xor(&x.xor(&x.ror(p, 7), &x.ror(p, 18)), &x.shr(p, 3)); let s1 = x.xor(&x.xor(&x.ror(q, 17), &x.ror(q, 19)), &x.shr(q, 10));
                w[I] = x.sum(&[&w[I], &w[(I + 9) % 16], &s0, &s1]); }
            let g = |j: usize| (j + 16 - I) % 8; let (a, e) = (&s[g(0)], &s[g(4)]);
            let s1 = x.xor(&x.xor(&x.ror(e, 6), &x.ror(e, 11)), &x.ror(e, 25)); let s0 = x.xor(&x.xor(&x.ror(a, 2), &x.ror(a, 13)), &x.ror(a, 22));
            let u = x.xor(&s[g(5)], &s[g(6)]); let ch = x.andx(e, &u, &s[g(6)]); let (u, v) = (x.xor(a, &s[g(1)]), x.xor(&s[g(2)], &s[g(1)])); let mj = x.andx(&u, &v, &s[g(1)]);
            let k = x.k(SK[16 * o + I]); let t1 = x.sum(&[&s[g(7)], &k, &w[I], &ch, &s1]); s[g(3)] = x.add(&s[g(3)], &t1); s[g(7)] = x.sum(&[&t1, &mj, &s0]); }); }
        return std::array::from_fn(|i| x.add(&s[i % 8], &inp[i])); }
    let b2 = B2B || B2S; let iv = |i: usize| IV64[i] >> (64 - WB); let mo = if b2 { 4 } else { 8 };
    let h: [X::W; 8] = std::array::from_fn(|i| if !b2 { inp[i].clone() } else if i == 0 { x.k(iv(0) ^ 0x01010000 ^ (8 * DW as u64)) } else if i <= PW { x.xor(&x.k(iv(i)), &t[PW - i]) } else if i < 4 { x.k(iv(i)) } else { x.xor(&x.k(iv(i)), &inp[i - 4]) });
    let mut v: [X::W; 16] = std::array::from_fn(|i| if i < 8 { h[i].clone() } else if i < 12 { x.k(iv(i - 8)) } else if b2 { x.k(iv(i - 8) ^ [2 * WB as u64, 0, !0, 0][i - 12]) } else if i < 14 { t[(i - 12) % PW].clone() } else { x.k([64, 27][i - 14]) });
    const ROT: [u32; 4] = if B2B { [32, 24, 16, 63] } else { [16, 12, 8, 7] };
    rep!(R in 0 1 2 3 4 5 6 7 8 9 10 11; { if R < if B2B { 12 } else if B2S { 10 } else { 7 } { rep!(G in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; { let [a, b, c, d] = GI[G / 2];
        v[a] = x.sum(&[&v[a], &v[b], &inp[(mo + if b2 { SIG[R % 10][G] } else { SCHED[R % 7][G] }) % (NI * PW)]]); v[d] = x.ror(&x.xor(&v[d], &v[a]), ROT[G % 2 * 2]);
        v[c] = x.add(&v[c], &v[d]); v[b] = x.ror(&x.xor(&v[b], &v[c]), ROT[G % 2 * 2 + 1]); }); } });
    std::array::from_fn(|i| { let o = x.xor(&v[i % 8], &v[i % 8 + 8]); if b2 { x.xor(&o, &h[i % 8]) } else { o } })
}
struct Sc; struct Simd;
impl M for Sc { type W = U; #[inline(always)] fn k(&self, c: u64) -> U { c as U } #[inline(always)] fn xor(&self, a: &U, b: &U) -> U { a ^ b } #[inline(always)] fn ror(&self, a: &U, n: u32) -> U { a.rotate_right(n) }
    #[inline(always)] fn shr(&self, a: &U, n: u32) -> U { a >> n } #[inline(always)] fn shl(&self, a: &U, n: u32) -> U { a << n } #[inline(always)] fn andx(&mut self, a: &U, b: &U, c: &U) -> U { a & b ^ c }
    #[inline(always)] fn add(&mut self, a: &U, b: &U) -> U { a.wrapping_add(*b) } #[inline(always)] fn sum(&mut self, v: &[&U]) -> U { v.iter().fold(0, |s, x| s.wrapping_add(**x)) } }
impl M for Simd { type W = V;
    #[inline(always)] fn k(&self, c: u64) -> V { unsafe { if WB == 64 { _mm512_set1_epi64(c as i64) } else { _mm512_set1_epi32(c as i32) } } } #[inline(always)] fn xor(&self, a: &V, b: &V) -> V { unsafe { _mm512_xor_si512(*a, *b) } }
    #[inline(always)] fn ror(&self, a: &V, n: u32) -> V { unsafe { if WB == 64 { _mm512_rorv_epi64(*a, self.k(n as u64)) } else { _mm512_rorv_epi32(*a, self.k(n as u64)) } } }
    #[inline(always)] fn shr(&self, a: &V, n: u32) -> V { unsafe { _mm512_srlv_epi32(*a, self.k(n as u64)) } } fn shl(&self, _: &V, _: u32) -> V { unreachable!() }
    #[inline(always)] fn andx(&mut self, a: &V, b: &V, c: &V) -> V { unsafe { _mm512_ternarylogic_epi64(*c, *a, *b, 0x78) } }
    #[inline(always)] fn add(&mut self, a: &V, b: &V) -> V { unsafe { if WB == 64 { _mm512_add_epi64(*a, *b) } else { _mm512_add_epi32(*a, *b) } } }
    #[inline(always)] fn sum(&mut self, v: &[&V]) -> V { let mut s = *v[0]; for x in v[1..].iter().rev() { s = self.add(&s, x); } s } }
pub fn h(t: u64, inp: &[u64; NI]) -> Dg { unsafe { std::mem::transmute(core(&mut Sc, &std::mem::transmute(*inp), &std::mem::transmute(t))) } }
/// h of up to NI words, zero padded
pub fn hp(t: u64, w: &[u64]) -> Dg { h(t, &std::array::from_fn(|i| *w.get(i).unwrap_or(&0))) }
pub fn chain(t: u64, w: &[u64]) -> Dg { let mut s: Dg = w[..DW].try_into().unwrap(); for (i, c) in w[DW..].chunks(MW).enumerate() { s = hp(t + i as u64, &[&s[..], c].concat()); } s }
/// LN calls with tweaks t + lane * step
#[inline(never)] pub unsafe fn hv(t: u64, step: u64, inp: &[V; NI * PW]) -> [V; DW * PW] { core(&mut Simd, inp, &ctr(t, step)) }
#[inline(always)] pub unsafe fn ctr(t: u64, step: u64) -> [V; PW] { let l: [U; LN] = std::array::from_fn(|i| (i as u64 * step) as U); std::array::from_fn(|i| if i == 0 { Simd.add(&Simd.k(t), &std::mem::transmute(l)) } else { Simd.k(t >> 32) }) }
/// transpose LN rows of 64 bytes
#[inline(always)] pub unsafe fn transpose(x: &mut [V; LN]) { if LN == 16 { transpose16(&mut *(x as *mut _ as *mut [V; 16])); } else { let mut b = *x;
    for i in 0..4 { b[2 * i] = _mm512_unpacklo_epi64(x[2 * i], x[2 * i + 1]); b[2 * i + 1] = _mm512_unpackhi_epi64(x[2 * i], x[2 * i + 1]); }
    for i in 0..2 { let l0 = _mm512_shuffle_i32x4(b[i], b[2 + i], 0x88); let h0 = _mm512_shuffle_i32x4(b[i], b[2 + i], 0xdd); let l1 = _mm512_shuffle_i32x4(b[4 + i], b[6 + i], 0x88); let h1 = _mm512_shuffle_i32x4(b[4 + i], b[6 + i], 0xdd);
        x[i] = _mm512_shuffle_i32x4(l0, l1, 0x88); x[4 + i] = _mm512_shuffle_i32x4(l0, l1, 0xdd); x[2 + i] = _mm512_shuffle_i32x4(h0, h1, 0x88); x[6 + i] = _mm512_shuffle_i32x4(h0, h1, 0xdd); } } }
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const GI: [[usize; 4]; 8] = [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
pub const T_TR: u64 = 1; pub const T_LEAF: u64 = 2; pub const T_NODE: u64 = 3; pub const T_ROOT: u64 = 4; pub const T_PRG: u64 = 5; pub const T_ACC: u64 = 6; pub const T_HDR: u64 = 7; pub const T_APP: u64 = 8;
/// tweak = tag(4) | level(4) | step(10) | index(38). Unlike the main prover's, it has no shape field, so all shapes share their tweaks; this crate only measures costs.
pub const fn tweak(tag: u64, level: u64, step: u64, idx: u64) -> u64 { tag << 52 | level << 48 | step << 38 | idx }
const fn sched() -> [[usize; 16]; 7] { let mut s = [[0; 16]; 7]; let mut i = 0; while i < 16 { s[0][i] = i; i += 1; }
    let mut r = 1; while r < 7 { let mut i = 0; while i < 16 { s[r][i] = s[r - 1][PERM[i]]; i += 1; } r += 1; } s }
pub const SCHED: [[usize; 16]; 7] = sched();

pub type V = __m512i;
/// 16 BLAKE3 compressions for the prover's PRG; returns all 16 output words (the XOF block).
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
pub unsafe fn bcast(k: &Seed) -> [V; 8] { let k: [i32; 8] = std::mem::transmute(*k); std::array::from_fn(|i| _mm512_set1_epi32(k[i])) }
/// n pseudorandom words from a seed (prover randomness).
pub fn prg(seed: &Seed, stream: u64, n: usize) -> Vec<u64> {
    let mut o = vec![0u64; (n + 127) / 128 * 128];
    unsafe { let k = bcast(seed); let z = [_mm512_setzero_si512(); 16];
        for (c, ch) in o.chunks_mut(128).enumerate() { let (a, b) = tw16(tweak(T_PRG, 1, stream, 16 * c as u64)); let r = compress16(&k, &z, a, b);
            for i in 0..16 { _mm512_storeu_si512(ch.as_mut_ptr().add(8 * i) as *mut _, r[i]); } } }
    o.truncate(n); o
}
/// Least nonce in the last word such that h(t,m) has g low zero bits.
pub fn grind(t: u64, m: &[u64; NI], g: u32) -> u64 {
    use rayon::prelude::*;
    if g == 0 { return 0; }
    let mask = (1u64 << g) - 1; assert!(g <= 30);
    let nt = rayon::current_num_threads() as u64; let ch = 1u64 << 13;
    for round in 0.. {
        let r = (0..nt).into_par_iter().filter_map(|w| unsafe {
            let mm: [U; NI * PW] = std::mem::transmute(*m); let mut mv: [V; NI * PW] = std::array::from_fn(|i| Simd.k(mm[i] as u64));
            let s = (round * nt + w) * ch;
            for n in (s..s + ch).step_by(LN) { mv[(NI - 1) * PW..].copy_from_slice(&ctr(n, 1)); let o = hv(t, 0, &mv);
                let z = if WB == 64 { _mm512_testn_epi64_mask(o[0], Simd.k(mask)) as u16 } else { _mm512_testn_epi32_mask(o[0], Simd.k(mask)) };
                if z != 0 { return Some(n + z.trailing_zeros() as u64); } }
            None }).min();
        if let Some(n) = r { return n; }
    }
    unreachable!()
}
