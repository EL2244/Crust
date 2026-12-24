//! Step 0: the trace and the level-0 oracle.
//!
//! Rows are taken 32 at a time, a *strip*, so that one vector holds one symbol of each row and is one message block of a leaf.
//! The trace is also stored *sliced* for the embedded round: for a pair of values of e (e_in = 2 m, 2 m + 1) and a 32-bit word of the block,
//! vector j holds in byte 32 n + (b xor 7) the bit b of the eight blocks 8 j, ..., 8 j + 7 with e_in = 2 m + n.
use crate::{bases::*, bitmap::*, block::*, buf::Buf, circuit::*, f8::*, shape::*, transcript::*, Dg};
use base::hash::{compress16, transpose16};
use std::arch::x86_64::*;
pub const NW: usize = 4 * SLOTS;
/// vectors per word, and per pair, in the sliced trace
pub const WORD: usize = 128; pub const PAIR: usize = NW * WORD;
const STRIDE: usize = 258;
#[inline(always)] pub fn gm(a: V, b: V) -> V { unsafe { _mm512_gf2p8mul_epi8(a, b) } }
/// omega_x, x < 256, in every byte
pub fn g_twiddles() -> &'static [u64; 256] { static T: std::sync::OnceLock<[u64; 256]> = std::sync::OnceLock::new(); T.get_or_init(|| std::array::from_fn(|x| omega_h(x) as u64 * 0x0101010101010101)) }
/// The two byte patterns that multiply a symbol by t: one for the symbol and one for the symbol with its bytes swapped.
pub fn h_twiddle(t: u16) -> [u32; 2] { let (a, b) = (t as u8, (t >> 8) as u8); [(a as u32 | ((a ^ b) as u32) << 8) * 0x10001, (gmul(b, omega_h(128) as u8) as u32 | (b as u32) << 8) * 0x10001] }
#[inline(always)] pub fn hm(x: V, t: &[u32; 2]) -> [V; 2] { unsafe { [gm(x, _mm512_set1_epi32(t[0] as i32)), gm(_mm512_shldi_epi16(x, x, 8), _mm512_set1_epi32(t[1] as i32))] } }
/// One layer on registers: $f(i, i + s, p) for the butterflies of each block p.
#[macro_export] macro_rules! layer { ($f:expr, $s:literal, [$($p:literal),*]) => { $( for i in $p..$p + $s { $f(i, i + $s, $p); } )* } }
#[macro_export] macro_rules! down16 { ($f:expr) => { layer!(|a, b, p| $f(a, b, p, 3), 8, [0]); layer!(|a, b, p| $f(a, b, p, 2), 4, [0, 8]); layer!(|a, b, p| $f(a, b, p, 1), 2, [0, 4, 8, 12]); layer!(|a, b, p| $f(a, b, p, 0), 1, [0, 2, 4, 6, 8, 10, 12, 14]); } }
#[macro_export] macro_rules! up16 { ($f:expr) => { layer!(|a, b, p| $f(a, b, p, 0), 1, [0, 2, 4, 6, 8, 10, 12, 14]); layer!(|a, b, p| $f(a, b, p, 1), 2, [0, 4, 8, 12]); layer!(|a, b, p| $f(a, b, p, 2), 4, [0, 8]); layer!(|a, b, p| $f(a, b, p, 3), 8, [0]); } }

/// The words of 16 consecutive blocks. The output words go back into the table.
#[inline(never)] unsafe fn trace16(w: *mut u64, o: &mut [V; NW]) {
    for part in 0..5 { let mut m: [V; 16] = std::array::from_fn(|i| _mm512_loadu_si512(w.add(WORDS * i + 8 * part) as _)); transpose16(&mut m); o[4 * WIRED + 16 * part..][..16].copy_from_slice(&m); }
    let lo = _mm512_set1_epi32(255);
    let mut v: [V; 16] = std::array::from_fn(|i| match i { 0..=7 => o[4 * S_CV + i], 8..=11 => _mm512_set1_epi32(IV[i - 8] as i32), 12 | 13 => o[4 * S_CTR + i - 12], _ => _mm512_and_si512(o[4 * S_CTR + i - 12], lo) });
    macro_rules! add { ($q:expr, $x:expr, $y:expr) => {{ let (x, y) = ($x, $y); let s = _mm512_add_epi32(x, y); o[$q] = _mm512_ternarylogic_epi64(x, y, s, 0xd4); $x = s; }} }
    macro_rules! g { ($h:literal, $c:literal) => {{ const W: ([usize; 4], [usize; 2]) = wires($h, $c); let ([a, b, c, d], m) = W; let q = 24 * $h + $c;
        add!(q, v[a], v[b]); add!(q + 4, v[a], o[4 * S_MSG + m[0]]); v[d] = _mm512_ror_epi32(x2(v[d], v[a]), 16); add!(q + 8, v[c], v[d]); v[b] = _mm512_ror_epi32(x2(v[b], v[c]), 12);
        add!(q + 12, v[a], v[b]); add!(q + 16, v[a], o[4 * S_MSG + m[1]]); v[d] = _mm512_ror_epi32(x2(v[d], v[a]), 8); add!(q + 20, v[c], v[d]); v[b] = _mm512_ror_epi32(x2(v[b], v[c]), 7); }} }
    macro_rules! half { ($($h:literal),*) => { $( g!($h, 0); g!($h, 1); g!($h, 2); g!($h, 3); )* } }
    half!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13);
    for i in 0..8 { o[4 * S_OUT + i] = x2(v[i], v[i + 8]); }
    let mut m: [V; 16] = o[4 * S_CUR..][..16].try_into().unwrap(); transpose16(&mut m); for i in 0..16 { _mm512_storeu_si512(w.add(WORDS * i + W_CUR) as _, m[i]); } }

/// The layers above 8 for one value of the low eight bits of p: a holds the coefficients, padded with zeros to 16 N, and o receives the values.
#[inline(never)] unsafe fn top<const N: usize>(a: &[V; 128], o: *mut V, nout: usize) { let t = g_twiddles(); let mut b = [zero(); 128];
    for x0 in (0..nout).step_by(16 * N) {
        for j in 0..16 { let mut r: [V; 8] = std::array::from_fn(|k| if k < N { a[j + 16 * k] } else { zero() });
            let mut f = |l: usize, h: usize, p: usize, s: usize| { r[l] = x2(r[l], gm(r[h], bc(t[(x0 / 16 + p) >> s]))); r[h] = x2(r[h], r[l]); };
            match N { 8 => { layer!(|a, b, p| f(a, b, p, 2), 4, [0]); layer!(|a, b, p| f(a, b, p, 1), 2, [0, 4]); layer!(|a, b, p| f(a, b, p, 0), 1, [0, 2, 4, 6]); }
                4 => { layer!(|a, b, p| f(a, b, p, 1), 2, [0]); layer!(|a, b, p| f(a, b, p, 0), 1, [0, 2]); } 2 => { layer!(|a, b, p| f(a, b, p, 0), 1, [0]); } _ => {} }
            for k in 0..N { b[j + 16 * k] = r[k]; } }
        for k in 0..N { let x = x0 + 16 * k; if x >= nout { break; } let mut r: [V; 16] = b[16 * k..][..16].try_into().unwrap(); let t = t.as_ptr();
            let mut f = |l: usize, h: usize, p: usize, s: usize| { r[l] = x2(r[l], gm(r[h], bc(*t.add((x + p) >> s)))); r[h] = x2(r[h], r[l]); };
            down16!(f); for i in 0..16 { *o.add((x + i) * STRIDE) = r[i]; _mm_prefetch(o.add((x + i) * STRIDE + 2) as _, _MM_HINT_ET1); } } } }
/// The twiddles of the low eight layers: entry (128 >> j) + (p >> (j + 1)) of run c is omega at (256 c + p) >> j.
pub fn low_twiddles(n: usize) -> Vec<[[u32; 2]; 256]> { (0..n / 256).map(|c| std::array::from_fn(|i| if i == 0 { [0; 2] } else { let j = i.leading_zeros() as usize - 56; h_twiddle(omega_h((256 * c >> j) + 2 * (i - (128 >> j)))) })).collect() }
/// The low eight layers on a run of 256 positions, then one more call of each leaf's chain.
#[inline(never)] unsafe fn low(x: *mut V, t: &[[u32; 2]; 256], cw: *mut V, st: *mut [V; 8], first: usize, hi: u32) {
    for o in 0..16 { let mut r: [V; 16] = std::array::from_fn(|k| *x.add(o + 16 * k));
        let mut f = |l: usize, h: usize, p: usize, s: usize| { let m = hm(r[h], &t[(8 >> s) + (p >> (s + 1))]); r[l] = x3(r[l], m[0], m[1]); r[h] = x2(r[h], r[l]); };
        down16!(f); for k in 0..16 { *x.add(o + 16 * k) = r[k]; } }
    for g in 0..16 { let mut r: [V; 16] = std::array::from_fn(|k| *x.add(16 * g + k)); let t = t.as_ptr();
        let mut f = |l: usize, h: usize, p: usize, s: usize| { let m = hm(r[h], &*t.add((128 >> s) + ((16 * g + p) >> (s + 1)))); r[l] = x3(r[l], m[0], m[1]); r[h] = x2(r[h], r[l]); };
        down16!(f); for k in 0..16 { _mm512_stream_si512(cw.add(16 * g + k) as _, r[k]); _mm_prefetch(x.add(STRIDE + 16 * g + k) as _, _MM_HINT_T1); }
        for k in 0..8 { _mm_prefetch((st.wrapping_add(16 + g) as *const V).wrapping_add(k) as _, _MM_HINT_T1); }
        transpose16(&mut r); let s = &mut *st.add(g);
        let ix = _mm512_add_epi32(_mm512_set1_epi32((first + 16 * g) as i32), _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
        let h = compress16(s, &r, ix, _mm512_set1_epi32(hi as i32)); s.copy_from_slice(&h[..8]); } }

pub struct Level0 { pub sliced: Buf<V>, code: Buf<V>, strip: Buf<V>, state: Buf<[V; 8]>, words: Buf<[V; NW]>, pub twiddles: Vec<[[u32; 2]; 256]>, n: usize }
impl Level0 {
    pub fn new(sh: &Shape) -> Level0 { let n = sh.n(0); assert!(sh.ups <= 3);
        Level0 { sliced: Buf::new(PAIR << (sh.tau() + 1)), code: Buf::new(n * sh.rows() / 32), strip: Buf::new((n / 256 + 16) * STRIDE), state: Buf::new(n / 16), words: Buf::new(4), twiddles: low_twiddles(n), n } }
    /// Builds the trace and returns the leaves. For tests, `flip` = (block, bit, rows only) changes one bit of the trace, everywhere or in the committed rows alone.
    pub fn commit(&mut self, sh: &Shape, tw: Tweaks, w: &mut [u64], flip: Option<(usize, usize, bool)>) -> Vec<Dg> { unsafe {
        let (ups, kap, tau, n) = (sh.ups, sh.kap, sh.tau(), self.n); let nz = SLOTS >> (3 - ups); assert_eq!(w.len(), WORDS * sh.blocks());
        let pw = [0, 1].map(|u| bytes(|i| if i % 2 == 0 { i + u } else { 0 }));                         // symbol u of 32 rows
        let pb = [0, 1].map(|u| bytes(|i| 64 * (i / 32) + 4 * (8 * u + 7 - i % 8) + i / 8 % 4));         // lane (n, k): byte k of eight blocks
        let mut a = [zero(); 128]; self.state.fill([zero(); 8]);
        for s in 0..sh.rows() / 32 { let (lo, b0) = (s >> 5, 32 * (s & 31));
            for pair in 0..2usize << ups { let (m, hi) = (pair & 1, pair >> 1); let tile = lo + (hi << kap); let r = &mut self.words[..];
                for i in 0..4 { let blk = b0 + 16 * (i & 1) + 1024 * (tile + ((2 * m + i / 2) << tau)); trace16(w.as_mut_ptr().add(WORDS * blk), &mut r[i]); }
                let mut hook = |r: &mut [[V; NW]], late: bool| if let Some((b, y, rows)) = flip { if rows == late && b >> 5 & 31 == s & 31 && (b >> 10) % (1 << tau) == tile && b >> (11 + tau) == m {
                    (*(r[(b >> 4 & 1) + 2 * (b >> (10 + tau) & 1)].as_mut_ptr() as *mut [u32; 16]).add(y / 32))[b % 16] ^= 1 << (y % 32); if !rows && y >= 128 * WIRED { w[WORDS * b + y / 64 - 2 * WIRED] ^= 1 << (y % 64); } } };
                hook(r, false);
                let o = self.sliced.as_mut_ptr().add(PAIR * (2 * tile + m) + b0 / 8);
                for q in 0..NW { for g in 0..4 { _mm512_stream_si512(o.add(WORD * q + g) as _, _mm512_gf2p8affine_epi64_epi8(bc(0x0102040810204080), _mm512_permutex2var_epi8(r[g / 2][q], pb[g & 1], r[2 + g / 2][q]), 0)); } }
                hook(r, true);
                for k in 0..16 << (3 - ups) { let (u, c, nn, sl) = (k & 1, k >> 1 & 3, k >> 3 & 1, k >> 4);
                    for ph in 0..nz { let q = 4 * (sl + (ph << (3 - ups))) + c; a[ph] = _mm512_permutex2var_epi16(r[2 * nn][q], pw[u], r[2 * nn + 1][q]); }
                    let o = self.strip.as_mut_ptr().add(u + 2 * c + 8 * (2 * m + nn) + 32 * hi + (sl << (5 + ups)));
                    match ups { 3 => top::<8>(&a, o, n / 256), 2 => top::<4>(&a, o, n / 256), 1 => top::<2>(&a, o, n / 256), _ => top::<1>(&a, o, n / 256) } } }
            for c in 0..n / 256 { low(self.strip.as_mut_ptr().add(STRIDE * c), &self.twiddles[c], self.code.as_mut_ptr().add(n * s + 256 * c), self.state.as_mut_ptr().add(16 * c), 256 * c, (tw.at(LEAF, 0, s, 0) >> 32) as u32); } }
        _mm_sfence(); self.state.iter().flat_map(|s| digests(s)).collect() } }
    pub fn column(&self, x: usize, o: &mut Vec<u64>) { for s in self.code.chunks(self.n) { o.extend(unsafe { std::mem::transmute::<V, [u64; 8]>(s[x]) }); } }
}
