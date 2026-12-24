//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified ternary Merkle commitment.
use crate::field::*; use crate::hash::*;
use std::arch::x86_64::*;

/// dl = sl + tw*sh ; dh = dl + sh, over n words
#[inline(always)]
pub unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64);
    let mut i = 0;
    while i < n { let mk: u8 = if n - i >= 8 { 0xff } else { (1u8 << (n - i)) - 1 };
        let l = |o: usize| _mm_loadu_si128(sh.add(i + o) as *const __m128i);
        let (x0, x1, x2, x3) = (l(0), l(2), l(4), l(6));
        let mut e = [_mm_clmulepi64_si128(x0, t, 0), _mm_clmulepi64_si128(x1, t, 0), _mm_clmulepi64_si128(x2, t, 0), _mm_clmulepi64_si128(x3, t, 0),
                 _mm_clmulepi64_si128(x0, t, 1), _mm_clmulepi64_si128(x1, t, 1), _mm_clmulepi64_si128(x2, t, 1), _mm_clmulepi64_si128(x3, t, 1)];
        let p = std::hint::black_box(e.as_mut_ptr());
        let mk4 = |o: usize| { let a = _mm512_broadcast_i32x4(*p.add(o)); let a = _mm512_mask_broadcast_i32x4(a, 0x00f0, *p.add(o + 1));
            let a = _mm512_mask_broadcast_i32x4(a, 0x0f00, *p.add(o + 2)); _mm512_mask_broadcast_i32x4(a, 0xf000, *p.add(o + 3)) };
        let (a, b) = (mk4(0), mk4(4));
        let (lo, hi) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
        let u = _mm512_ternarylogic_epi64(_mm512_srli_epi64(hi, 63), _mm512_srli_epi64(hi, 61), _mm512_srli_epi64(hi, 60), 0x96);
        let hh = _mm512_xor_si512(hi, u);
        let u = _mm512_ternarylogic_epi64(_mm512_add_epi64(hh, hh), _mm512_slli_epi64(hh, 3), _mm512_slli_epi64(hh, 4), 0x96);
        let r = _mm512_xor_si512(_mm512_ternarylogic_epi64(lo, hh, u, 0x96), _mm512_maskz_loadu_epi64(mk, sl.add(i) as *const i64));
        let s = _mm512_xor_si512(r, _mm512_maskz_loadu_epi64(mk, sh.add(i) as *const i64));
        _mm512_mask_storeu_epi64(dl.add(i) as *mut i64, mk, r); _mm512_mask_storeu_epi64(dh.add(i) as *mut i64, mk, s);
        i += 8; }
}
/// Evaluate on points [x0, x0 + 2^m), skipping blocks at or beyond lim; tw = omega(x0 >> (m-1)) by table lookup.
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64) {
    if m == 0 { if dst as *const u64 != src { std::ptr::copy_nonoverlapping(src, dst, w); } return; }
    let h = w << (m - 1);
    bfly(dst, dst.add(h), src, src.add(h), h, omega_fast(x0 >> (m - 1)));
    if m == 1 { return; }
    ntt(dst, dst, w, m - 1, x0, lim); let x1 = x0 + (1 << (m - 1)); if x1 < lim { ntt(dst.add(h), dst.add(h), w, m - 1, x1, lim); }
}
#[inline(always)]
pub fn omega_fast(x: u64) -> u64 { static T: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    let t = T.get_or_init(|| (0..3 * 1024u64).map(|i| omega((i & 1023) << (10 * (i >> 10)))).collect());
    t[x as usize & 1023] ^ t[1024 + (x as usize >> 10 & 1023)] ^ t[2048 + (x as usize >> 20 & 1023)] }
/// prod_b s_b(x)^(p_b) for p < 2^m
pub fn tensor(x: u64, m: usize) -> Vec<u64> { let mut t = vec![1u64; 1 << m];
    for b in 0..m { let s = omega(x >> b); for i in 0..1 << b { t[i + (1 << b)] = kmul(t[i], s); } } t }

pub fn salts(seed: &Dg, x: u64) -> [Dg; 2] { unsafe { let (a, b) = tw16(tweak(T_PRG, 0, 0, x)); let r = compress16(&bcast(seed), &[_mm512_setzero_si512(); 16], a, b);
    let v: [u32; 16] = std::array::from_fn(|i| _mm512_cvtsi512_si32(r[i]) as u32); std::mem::transmute(v) } }
pub unsafe fn put16(o: &[V; 16], dst: *mut Dg) { let ix = _mm512_setr_epi32(0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120);
    for i in 0..8 { _mm512_i32scatter_epi32((dst as *mut i32).add(i) as *mut _, ix, o[i], 4); } }
unsafe fn get16(src: *const Dg, step: i32) -> [V; 8] { let ix = _mm512_mullo_epi32(_mm512_setr_epi32(0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120), _mm512_set1_epi32(step));
    std::array::from_fn(|i| _mm512_i32gather_epi32(ix, (src as *const i32).add(i) as *const _, 4)) }
/// out[i] = h3(t0+i; a[i*step], b[i*step], c[i*step])
pub fn nodes(src: [&[Dg]; 3], step: usize, t0: u64, out: &mut [Dg]) {
    let n = out.len() & !15;
    unsafe { for p in (0..n).step_by(16) { let g = |k: usize| get16(src[k].as_ptr().add(p * step), step as i32);
        let (k, a, b) = (g(0), g(1), g(2)); let (tl, th) = tw16(t0 + p as u64);
        put16(&compress16(&k, &std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }), tl, th), out.as_mut_ptr().add(p)); } }
    for i in n..out.len() { out[i] = h3(t0 + i as u64, &src[0][i * step], &src[1][i * step], &src[2][i * step]); }
}
/// Inverse of ntt on [x0, x0+2^m), in place.
pub unsafe fn intt(d: *mut u64, w: usize, m: usize, x0: u64) {
    if m == 0 { return; } let h = w << (m - 1);
    intt(d, w, m - 1, x0); intt(d.add(h), w, m - 1, x0 + (1 << (m - 1)));
    // (l,h) = (sl+t*sh, l+sh): sh = l+h, sl = l+t*sh
    for i in 0..h { *d.add(h + i) ^= *d.add(i); }
    let tw = omega_fast(x0 >> (m - 1)); if tw == 0 { return; }
    bfly(d, d.add(h), d, d.add(h), h, tw); for i in 0..h { *d.add(h + i) ^= *d.add(i); }
}
/// Leaf digests of points x0.. : salted form h(salt1; pre || col || salt2), unsalted form keyed by the first four words.
pub unsafe fn leaves(buf: *const u64, w: usize, level: u64, sp: Option<(&Dg, &Dg)>, x0: u64, out: &mut [Dg]) {
    let z = _mm512_setzero_si512();
    let ld = |p: usize, o: usize, n: usize| { let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
        let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, buf.add((p + l) * w + o) as *const i64)); transpose16(&mut m); m };
    for p in (0..out.len()).step_by(16) { let x = x0 + p as u64; let f = ld(p, 0, w.min(4)); let mut c0 = 0; let mut s2 = [z; 8];
        let mut st = if let Some((seed, pre)) = sp { let (a, b) = tw16(tweak(T_PRG, 0, 0, x)); let s = compress16(&bcast(seed), &[z; 16], a, b); let q = bcast(pre); s2 = std::array::from_fn(|i| s[8 + i]);
            let (a, b) = tw16(tweak(T_LEAF, level, 0, x)); c0 = 1;
            compress16(&std::array::from_fn(|i| s[i]), &std::array::from_fn(|i| if i < 8 { q[i] } else { f[i - 8] }), a, b) } else { f };
        let body = w.max(4) - 4; let nb = if sp.is_some() { (body + 4 + 7) / 8 } else { ((body + 7) / 8).max(1) };
        for c in 0..nb { let mut m = ld(p, 4 + 8 * c, body.saturating_sub(8 * c)); if c0 == 1 && c + 1 == nb { for i in 0..8 { m[8 + i] = s2[i]; } }
            let (a, b) = tw16(tweak(T_LEAF, level, (c + c0) as u64, x)); st = compress16(&std::array::from_fn(|i| st[i]), &m, a, b); }
        put16(&st, out.as_mut_ptr().add(p)); }
}
/// Encode msg (2^m positions of w words, +16 slack) on points [0,n) and return the leaf digests.
pub fn leaf_layer(msg: &[u64], w: usize, m: usize, n: usize, level: u64, sp: Option<(&Dg, &Dg)>, hi: &[u64]) -> Vec<Dg> {
    use rayon::prelude::*; assert!(m >= 4 && msg.len() >= (w << m) + 16);
    let mut l0 = vec![[0u64; 4]; (n + 15) & !15]; let lim = l0.len() as u64;
    l0.par_chunks_mut(1 << m).enumerate().for_each_init(|| vec![0u64; (w << m) + 16], |buf, (c, o)| unsafe {
        let x0 = (c as u64) << m; coset(buf, msg, w, m, x0, lim, hi); leaves(buf.as_ptr(), w, level, sp, x0, o); });
    l0.truncate(n); l0
}
/// As leaf_layer (unsalted), keeping the codeword.
pub fn leaf_keep(msg: &[u64], w: usize, m: usize, n: usize, level: u64) -> (Vec<Dg>, Vec<u64>) { let mut l0 = vec![[0u64; 4]; (n + 15) & !15]; let lim = l0.len() as u64; let mut cw = vec![0u64; (((n >> m) + 1) * w << m) + 16];
    for (c, o) in l0.chunks_mut(1 << m).enumerate() { unsafe { let b = cw.as_mut_ptr().add(c * w << m); let x0 = (c as u64) << m; ntt(b, msg.as_ptr(), w, m, x0, lim); leaves(b, w, level, None, x0, o); } }
    l0.truncate(n); (l0, cw) }
/// Evaluate on one coset; the last row has extra coefficients hi at indices 2^m..
pub unsafe fn coset(buf: &mut [u64], msg: &[u64], w: usize, m: usize, x0: u64, lim: u64, hi: &[u64]) {
    if hi.is_empty() { return ntt(buf.as_mut_ptr(), msg.as_ptr(), w, m, x0, lim); }
    buf[..w << m].copy_from_slice(&msg[..w << m]); let s = omega(x0 >> m); for (i, v) in hi.iter().enumerate() { buf[i * w + w - 1] ^= kmul(s, *v); }
    ntt(buf.as_mut_ptr(), buf.as_ptr(), w, m, x0, lim) }
/// e ternary layers above l0 (len divisible by 3^e); layer index starts at s0.
pub fn tern(l0: Vec<Dg>, e: usize, level: u64, s0: u64) -> Vec<Vec<Dg>> { let mut lv = vec![l0];
    for s in 0..e { let c = lv.last().unwrap(); assert!(c.len() % 3 == 0); let mut up = vec![[0; 4]; c.len() / 3];
        nodes([&c[..], &c[1..], &c[2..]], 3, tweak(T_NODE, level, s0 + s as u64, 0), &mut up); lv.push(up); } lv }
pub fn tpath(lv: &[Vec<Dg>], mut x: usize) -> Vec<Dg> { let mut o = vec![];
    for l in &lv[..lv.len() - 1] { let b = x / 3 * 3; for k in b..b + 3 { if k != x { o.push(l[k]); } } x /= 3; } o }
/// The codeword column at the point whose tensor is tn.
pub fn column(msg: &[u64], w: usize, tn: &[u64]) -> Vec<u64> { unsafe {
    let mut o = vec![0u64; (w + 7) & !7];
    for c in (0..w).step_by(8) { let mut a = [_mm_setzero_si128(); 8];
        for (p, &t) in tn.iter().enumerate() { let t = _mm_cvtsi64_si128(t as i64); let q = msg.as_ptr().add(p * w + c);
            for i in 0..4 { let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128(x, t, 0)); a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128(x, t, 1)); } }
        for i in 0..8 { o[c + i] = kred(a[i]); } }
    o.truncate(w); o } }
