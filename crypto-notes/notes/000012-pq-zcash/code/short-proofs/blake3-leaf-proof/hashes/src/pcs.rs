//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified Merkle commitment of arity up to AR.
use crate::field::*; use crate::hash::*;
use rayon::prelude::*;
use std::arch::x86_64::*;

/// dl = sl + tw*sh ; dh = dl + sh, over n words
#[inline(always)]
unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64); let mut i = 0;
    while i + 4 <= n { let r = _mm256_xor_si256(mul4(sh.add(i), t), _mm256_loadu_si256(sl.add(i) as *const _)); let s = _mm256_xor_si256(r, _mm256_loadu_si256(sh.add(i) as *const _));
        _mm256_storeu_si256(dl.add(i) as *mut _, r); _mm256_storeu_si256(dh.add(i) as *mut _, s); i += 4; }
    while i < n { let h = *sh.add(i); let r = *sl.add(i) ^ kmul(h, tw); *dl.add(i) = r; *dh.add(i) = r ^ h; i += 1; }
}
#[inline(always)]
unsafe fn mul4(p: *const u64, t: __m128i) -> __m256i {
    let (x0, x1) = (_mm_loadu_si128(p as *const __m128i), _mm_loadu_si128(p.add(2) as *const __m128i));
    let a = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 0), _mm_clmulepi64_si128(x0, t, 0)); let b = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 1), _mm_clmulepi64_si128(x0, t, 1));
    let (lo, hi) = (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b));
    let h = _mm256_ternarylogic_epi64(hi, _mm256_srli_epi64(hi, 61), _mm256_srli_epi64(hi, 60), 0x96);
    _mm256_ternarylogic_epi64(_mm256_ternarylogic_epi64(lo, h, _mm256_add_epi64(h, h), 0x96), _mm256_slli_epi64(h, 3), _mm256_slli_epi64(h, 4), 0x96)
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
    for b in 0..m { let s = omega(x >> b); if b < 2 { for i in 0..1 << b { t[i + (1 << b)] = kmul(t[i], s); } } else { unsafe { let (s, p) = (_mm_cvtsi64_si128(s as i64), t.as_mut_ptr());
        for i in (0..1 << b).step_by(4) { _mm256_storeu_si256(p.add(i + (1 << b)) as *mut _, mul4(p.add(i), s)); } } } } t }

/// Leaf format: w data words; either a DW-word salt before the data, or ns coset words s (hashed string s | data + T s), or plain.
#[derive(Clone, Copy)] pub struct Fmt { pub level: u64, pub w: usize, pub salt: bool, pub ns: usize, pub bin: bool }
impl Fmt { pub fn total(&self) -> usize { self.w + self.ns + DW * self.salt as usize }
    pub fn blocks(&self) -> usize { ((self.total().max(DW) - DW + MW - 1) / MW).max(1) } }
/// The hashed string of a level-0 leaf; T[q][k] = a[q + k].
#[inline(always)] pub unsafe fn dress(f: Fmt, a: &[u64], s: &[u64; 16], data: *const u64, o: *mut u64) { let n = f.total() - f.w; std::ptr::copy_nonoverlapping(s.as_ptr(), o, n);
    if f.ns == 0 { std::ptr::copy_nonoverlapping(data, o.add(n), f.w); return; }
    let mut s = *s; for k in f.ns..16 { s[k] = 0; } let sv: [__m128i; 8] = std::mem::transmute(s);
    for q in 0..f.w { let mut u = _mm_setzero_si128(); for k in 0..DW { let x = _mm_loadu_si128(a.as_ptr().add(q + 2 * k) as *const _); u = _mm_ternarylogic_epi64(u, _mm_clmulepi64_si128(x, sv[k], 0), _mm_clmulepi64_si128(x, sv[k], 0x11), 0x96); }
        *o.add(n + q) = *data.add(q) ^ kred(u); } }
pub struct Commit { pub root: Dg, pub tr: Vec<Vec<Vec<Dg>>>, pub d: usize, pub bin: bool }
pub const GRP: [[usize; 3]; 3] = [[0, 1, 4], [2, 3, 5], [6, 7, 8]];
unsafe fn salts16(seed: &Seed, x: u64) -> [[u64; 16]; 16] { let mut o = [[0u64; 16]; 16];
    for k in 0..1 + (DW > 4) as usize { let (l, h) = tw16(tweak(T_PRG, 0, k as u64, x)); let mut s = compress16(&bcast(seed), &[_mm512_setzero_si512(); 16], l, h); transpose16(&mut s);
        for l in 0..16 { _mm512_storeu_si512(o[l].as_mut_ptr().add(8 * k) as *mut _, s[l]); } } o }
pub fn salts(seed: &Seed, x: u64) -> [u64; 16] { unsafe { salts16(seed, x)[0] } }
const DU: usize = DW * PW;
#[inline(always)] unsafe fn put(o: &[V; DU], dst: *mut Dg) { let ix = ctr(0, DU as u64)[0];
    for i in 0..DU { let p = (dst as *mut U).add(i); if WB == 64 { _mm512_i64scatter_epi64(p as *mut _, ix, o[i], 8); } else { _mm512_i32scatter_epi32(p as *mut _, ix, o[i], 4); } } }
#[inline(always)] unsafe fn get(src: *const Dg, step: usize, o: &mut [V]) { let ix = ctr(0, (DU * step) as u64)[0];
    for i in 0..DU { let p = (src as *const U).add(i); o[i] = if WB == 64 { _mm512_i64gather_epi64(ix, p as *const _, 8) } else { _mm512_i32gather_epi32(ix, p as *const _, 4) }; } }
unsafe fn leaves(buf: *const u64, f: Fmt, a: &[u64], seed: &Seed, x0: u64, out: &mut [Dg]) {
    let tw = f.total(); let mut tmp = vec![0u64; 16 * tw + 16]; let mut inp = [_mm512_setzero_si512(); NI * PW + 16];
    for p in (0..out.len()).step_by(16) { let mut src = buf.add(p * f.w);
        if tw > f.w { let s = salts16(seed, x0 + p as u64); for l in 0..16 { dress(f, a, &s[l], src.add(l * f.w), tmp.as_mut_ptr().add(l * tw)); } src = tmp.as_ptr(); }
        for hf in (0..16).step_by(LN) {
            let ld = |o: usize, dst: *mut V| { let n = tw.saturating_sub(o); let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
                let mut m: [V; LN] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, src.add((hf + l) * tw + o) as *const i64)); transpose(&mut m); *(dst as *mut [V; LN]) = m; };
            let ip = inp.as_mut_ptr(); ld(0, ip);
            for c in 0..f.blocks() { for o in (0..MW).step_by(8) { ld(DW + MW * c + o, ip.add((DW + o) * PW)); }
                *(ip as *mut [V; DU]) = hv(tweak(T_LEAF, f.level, c as u64, x0 + (p + hf) as u64), 1, &*(ip as *const [V; NI * PW])); }
            put(&*(ip as *const [V; DU]), out.as_mut_ptr().add(p + hf)); } }
}
/// out[i] = h(src[0][i*step], src[1][i*step], .., zeros)
fn nodes(src: &[&[Dg]], step: usize, t0: u64, out: &mut [Dg]) {
    if out.len() < LN { for i in 0..out.len() { out[i] = hp(t0 + i as u64, &src.iter().flat_map(|s| s[i * step]).collect::<Vec<_>>()); } return; }
    unsafe { let mut inp = [_mm512_setzero_si512(); NI * PW];
        for p in (0..out.len()).step_by(LN) { for (k, s) in src.iter().enumerate() { get(s.as_ptr().add(p * step), step, &mut inp[k * DU..]); } put(&hv(t0 + p as u64, 1, &inp), out.as_mut_ptr().add(p)); } }
}
/// index bits consumed by the next step of a path
pub fn step_bits(r: usize, bin: bool) -> usize { if !bin && AR == 3 && r >= 3 { 3 } else if !bin && AR == 4 && r >= 2 { 2 } else { 1 } }
fn tree(l0: Vec<Dg>, f: Fmt, d: usize, j: u64) -> Vec<Vec<Dg>> {
    let mut lv = vec![l0]; let mut r = d; let mut s = 0u64; let level = f.level;
    while r > 0 { let b = step_bits(r, f.bin); r -= b; let n = 1 << r; let c = lv.last().unwrap(); let mut up = vec![[0; DW]; n];
        if b == 3 { let mut mid = vec![[0; DW]; 3 * n];
            for hi in 0..3 { nodes(&GRP[hi].iter().filter(|&&g| g < 8).map(|&g| &c[g..]).collect::<Vec<_>>(), 8, tweak(T_NODE, level, 4 * s + hi as u64, j << r), &mut mid[hi * n..(hi + 1) * n]); }
            nodes(&[&mid[..], &mid[n..], &mid[2 * n..]], 1, tweak(T_NODE, level, 4 * s + 3, j << r), &mut up); lv.push(mid); }
        else { nodes(&(0..1 << b).map(|g| &c[g..]).collect::<Vec<_>>(), 1 << b, tweak(T_NODE, level, 4 * s, j << r), &mut up); }
        lv.push(up); s += 1; }
    lv
}
/// msg: 2^m positions of f.w words (plus 8 words of slack). Domain: t strata of 2^d points.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize, a: &[u64], seed: &Seed) -> Commit {
    assert!(d >= 4 && msg.len() >= (f.w << m) + 8); let u = m.max(d); let lim = (t as u64) << d; let units = (lim as usize + (1 << u) - 1) >> u;
    let tr: Vec<Vec<Vec<Dg>>> = (0..units).into_par_iter().map_init(|| vec![0u64; (f.w << m.max(4)) + 16], |buf, un| unsafe {
        let x0 = (un as u64) << u; let n = ((lim - x0) as usize).min(1 << u); let mut l0 = vec![[0u64; DW]; n]; let ch = m.max(4);
        for c in (0..n).step_by(1 << ch) { for s in (0..1 << ch).step_by(1 << m) { ntt(buf.as_mut_ptr().add(s * f.w), msg.as_ptr(), f.w, m, x0 + (c + s) as u64, lim); }
            let e = n.min(c + (1 << ch)); leaves(buf.as_ptr(), f, a, seed, x0 + c as u64, &mut l0[c..e]); }
        if n == 1 << d { vec![tree(l0, f, d, x0 >> d)] } else { l0.chunks(1 << d).enumerate().map(|(i, c)| tree(c.to_vec(), f, d, (x0 >> d) + i as u64)).collect::<Vec<_>>() }
    }).flatten().collect();
    let root = chain(tweak(T_ROOT, f.level, 0, 0), &tr.iter().flat_map(|x| x.last().unwrap()[0]).collect::<Vec<_>>());
    Commit { root, tr, d, bin: f.bin }
}
pub fn digits(x: usize) -> (usize, usize) { [(0,0),(0,1),(1,0),(1,1),(0,2),(1,2),(2,0),(2,1)][x & 7] }
impl Commit { pub fn path(&self, j: usize, mut x: usize, out: &mut Vec<u64>) { let lv = &self.tr[j]; let mut r = self.d; let mut i = 0;
    while step_bits(r, self.bin) == 3 { r -= 3; let (hi, lo) = digits(x); x >>= 3;
        for k in 0..3 { if k != lo && GRP[hi][k] < 8 { out.extend(lv[i][8 * x + GRP[hi][k]]); } }
        for k in 0..3 { if k != hi { out.extend(lv[i + 1][(k << r) + x]); } } i += 2; }
    while r > 0 { let b = step_bits(r, self.bin); r -= b; for k in x >> b << b..((x >> b) + 1) << b { if k != x { out.extend(lv[i][k]); } } x >>= b; i += 1; } } }
/// The codeword columns at the points whose tensors are tn (cache-blocked over positions).
pub fn columns(msg: &[u64], w: usize, tn: &[Vec<u64>]) -> Vec<Vec<u64>> { let n = tn[0].len(); let ch = n.min(64); let w8 = (w + 7) & !7;
    let acc = (0..n / ch).into_par_iter().fold(|| vec![0u128; tn.len() * w8], |mut acc, k| unsafe {
        for c in (0..w).step_by(8) { for (j, tj) in tn.iter().enumerate() { let o = acc.as_mut_ptr().add(j * w8 + c) as *mut __m128i; let mut a: [__m128i; 8] = std::array::from_fn(|i| _mm_loadu_si128(o.add(i)));
            for p in k * ch..(k + 1) * ch { let t = _mm_cvtsi64_si128(*tj.get_unchecked(p) as i64); let q = msg.as_ptr().add(p * w + c);
                for i in 0..4 { let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                    a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128(x, t, 0)); a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128(x, t, 1)); } }
            for i in 0..8 { _mm_storeu_si128(o.add(i), a[i]); } } } acc }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x ^= y; } a }).unwrap();
    acc.chunks(w8).map(|c| c[..w].iter().map(|&x| kred(unsafe { std::mem::transmute(x) })).collect()).collect() }
