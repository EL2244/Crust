//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified Merkle commitment, ternary or binary.
use crate::field::*; use crate::hash::*;
use rayon::prelude::*;
use crate::arch::*;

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
/// Three layers on eight runs of q words; y is the first point, shifted to the lowest layer. A factor t is kept with floor(t x^64 / P), whose
/// product with h has the quotient of h t by P in its high word (Barrett's method).
#[cfg(target_arch = "aarch64")] #[inline(never)]
unsafe fn bfly8(dst: *mut u64, src: *const u64, q: usize, y: u64) {
    let t: [[__m128i; 2]; 7] = std::array::from_fn(|j| { let t = omega_fast(if j < 1 { y >> 2 } else if j < 3 { (y >> 1) + 2 * j as u64 - 2 } else { y + 2 * j as u64 - 6 }); let u = t ^ t >> 60 ^ t >> 61 ^ t >> 63;
        let (mut a, mut b): (__m128i, __m128i) = (std::mem::transmute([t, u]), std::mem::transmute([u, t])); std::arch::asm!("/* {0:v} {1:v} */", inout(vreg) a, inout(vreg) b, options(pure, nomem, nostack)); [a, b] });
    let (r, cl, x) = (_mm_set1_epi64x(0x1b), |a, b, m| _mm_clmulepi64_si128(a, b, m), |a, b| _mm_xor_si128(a, b));
    for i in (0..q).step_by(2) { let mut a: [__m128i; 8] = std::array::from_fn(|k| _mm_loadu_si128(src.add(k * q + i) as _));
        macro_rules! b { ($($t:literal $l:literal $h:literal)*) => { $( let (h, [u, v]) = (a[$h], t[$t]);
            let (mut e, mut o) = (x(cl(h, u, 0), cl(cl(h, v, 0), r, 0x11)), x(cl(h, v, 0x11), cl(cl(h, u, 0x11), r, 0x11))); std::arch::asm!("/* {0:v} {1:v} */", inout(vreg) e, inout(vreg) o, options(pure, nomem, nostack));
            a[$l] = x(a[$l], _mm_unpacklo_epi64(e, o)); a[$h] = x(h, a[$l]); )* } }
        b!(0 0 4 0 1 5 0 2 6 0 3 7 1 0 2 1 1 3 2 4 6 2 5 7 3 0 1 4 2 3 5 4 5 6 6 7);
        for k in 0..8 { _mm_storeu_si128(dst.add(k * q + i) as _, a[k]); } }
}
/// Evaluate on points [x0, x0 + 2^m), skipping blocks at or beyond lim; tw = omega(x0 >> (m-1)) by table lookup.
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64, stop: usize) {
    if m == stop { if dst as *const u64 != src { std::ptr::copy_nonoverlapping(src, dst, w << m); } return; }
    #[cfg(target_arch = "aarch64")] if m >= stop + 3 && x0 + (1 << m) <= lim && (w << (m - 3)) % 2 == 0 { let q = w << (m - 3); bfly8(dst, src, q, x0 >> (m - 3));
        if m > stop + 3 { for k in 0..8 { ntt(dst.add(k * q), dst.add(k * q), w, m - 3, x0 + ((k as u64) << (m - 3)), lim, stop); } } return; }
    let h = w << (m - 1);
    bfly(dst, dst.add(h), src, src.add(h), h, omega_fast(x0 >> (m - 1)));
    if m == stop + 1 { return; }
    let x1 = x0 + (1 << (m - 1));
    if h >= 1 << 19 && x1 < lim { let (a, b) = (dst as usize, dst.add(h) as usize); rayon::join(|| ntt(a as _, a as _, w, m - 1, x0, lim, stop), || ntt(b as _, b as _, w, m - 1, x1, lim, stop)); return; }
    ntt(dst, dst, w, m - 1, x0, lim, stop); if x1 < lim { ntt(dst.add(h), dst.add(h), w, m - 1, x1, lim, stop); }
}
#[inline(always)]
pub fn omega_fast(x: u64) -> u64 { static T: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    let t = T.get_or_init(|| (0..3 * 1024u64).map(|i| omega((i & 1023) << (10 * (i >> 10)))).collect());
    t[x as usize & 1023] ^ t[1024 + (x as usize >> 10 & 1023)] ^ t[2048 + (x as usize >> 20 & 1023)] }
/// prod_b s_b(x)^(p_b) for p < 2^m
pub fn tensor(x: u64, m: usize) -> Vec<u64> { let mut t = vec![1u64; 1 << m];
    for b in 0..m { let s = omega(x >> b); if b < 2 { for i in 0..1 << b { t[i + (1 << b)] = kmul(t[i], s); } } else { unsafe { let (s, p) = (_mm_cvtsi64_si128(s as i64), t.as_mut_ptr());
        for i in (0..1 << b).step_by(4) { _mm256_storeu_si256(p.add(i + (1 << b)) as *mut _, mul4(p.add(i), s)); } } } } t }

/// Leaf format: w data words; either a 4-word salt in the key slot, or ns coset words s (hashed string s | data + T s), or plain.
/// zero = 4 starts the chain from the zero key (no data in the key slot).
#[derive(Clone, Copy)] pub struct Fmt { pub level: u64, pub w: usize, pub salt: bool, pub ns: usize, pub bin: bool, pub zero: usize, pub sid: u64 }
impl Fmt { pub fn total(&self) -> usize { self.w + self.ns + 4 * self.salt as usize + self.zero }
    pub fn tw(&self, tag: u64, step: u64, idx: u64) -> u64 { proof_tweak(tag, self.level, step, idx) | self.sid }
    pub fn blocks(&self) -> usize { ((self.total().max(4) + 3) / 8).max(1) } }
/// The hashed string of a level-0 leaf; T[q][k] = a[q + k].
#[inline(always)] pub unsafe fn dress(f: Fmt, a: &[u64], s: &[u64; 8], data: *const u64, o: *mut u64) { let n = f.total() - f.w; std::ptr::write_bytes(o, 0, f.zero); std::ptr::copy_nonoverlapping(s.as_ptr(), o.add(f.zero), n - f.zero);
    if f.ns == 0 { std::ptr::copy_nonoverlapping(data, o.add(n), f.w); return; }
    let mut s = *s; for k in f.ns..8 { s[k] = 0; } let sv: [__m128i; 4] = std::mem::transmute(s);
    for q in 0..f.w { let mut u = _mm_setzero_si128(); for k in 0..4 { let x = _mm_loadu_si128(a.as_ptr().add(q + 2 * k) as *const _); u = _mm_ternarylogic_epi64(u, _mm_clmulepi64_si128(x, sv[k], 0), _mm_clmulepi64_si128(x, sv[k], 0x11), 0x96); }
        *o.add(n + q) = *data.add(q) ^ kred(u); } }
pub struct Commit { pub root: Dg, pub tr: Vec<Vec<Vec<Dg>>>, pub d: usize, pub bin: bool, pub kept: Vec<Vec<u64>> }
pub const GRP: [[usize; 3]; 3] = [[0, 1, 4], [2, 3, 5], [6, 7, 8]];
pub fn salts(seed: &Dg, x: u64) -> [u64; 8] { unsafe { let r = coins16(&bcast(seed), &[_mm512_setzero_si512(); 16], tweak(T_PRG, 0, 0, x));
    let v: [u32; 16] = std::array::from_fn(|i| _mm512_cvtsi512_si32(r[i]) as u32); std::mem::transmute(v) } }
#[cfg(target_arch = "aarch64")] #[inline(always)] unsafe fn put16(o: &[V; 8], dst: *mut Dg) { for j in 0..4 { for i in 0..2 { let t = transpose4(std::array::from_fn(|k| o[4 * i + k].0[j])); for k in 0..4 { _mm_storeu_si128((dst.add(4 * j + k) as *mut __m128i).add(i), t[k]); } } } }
#[cfg(target_arch = "aarch64")] #[inline(always)] unsafe fn get16(src: *const Dg, step: i32) -> [V; 8] { let mut o = [_mm512_setzero_si512(); 8];
    for j in 0..4 { for i in 0..2 { let t = transpose4(std::array::from_fn(|k| _mm_loadu_si128((src.add((4 * j + k) * step as usize) as *const __m128i).add(i)))); for k in 0..4 { o[4 * i + k].0[j] = t[k]; } } } o }
#[cfg(target_arch = "x86_64")] unsafe fn put16(o: &[V; 8], dst: *mut Dg) { let ix = _mm512_setr_epi32(0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120);
    for i in 0..8 { _mm512_i32scatter_epi32((dst as *mut i32).add(i) as *mut _, ix, o[i], 4); } }
#[cfg(target_arch = "x86_64")] unsafe fn get16(src: *const Dg, step: i32) -> [V; 8] { let ix = _mm512_mullo_epi32(_mm512_setr_epi32(0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120), _mm512_set1_epi32(step));
    std::array::from_fn(|i| _mm512_i32gather_epi32(ix, (src as *const i32).add(i) as *const _, 4)) }
pub unsafe fn leaves(buf: *const u64, f: Fmt, a: &[u64], seed: &Dg, tape: &[u64], x0: u64, out: &mut [Dg]) {
    let z = _mm512_setzero_si512(); let sk = bcast(seed); let tw = f.total(); let mut tmp = vec![0u64; 16 * tw + 16];
    for p in (0..out.len()).step_by(16) { let x = x0 + p as u64; let mut src = buf.add(p * f.w);
        if tw > f.w { let mut s = [z; 16]; if !tape.is_empty() { s = std::array::from_fn(|l| _mm512_loadu_si512(tape[8 * (x as usize + l)..][..8].as_ptr() as *const _)); } else if tw > f.w + f.zero { s = coins16(&sk, &s, tweak(T_PRG, 0, 0, x)); transpose16(&mut s); }
            for l in 0..16 { dress(f, a, &std::mem::transmute(s[l]), src.add(l * f.w), tmp.as_mut_ptr().add(l * tw)); } src = tmp.as_ptr(); }
        let ld = |o: usize, n: usize| { let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, src.add(l * tw + o) as *const i64)); transpose16(&mut m); m };
        let first = ld(0, tw.min(4)); let mut st: [V; 8] = std::array::from_fn(|i| first[i]);
        for c in 0..f.blocks() { let m = ld(4 + 8 * c, tw.saturating_sub(4 + 8 * c)); let (a, b) = tw16(f.tw(T_LEAF, c as u64, x)); st = digest16(&st, &m, a, b); }
        put16(&st, out.as_mut_ptr().add(p)); }
}
/// out[i] = h3 under tweak t0 + i of src[k][i*step] for k = 0, 1, 2, with 0 for an absent source
fn nodes(src: [Option<&[Dg]>; 3], step: usize, t0: u64, out: &mut [Dg]) {
    if out.len() < 16 { for i in 0..out.len() { let g = |k: usize| src[k].map_or([0; 4], |s| s[i * step]); out[i] = h3(t0 + i as u64, &g(0), &g(1), &g(2)); } return; }
    unsafe { for p in (0..out.len()).step_by(16) { let g = |k: usize| src[k].map_or([_mm512_setzero_si512(); 8], |s| get16(s.as_ptr().add(p * step), step as i32));
        let (k, a, b) = (g(0), g(1), g(2)); let (tl, th) = tw16(t0 + p as u64);
        put16(&digest16(&k, &std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }), tl, th), out.as_mut_ptr().add(p)); } }
}
pub fn tree(l0: Vec<Dg>, f: Fmt, d: usize, j: u64) -> Vec<Vec<Dg>> {
    let mut lv = vec![l0]; let mut r = d; let mut s = 0u64;
    while r >= 3 && !f.bin { r -= 3; let n = 1 << r; let c = lv.last().unwrap(); let mut mid = vec![[0; 4]; 3 * n];
        for hi in 0..3 { let g = GRP[hi]; nodes([Some(&c[g[0]..]), Some(&c[g[1]..]), (hi < 2).then(|| &c[g[2]..])], 8, f.tw(T_NODE, 4 * s + hi as u64, j << r), &mut mid[hi * n..(hi + 1) * n]); }
        let mut up = vec![[0; 4]; n]; nodes([Some(&mid[..]), Some(&mid[n..]), Some(&mid[2 * n..])], 1, f.tw(T_NODE, 4 * s + 3, j << r), &mut up);
        lv.push(mid); lv.push(up); s += 1; }
    while r > 0 { r -= 1; let c = lv.last().unwrap(); let mut up = vec![[0; 4]; 1 << r]; nodes([None, Some(&c[..]), Some(&c[1..])], 2, f.tw(T_NODE, 4 * s, j << r), &mut up); lv.push(up); s += 1; }
    lv
}
/// msg: 2^m positions of f.w words (plus 8 words of slack). Domain: t strata of 2^d points.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize, a: &[u64], seed: &Dg, tape: &[u64]) -> Commit {
    assert!(d >= 4 && msg.len() >= (f.w << m) + 8); let u = m.max(d); let lim = (t as u64) << d; let units = (lim as usize + (1 << u) - 1) >> u;
    let keep = m >= d + 3; // high-rate codewords are kept for opening, low-rate ones are re-evaluated
    let (tr, kept): (Vec<_>, Vec<_>) = (0..units).into_par_iter().map_init(|| zeroed::<u64>((f.w << m.max(4)) + 16), |buf, un| unsafe {
        let x0 = (un as u64) << u; let n = ((lim - x0) as usize).min(1 << u); let mut l0: Vec<Dg> = zeroed(n); let ch = m.max(4);
        for c in (0..n).step_by(1 << ch) { for s in (0..1 << ch).step_by(1 << m) { ntt(buf.as_mut_ptr().add(s * f.w), msg.as_ptr(), f.w, m, x0 + (c + s) as u64, lim, 0); }
            let e = n.min(c + (1 << ch)); let p = buf.as_ptr() as usize; l0[c..e].par_chunks_mut(4096).enumerate().for_each(|(i, o)| leaves((p as *const u64).add(4096 * i * f.w), f, a, seed, tape, x0 + (c + 4096 * i) as u64, o)); }
        (if n == 1 << d { vec![tree(l0, f, d, x0 >> d)] } else { l0.par_chunks(1 << d).enumerate().map(|(i, c)| tree(c.to_vec(), f, d, (x0 >> d) + i as u64)).collect::<Vec<_>>() },
         if keep { let l = buf.len(); std::mem::replace(buf, zeroed(l)) } else { vec![] })
    }).unzip(); let tr: Vec<Vec<Vec<Dg>>> = tr.into_iter().flatten().collect();
    let r: Vec<Dg> = tr.iter().map(|x| x.last().unwrap()[0]).collect();
    let mut root = r[0]; for (i, c) in r[1..].chunks(2).enumerate() { root = h3(f.tw(T_ROOT, 0, i as u64), &root, &c[0], c.get(1).unwrap_or(&[0; 4])); }
    Commit { root, tr, d, bin: f.bin, kept }
}
pub fn digits(x: usize) -> (usize, usize) { [(0,0),(0,1),(1,0),(1,1),(0,2),(1,2),(2,0),(2,1)][x & 7] }
impl Commit { pub fn path(&self, j: usize, mut x: usize, out: &mut Vec<u64>) { let lv = &self.tr[j]; let mut r = self.d; let mut i = 0;
    while r >= 3 && !self.bin { r -= 3; let (hi, lo) = digits(x); x >>= 3;
        for k in 0..3 { if k != lo && GRP[hi][k] < 8 { out.extend(lv[i][8 * x + GRP[hi][k]]); } }
        for k in 0..3 { if k != hi { out.extend(lv[i + 1][(k << r) + x]); } } i += 2; }
    while r > 0 { r -= 1; out.extend(lv[i][x ^ 1]); x >>= 1; i += 1; } } }
pub fn open_columns(c: &Commit, msg: &[u64], w: usize, m: usize, xs: &[u64], dim: usize) -> Vec<Vec<u64>> {
    if m >= c.d + 3 { return xs.iter().map(|&x| c.kept[x as usize >> m][(x as usize & ((1 << m) - 1)) * w..][..w].to_vec()).collect(); }
    let tn: Vec<Vec<u64>> = xs.par_iter().map(|&x| tensor(x, m)).collect(); columns(msg, w, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), dim) }
/// sum_j g[j] * tensor(xs[j], m), sharing the top layers of a coset by transposed butterflies
pub fn weights(xs: &[u64], g: &[F], m: usize, d: usize) -> Vec<F> { let d = d.min(m);
    fn rec(xs: &[u64], g: &[F], m: usize, d: usize, o: &mut [F]) { if xs.is_empty() { return; }
        if m == d { for (e, k) in o.iter_mut().zip(tensor(xs[0], d)) { *e = g[0].mulk(k); } return; }
        let n = xs.len().min(1 << (m - 1 - d)); let (a, b) = o.split_at_mut(1 << (m - 1)); rayon::join(|| rec(&xs[..n], g, m - 1, d, a), || rec(&xs[n..], &g[n..], m - 1, d, b));
        let t = omega(xs[0] >> m << 1); for (x, y) in a.iter_mut().zip(b) { *x += *y; *y += x.mulk(t); } }
    xs.par_chunks(1 << (m - d)).zip(g.par_chunks(1 << (m - d))).map(|(x, g)| { let mut o = vec![F::ZERO; 1 << m]; rec(x, g, m, d, &mut o); o }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x += y; } a }).unwrap() }
/// The codeword columns at the points whose tensors are tn (cache-blocked over positions).
pub fn columns(msg: &[u64], w: usize, tn: &[&[u64]], dim: usize) -> Vec<Vec<u64>> { let ch = tn[0].len().min(64); let n = (dim + ch - 1) / ch * ch; let w8 = (w + 7) & !7;
    let acc = (0..n / ch).into_par_iter().fold(|| vec![0u128; tn.len() * w8], |mut acc, k| unsafe {
        for c in (0..w).step_by(8) { for (j, tj) in tn.iter().enumerate() { let o = acc.as_mut_ptr().add(j * w8 + c) as *mut __m128i; let mut a: [__m128i; 8] = std::array::from_fn(|i| _mm_loadu_si128(o.add(i)));
            for p in k * ch..(k + 1) * ch { let t = _mm_cvtsi64_si128(*tj.get_unchecked(p) as i64); let q = msg.as_ptr().add(p * w + c);
                for i in 0..4 { let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                    a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128(x, t, 0)); a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128(x, t, 1)); } }
            for i in 0..8 { _mm_storeu_si128(o.add(i), a[i]); } } } acc }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x ^= y; } a }).unwrap();
    acc.chunks(w8).map(|c| c[..w].iter().map(|&x| kred(unsafe { std::mem::transmute(x) })).collect()).collect() }
