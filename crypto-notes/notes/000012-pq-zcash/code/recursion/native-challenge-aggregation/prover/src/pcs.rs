//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified ternary Merkle commitment.
use crate::field::*;
use crate::hash::*;
use rayon::prelude::*;
use std::arch::x86_64::*;

/// dl = sl + tw*sh ; dh = dl + sh, over n words
#[inline(always)]
unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64);
    let mut i = 0;
    while i < n {
        let mk: u8 = if n - i >= 8 { 0xff } else { (1u8 << (n - i)) - 1 };
        let l = |o: usize| _mm_loadu_si128(sh.add(i + o) as *const __m128i);
        let (x0, x1, x2, x3) = (l(0), l(2), l(4), l(6));
        let mut e = [
            _mm_clmulepi64_si128(x0, t, 0),
            _mm_clmulepi64_si128(x1, t, 0),
            _mm_clmulepi64_si128(x2, t, 0),
            _mm_clmulepi64_si128(x3, t, 0),
            _mm_clmulepi64_si128(x0, t, 1),
            _mm_clmulepi64_si128(x1, t, 1),
            _mm_clmulepi64_si128(x2, t, 1),
            _mm_clmulepi64_si128(x3, t, 1),
        ];
        let p = std::hint::black_box(e.as_mut_ptr());
        let mk4 = |o: usize| {
            let a = _mm512_broadcast_i32x4(*p.add(o));
            let a = _mm512_mask_broadcast_i32x4(a, 0x00f0, *p.add(o + 1));
            let a = _mm512_mask_broadcast_i32x4(a, 0x0f00, *p.add(o + 2));
            _mm512_mask_broadcast_i32x4(a, 0xf000, *p.add(o + 3))
        };
        let (a, b) = (mk4(0), mk4(4));
        let (lo, hi) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
        let u = _mm512_ternarylogic_epi64(
            _mm512_srli_epi64(hi, 63),
            _mm512_srli_epi64(hi, 61),
            _mm512_srli_epi64(hi, 60),
            0x96,
        );
        let hh = _mm512_xor_si512(hi, u);
        let u = _mm512_ternarylogic_epi64(
            _mm512_add_epi64(hh, hh),
            _mm512_slli_epi64(hh, 3),
            _mm512_slli_epi64(hh, 4),
            0x96,
        );
        let r = _mm512_xor_si512(
            _mm512_ternarylogic_epi64(lo, hh, u, 0x96),
            _mm512_maskz_loadu_epi64(mk, sl.add(i) as *const i64),
        );
        let s = _mm512_xor_si512(r, _mm512_maskz_loadu_epi64(mk, sh.add(i) as *const i64));
        _mm512_mask_storeu_epi64(dl.add(i) as *mut i64, mk, r);
        _mm512_mask_storeu_epi64(dh.add(i) as *mut i64, mk, s);
        i += 8;
    }
}
/// Evaluate on points [x0, x0 + 2^m), skipping blocks at or beyond lim; tw = omega(x0 >> (m-1)) by table lookup.
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64) {
    if m == 0 {
        if dst as *const u64 != src {
            std::ptr::copy_nonoverlapping(src, dst, w);
        }
        return;
    }
    let h = w << (m - 1);
    bfly(dst, dst.add(h), src, src.add(h), h, omega_fast(x0 >> (m - 1)));
    if m == 1 {
        return;
    }
    ntt(dst, dst, w, m - 1, x0, lim);
    let x1 = x0 + (1 << (m - 1));
    if x1 < lim {
        ntt(dst.add(h), dst.add(h), w, m - 1, x1, lim);
    }
}
#[inline(always)]
pub fn omega_fast(x: u64) -> u64 {
    static T: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    let t = T.get_or_init(|| (0..3 * 1024u64).map(|i| omega((i & 1023) << (10 * (i >> 10)))).collect());
    t[x as usize & 1023] ^ t[1024 + (x as usize >> 10 & 1023)] ^ t[2048 + (x as usize >> 20 & 1023)]
}
/// prod_b s_b(x)^(p_b) for p < 2^m
pub fn tensor(x: u64, m: usize) -> Vec<u64> {
    let mut t = vec![1u64; 1 << m];
    for b in 0..m {
        let s = omega(x >> b);
        for i in 0..1 << b {
            t[i + (1 << b)] = kmul(t[i], s);
        }
    }
    t
}

#[derive(Clone, Copy)]
pub struct Fmt {
    pub level: u64,
    pub w: usize,
    pub salt: bool,
}
impl Fmt {
    /// words hashed after the key slot, and number of compressions
    pub fn body(&self) -> usize {
        if self.salt { self.w } else { self.w.max(4) - 4 }
    }
    pub fn blocks(&self) -> usize {
        ((self.body() + 7) / 8).max(1)
    }
}
pub struct Commit {
    pub root: Dg,
    pub tr: Vec<Vec<Vec<Dg>>>,
    pub d: usize,
}
pub const GRP: [[usize; 3]; 3] = [[0, 1, 4], [2, 3, 5], [6, 7, 8]];
pub fn leaf_salt(seed: &Dg, x: u64) -> Dg {
    unsafe {
        let (a, b) = tw16(tweak(T_PRG, 0, 0, x));
        let r = compress16(&bcast(seed), &[_mm512_setzero_si512(); 16], a, b);
        let v: [u32; 8] = std::array::from_fn(|i| _mm512_cvtsi512_si32(r[i]) as u32);
        std::mem::transmute(v)
    }
}
unsafe fn put16(o: &[V; 16], dst: *mut Dg) {
    let ix = _mm512_setr_epi32(0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120);
    for i in 0..8 {
        _mm512_i32scatter_epi32((dst as *mut i32).add(i) as *mut _, ix, o[i], 4);
    }
}
unsafe fn get16(src: *const Dg, step: i32) -> [V; 8] {
    let ix = _mm512_mullo_epi32(
        _mm512_setr_epi32(0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120),
        _mm512_set1_epi32(step),
    );
    std::array::from_fn(|i| _mm512_i32gather_epi32(ix, (src as *const i32).add(i) as *const _, 4))
}
unsafe fn leaves(buf: *const u64, f: Fmt, seed: &Dg, x0: u64, out: &mut [Dg]) {
    let z = _mm512_setzero_si512();
    let sk = bcast(seed);
    let off = if f.salt { 0 } else { 4 };
    let ld = |p: usize, o: usize, n: usize| {
        let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
        let mut m: [V; 16] =
            std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, buf.add((p + l) * f.w + o) as *const i64));
        transpose16(&mut m);
        m
    };
    for p in (0..out.len()).step_by(16) {
        let x = x0 + p as u64;
        let mut st = if f.salt {
            let (a, b) = tw16(tweak(T_PRG, 0, 0, x));
            compress16(&sk, &[z; 16], a, b)
        } else {
            ld(p, 0, f.w.min(4))
        };
        for c in 0..f.blocks() {
            let m = ld(p, off + 8 * c, f.body().saturating_sub(8 * c));
            let (a, b) = tw16(tweak(T_LEAF, f.level, c as u64, x));
            st = compress16(&std::array::from_fn(|i| st[i]), &m, a, b);
        }
        put16(&st, out.as_mut_ptr().add(p));
    }
}
/// out[i] = h3(t0 + i, src[0][i*step], src[1][i*step], src[2][i*step]), with 0 for any absent src[k]
fn nodes(src: [Option<&[Dg]>; 3], step: usize, t0: u64, out: &mut [Dg]) {
    if out.len() < 16 {
        for i in 0..out.len() {
            let g = |k: usize| src[k].map_or([0; 4], |s| s[i * step]);
            out[i] = h3(t0 + i as u64, &g(0), &g(1), &g(2));
        }
        return;
    }
    unsafe {
        for p in (0..out.len()).step_by(16) {
            let g =
                |k: usize| src[k].map_or([_mm512_setzero_si512(); 8], |s| get16(s.as_ptr().add(p * step), step as i32));
            let (k, a, b) = (g(0), g(1), g(2));
            let (tl, th) = tw16(t0 + p as u64);
            put16(
                &compress16(&k, &std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }), tl, th),
                out.as_mut_ptr().add(p),
            );
        }
    }
}
fn tree(l0: Vec<Dg>, level: u64, d: usize, j: u64) -> Vec<Vec<Dg>> {
    let mut lv = vec![l0];
    let mut r = d;
    let mut s = 0u64;
    while r >= 3 {
        r -= 3;
        let n = 1 << r;
        let c = lv.last().unwrap();
        let mut mid = vec![[0; 4]; 3 * n];
        for hi in 0..3 {
            let g = GRP[hi];
            nodes(
                [Some(&c[g[0]..]), Some(&c[g[1]..]), (hi < 2).then(|| &c[g[2]..])],
                8,
                tweak(T_NODE, level, 4 * s + hi as u64, j << r),
                &mut mid[hi * n..(hi + 1) * n],
            );
        }
        let mut up = vec![[0; 4]; n];
        nodes(
            [Some(&mid[..]), Some(&mid[n..]), Some(&mid[2 * n..])],
            1,
            tweak(T_NODE, level, 4 * s + 3, j << r),
            &mut up,
        );
        lv.push(mid);
        lv.push(up);
        s += 1;
    }
    while r > 0 {
        r -= 1;
        let c = lv.last().unwrap();
        let mut up = vec![[0; 4]; 1 << r];
        nodes([Some(&c[..]), Some(&c[1..]), None], 2, tweak(T_NODE, level, 4 * s, j << r), &mut up);
        lv.push(up);
        s += 1;
    }
    lv
}
/// msg: 2^m positions of f.w words (plus 8 words of slack). Domain: t strata of 2^d points.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize, seed: &Dg) -> Commit {
    assert!(d >= 4 && msg.len() >= (f.w << m) + 8);
    let u = m.max(d);
    let lim = (t as u64) << d;
    let units = (lim as usize + (1 << u) - 1) >> u;
    let tr: Vec<Vec<Vec<Dg>>> = (0..units)
        .into_par_iter()
        .map_init(
            || vec![0u64; (f.w << m.max(4)) + 16],
            |buf, un| unsafe {
                let x0 = (un as u64) << u;
                let n = ((lim - x0) as usize).min(1 << u);
                let mut l0 = vec![[0u64; 4]; n];
                let ch = m.max(4);
                for c in (0..n).step_by(1 << ch) {
                    for s in (0..1 << ch).step_by(1 << m) {
                        ntt(buf.as_mut_ptr().add(s * f.w), msg.as_ptr(), f.w, m, x0 + (c + s) as u64, lim);
                    }
                    let e = n.min(c + (1 << ch));
                    leaves(buf.as_ptr(), f, seed, x0 + c as u64, &mut l0[c..e]);
                }
                if n == 1 << d {
                    vec![tree(l0, f.level, d, x0 >> d)]
                } else {
                    l0.chunks(1 << d)
                        .enumerate()
                        .map(|(i, c)| tree(c.to_vec(), f.level, d, (x0 >> d) + i as u64))
                        .collect::<Vec<_>>()
                }
            },
        )
        .flatten()
        .collect();
    let r: Vec<Dg> = tr.iter().map(|x| x.last().unwrap()[0]).collect();
    let mut root = r[0];
    for (i, c) in r[1..].chunks(2).enumerate() {
        root = h3(tweak(T_ROOT, f.level, 0, i as u64), &root, &c[0], c.get(1).unwrap_or(&[0; 4]));
    }
    Commit { root, tr, d }
}
pub fn digits(x: usize) -> (usize, usize) {
    [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (1, 2), (2, 0), (2, 1)][x & 7]
}
impl Commit {
    pub fn path(&self, j: usize, mut x: usize, out: &mut Vec<u64>) {
        let lv = &self.tr[j];
        let mut r = self.d;
        let mut i = 0;
        while r >= 3 {
            r -= 3;
            let (hi, lo) = digits(x);
            x >>= 3;
            for k in 0..3 {
                if k != lo && GRP[hi][k] < 8 {
                    out.extend(lv[i][8 * x + GRP[hi][k]]);
                }
            }
            for k in 0..3 {
                if k != hi {
                    out.extend(lv[i + 1][(k << r) + x]);
                }
            }
            i += 2;
        }
        while r > 0 {
            r -= 1;
            out.extend(lv[i][x ^ 1]);
            x >>= 1;
            i += 1;
        }
    }
}
/// The codeword column at the point whose tensor is tn.
pub fn column(msg: &[u64], w: usize, tn: &[u64]) -> Vec<u64> {
    unsafe {
        let mut o = vec![0u64; (w + 7) & !7];
        for c in (0..w).step_by(8) {
            let mut a = [_mm_setzero_si128(); 8];
            for (p, &t) in tn.iter().enumerate() {
                let t = _mm_cvtsi64_si128(t as i64);
                let q = msg.as_ptr().add(p * w + c);
                for i in 0..4 {
                    let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                    a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128(x, t, 0));
                    a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128(x, t, 1));
                }
            }
            for i in 0..8 {
                o[c + i] = kred(a[i]);
            }
        }
        o.truncate(w);
        o
    }
}
