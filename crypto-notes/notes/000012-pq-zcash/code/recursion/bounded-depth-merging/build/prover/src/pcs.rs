//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified Merkle commitment.
use crate::field::*;
use crate::hash::*;
use rayon::prelude::*;
use std::arch::x86_64::*;

/// dl = sl + tw*sh ; dh = dl + sh, over n words
#[inline(always)]
unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64);
    let mut i = 0;
    #[cfg(target_feature = "vpclmulqdq")]
    {
        let t = _mm512_set1_epi64(tw as i64);
        while i + 8 <= n {
            let h = _mm512_loadu_si512(sh.add(i) as _);
            let r = mul8(h, t, _mm512_loadu_si512(sl.add(i) as _));
            _mm512_storeu_si512(dl.add(i) as _, r);
            _mm512_storeu_si512(dh.add(i) as _, _mm512_xor_si512(r, h));
            i += 8;
        }
    }
    while i + 4 <= n {
        let r = _mm256_xor_si256(mul4(sh.add(i), t), _mm256_loadu_si256(sl.add(i) as *const _));
        let s = _mm256_xor_si256(r, _mm256_loadu_si256(sh.add(i) as *const _));
        _mm256_storeu_si256(dl.add(i) as *mut _, r);
        _mm256_storeu_si256(dh.add(i) as *mut _, s);
        i += 4;
    }
    while i < n {
        let h = *sh.add(i);
        let r = *sl.add(i) ^ kmul(h, tw);
        *dl.add(i) = r;
        *dh.add(i) = r ^ h;
        i += 1;
    }
}
/// l + h t
#[cfg(target_feature = "vpclmulqdq")]
#[inline(always)]
unsafe fn mul8(h: V, t: V, l: V) -> V {
    let (a, b) = (_mm512_clmulepi64_epi128::<0>(h, t), _mm512_clmulepi64_epi128::<1>(h, t));
    let (lo, hi) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
    let u = _mm512_ternarylogic_epi64(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi), 0x96);
    let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u));
    _mm512_ternarylogic_epi64(_mm512_xor_si512(l, lo), v, _mm512_slli_epi64::<3>(v), 0x96)
}
#[inline(always)]
unsafe fn mul4(p: *const u64, t: __m128i) -> __m256i {
    let (x0, x1) = (_mm_loadu_si128(p as *const __m128i), _mm_loadu_si128(p.add(2) as *const __m128i));
    let a = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 0), _mm_clmulepi64_si128(x0, t, 0));
    let b = _mm256_set_m128i(_mm_clmulepi64_si128(x1, t, 1), _mm_clmulepi64_si128(x0, t, 1));
    let (lo, hi) = (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b));
    let h = _mm256_ternarylogic_epi64(hi, _mm256_srli_epi64(hi, 61), _mm256_srli_epi64(hi, 60), 0x96);
    _mm256_ternarylogic_epi64(
        _mm256_ternarylogic_epi64(lo, h, _mm256_add_epi64(h, h), 0x96),
        _mm256_slli_epi64(h, 3),
        _mm256_slli_epi64(h, 4),
        0x96,
    )
}
/// Evaluate on points [x0, x0 + 2^m), skipping blocks at or beyond lim; tw = omega(x0 >> (m-1)) by table lookup.
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64, nz: usize) {
    if m == 0 {
        if dst as *const u64 != src {
            std::ptr::copy_nonoverlapping(src, dst, w << m);
        }
        return;
    }
    let h = w << (m - 1);
    let (n2, n1) = (nz.saturating_sub(h), nz.min(h)); // only the first nz words are nonzero (and readable)
    bfly(dst, dst.add(h), src, src.add(h), n2, omega_fast(x0 >> (m - 1)));
    if n2 < n1 {
        std::ptr::copy_nonoverlapping(src.add(n2), dst.add(h + n2), n1 - n2);
        if dst as *const u64 != src {
            std::ptr::copy_nonoverlapping(src.add(n2), dst.add(n2), n1 - n2);
        }
    }
    if m == 1 {
        return;
    }
    let x1 = x0 + (1 << (m - 1));
    if h >= 1 << 19 && x1 < lim {
        let (a, b) = (dst as usize, dst.add(h) as usize);
        rayon::join(|| ntt(a as _, a as _, w, m - 1, x0, lim, n1), || ntt(b as _, b as _, w, m - 1, x1, lim, n1));
        return;
    }
    ntt(dst, dst, w, m - 1, x0, lim, n1);
    if x1 < lim {
        ntt(dst.add(h), dst.add(h), w, m - 1, x1, lim, n1);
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
    let mut t = zeroed(1 << m);
    t[0] = 1;
    for b in 0..m {
        let s = omega(x >> b);
        if b < 2 {
            for i in 0..1 << b {
                t[i + (1 << b)] = kmul(t[i], s);
            }
        } else {
            unsafe {
                #[cfg(target_feature = "vpclmulqdq")]
                if b > 2 {
                    let (s, p) = (_mm512_set1_epi64(s as i64), t.as_mut_ptr());
                    for i in (0..1 << b).step_by(8) {
                        _mm512_storeu_si512(
                            p.add(i + (1 << b)) as _,
                            mul8(_mm512_loadu_si512(p.add(i) as _), s, _mm512_setzero_si512()),
                        );
                    }
                    continue;
                }
                let (s, p) = (_mm_cvtsi64_si128(s as i64), t.as_mut_ptr());
                for i in (0..1 << b).step_by(4) {
                    _mm256_storeu_si256(p.add(i + (1 << b)) as *mut _, mul4(p.add(i), s));
                }
            }
        }
    }
    t
}

/// Leaf format: w data words, plain (ns = 0) or with ns = 8 coset words s (hashed string s | data + T s).
#[derive(Clone, Copy)]
pub struct Fmt {
    pub level: u64,
    pub w: usize,
    pub ns: usize,
    pub sid: u64,
    pub reg: Dg,
}
impl Fmt {
    pub fn total(&self) -> usize {
        self.w + self.ns
    }
    pub fn blocks(&self) -> usize {
        self.total() / 8 + 1
    } /* data, then the word (tree, index) */
    pub fn ct(&self, role: u64, h: u64, b: u64) -> u64 {
        cbase(self.sid) | ctag(role, self.level << 5 | h, b)
    }
    /// leaf key, then the counter of block 0
    pub fn key5(&self) -> [u64; 5] {
        let k = kx(&self.key(), 0);
        [k[0], k[1], k[2], k[3], self.ct(2, 0, 0)]
    }
    pub fn key(&self) -> Dg {
        keys(tweak(T_TR, 0, 1, self.sid), &self.reg)[0]
    }
}
/// The hashed string of a level-0 leaf; T[q][k] = a[q + k].
#[inline(always)]
pub unsafe fn dress(f: Fmt, a: &[u64], s: &[u64; 8], data: *const u64, o: *mut u64) {
    let n = f.ns;
    std::ptr::copy_nonoverlapping(s.as_ptr(), o, n);
    if f.ns == 0 {
        std::ptr::copy_nonoverlapping(data, o.add(n), f.w);
        return;
    }
    #[cfg(target_feature = "vpclmulqdq")]
    if f.ns == 8 {
        for q in (0..f.w).step_by(8) {
            let mk = if f.w - q >= 8 { 0xff } else { (1u8 << (f.w - q)) - 1 };
            let (mut x, mut y) = (_mm512_setzero_si512(), _mm512_setzero_si512());
            for k in (0..8).step_by(2) {
                let (h, g, t) = (
                    _mm512_maskz_loadu_epi64(mk, a.as_ptr().add(q + k) as _),
                    _mm512_maskz_loadu_epi64(mk, a.as_ptr().add(q + k + 1) as _),
                    _mm512_broadcast_i32x4(_mm_loadu_si128(s.as_ptr().add(k) as _)),
                );
                x = _mm512_ternarylogic_epi64(
                    x,
                    _mm512_clmulepi64_epi128::<0>(h, t),
                    _mm512_clmulepi64_epi128::<0x10>(g, t),
                    0x96,
                );
                y = _mm512_ternarylogic_epi64(
                    y,
                    _mm512_clmulepi64_epi128::<1>(h, t),
                    _mm512_clmulepi64_epi128::<0x11>(g, t),
                    0x96,
                );
            }
            let (lo, hi) = (_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y));
            let u = _mm512_ternarylogic_epi64(
                hi,
                _mm512_srli_epi64::<63>(hi),
                _mm512_xor_si512(_mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi)),
                0x96,
            );
            let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u));
            _mm512_mask_storeu_epi64(
                o.add(n + q) as _,
                mk,
                _mm512_ternarylogic_epi64(
                    _mm512_xor_si512(_mm512_maskz_loadu_epi64(mk, data.add(q) as _), lo),
                    v,
                    _mm512_slli_epi64::<3>(v),
                    0x96,
                ),
            );
        }
        return;
    }
    let sv: [__m128i; 4] = std::mem::transmute(*s);
    for q in 0..f.w {
        let mut u = _mm_setzero_si128();
        for k in 0..4 {
            let x = _mm_loadu_si128(a.as_ptr().add(q + 2 * k) as *const _);
            u = _mm_ternarylogic_epi64(u, _mm_clmulepi64_si128(x, sv[k], 0), _mm_clmulepi64_si128(x, sv[k], 0x11), 0x96);
        }
        *o.add(n + q) = *data.add(q) ^ kred(u);
    }
}
/// Coefficients from the values on points x0..x0+len.
pub fn intt(v: &mut [u64], x0: u64) {
    let h = v.len() / 2;
    if h == 0 {
        return;
    }
    let (a, b) = v.split_at_mut(h);
    intt(a, x0);
    intt(b, x0 + h as u64);
    let t = omega_fast(x0 / h as u64);
    for (x, y) in a.iter_mut().zip(b) {
        *y ^= *x;
        *x ^= kmul(*y, t);
    }
}
/// Values of w interleaved polynomials on the first 2^m points.
pub fn evals(msg: &[u64], w: usize, m: usize) -> Vec<u64> {
    let mut v = msg[..msg.len().min(w << m) / w * w].to_vec();
    v.resize(w << m, 0);
    unsafe {
        ntt(v.as_mut_ptr(), v.as_ptr(), w, m, 0, 1 << m, w << m);
    }
    v
}
pub struct Commit {
    pub root: Dg,
    pub tr: Vec<Vec<Vec<Dg>>>,
    pub d: usize,
    pub kept: Vec<Vec<u64>>,
}
pub fn salts(seed: &Dg, x: u64) -> [u64; 8] {
    unsafe {
        let (a, b) = tw16(tweak(T_PRG, 0, 0, x));
        let r = compress16(&bcast(seed), &fill(), a, b);
        let v: [u32; 16] = std::array::from_fn(|i| _mm512_cvtsi512_si32(r[i]) as u32);
        std::mem::transmute(v)
    }
}
unsafe fn put16(o: &[V; 16], dst: *mut Dg) {
    let ix = _mm512_setr_epi32(0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120);
    for i in 0..8 {
        _mm512_i32scatter_epi32((dst as *mut i32).add(i) as *mut _, ix, o[i], 4);
    }
}
unsafe fn leaves(buf: *const u64, f: Fmt, a: &[u64], seed: &Dg, tape: &[u64], x0: u64, out: &mut [Dg]) {
    let sk = bcast(seed);
    let tw = f.total();
    let kk = bcast(&kx(&f.key(), 0));
    let mut tmp = vec![0u64; 16 * tw + 16];
    for p in (0..out.len()).step_by(16) {
        let x = x0 + p as u64;
        let mut src = buf.add(p * f.w);
        if tw > f.w {
            let (l, h) = tw16(tweak(T_PRG, 0, 0, x));
            let mut s: [V; 16];
            if !tape.is_empty() {
                s = std::array::from_fn(|l| _mm512_loadu_si512(tape[8 * (x as usize + l)..][..8].as_ptr() as *const _));
            } else {
                s = compress16(&sk, &fill(), l, h);
                transpose16(&mut s);
            }
            for l in 0..16 {
                dress(f, a, &std::mem::transmute(s[l]), src.add(l * f.w), tmp.as_mut_ptr().add(l * tw));
            }
            src = tmp.as_ptr();
        }
        let ld = |o: usize, n: usize| {
            let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, src.add(l * tw + o) as *const i64));
            transpose16(&mut m);
            m
        };
        let mut st: [V; 16] = std::array::from_fn(|i| kk[i % 8]);
        for c in 0..f.blocks() {
            let mut m = ld(8 * c, tw - 8 * c);
            if c == tw / 8 {
                (m[tw % 8 * 2], m[tw % 8 * 2 + 1]) = tw16(f.level << 40 | x);
            }
            st = compress16l(
                &std::array::from_fn(|i| st[i]),
                &m,
                _mm512_set1_epi32(f.ct(2, 0, c as u64) as i32),
                _mm512_set1_epi32((f.ct(2, 0, 0) >> 32) as i32),
                lfk(c, tw + 1),
            );
        }
        put16(&st, out.as_mut_ptr().add(p));
    }
}
/// out[i] = h_ct(k with the side bit of i, c[2i] || c[2i+1])
fn nodes(ct: u64, k: &Dg, c: &[Dg], out: &mut [Dg]) {
    if out.len() < 16 {
        for i in 0..out.len() {
            out[i] = h3(ct, &[k[0] | i as u64 & 1, k[1], k[2], k[3]], &c[2 * i], &c[2 * i + 1]);
        }
        return;
    }
    unsafe {
        let (mut k, z) = (bcast(k), _mm512_setzero_si512());
        k[0] = _mm512_xor_si512(k[0], _mm512_set1_epi64(1 << 32));
        for p in (0..out.len()).step_by(16) {
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512(c.as_ptr().add(2 * (p + l)) as *const _));
            transpose16(&mut m);
            put16(&compress16(&k, &m, z, _mm512_set1_epi32((ct >> 32) as i32)), out.as_mut_ptr().add(p));
        }
    }
}
pub fn tree(l0: Vec<Dg>, f: Fmt, d: usize) -> Vec<Vec<Dg>> {
    let mut lv = vec![l0];
    let k = f.key();
    for r in (1..d).rev() {
        let mut up = zeroed(1 << r);
        nodes(f.ct(3, (d - r) as u64, 0), &kn(&k, d - r), lv.last().unwrap(), &mut up);
        lv.push(up);
    }
    lv
}
/// msg: 2^m positions of f.w words (plus 8 words of slack). Domain: t strata of 2^d points. tape: empty (salts from seed), or the BLAKE2b key of the salts and 128 leaf-key words.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize, a: &[u64], seed: &Dg, tape: &[u64]) -> Commit {
    assert!(d >= 4 && msg.len() >= f.w + 8);
    let nz = (msg.len() - 8).min(f.w << m);
    let u = m.max(d);
    let lim = (t as u64) << d;
    let units = (lim as usize + (1 << u) - 1) >> u;
    if lim <= 1 << 24 && crate::wide::have() && m >= 9 && (m < d + 3 || t <= 64) && m <= 16 && d >= 6 {
        return blocked(msg, nz, f, m, d, t, a, seed, tape);
    }
    let long;
    let tape = if !tape.is_empty() {
        long = crate::blake2::stream(tape, "salt", 8 * lim as usize);
        &long[..]
    } else {
        tape
    };
    let tw = if m >= 3 && lim <= 1 << 24 && crate::wide::have() { crate::wide::tower(msg) } else { vec![] };
    let keep = m >= d + 3; // high-rate codewords are kept for opening, low-rate ones are re-evaluated
    let (tr, kept): (Vec<_>, Vec<_>) = (0..units)
        .into_par_iter()
        .map_init(
            || zeroed::<u64>((f.w << m.max(4)) + 16),
            |buf, un| unsafe {
                let x0 = (un as u64) << u;
                let n = ((lim - x0) as usize).min(1 << u);
                let mut l0: Vec<Dg> = zeroed(n);
                let ch = m.max(4);
                for c in (0..n).step_by(1 << ch) {
                    for s in (0..1 << ch).step_by(1 << m) {
                        let (p, x) = (buf.as_mut_ptr().add(s * f.w), x0 + (c + s) as u64);
                        if tw.is_empty() {
                            ntt(p, msg.as_ptr(), f.w, m, x, lim, nz)
                        } else {
                            crate::wide::ntt(p as _, tw.as_ptr() as _, f.w, m, x, lim, nz)
                        }
                    }
                    let e = n.min(c + (1 << ch));
                    let p = buf.as_ptr() as usize;
                    l0[c..e].par_chunks_mut(4096).enumerate().for_each(|(i, o)| {
                        leaves((p as *const u64).add(4096 * i * f.w), f, a, seed, tape, x0 + (c + 4096 * i) as u64, o)
                    });
                }
                (
                    if n == 1 << d {
                        vec![tree(l0, f, d)]
                    } else {
                        l0.par_chunks(1 << d).map(|c| tree(c.to_vec(), f, d)).collect::<Vec<_>>()
                    },
                    if keep {
                        let l = buf.len();
                        std::mem::replace(buf, zeroed(l))
                    } else {
                        vec![]
                    },
                )
            },
        )
        .unzip();
    finish(tr.into_iter().flatten().collect(), f, d, kept)
}
extern "C" {
    fn wk_head(d: *mut u64, s: *const u64, w: usize, m: i32, u: i32, x0: u64, nq: usize);
    fn wk_rows8(o: *mut u64, s: *const u64, w: usize, n: usize);
    fn wk_ka(a: *const u64, w: usize, o: *mut u64);
    fn wk_leaves(
        b: *const u64,
        w: usize,
        ka: *const u64,
        key: *const u64,
        seed: *const u64,
        tp: u64,
        ix: u64,
        n: usize,
        o: *mut Dg,
    );
}
/// The same digests as the plain path of commit, unit by unit so that the low layers and the hashing stay in cache.
fn blocked(msg: &[u64], nz: usize, f: Fmt, m: usize, d: usize, t: usize, a: &[u64], seed: &Dg, tape: &[u64]) -> Commit {
    let u = if m >= 12 { 12 } else { 9 };
    let ws = f.w.div_ceil(8);
    let (q, lim, z) = (ws << (u - 3), (t as u64) << d, unsafe { _mm512_setzero_si512() });
    let nq = nz.div_ceil(f.w << (u - 3));
    crate::wide::tower(&[]);
    let mut tw = vec![z; nq * (q + 9)];
    tw.par_chunks_mut(q + 9)
        .zip(msg[..nz].par_chunks(f.w << (u - 3)))
        .for_each(|(o, s)| unsafe { wk_rows8(o.as_mut_ptr() as _, s.as_ptr(), f.w, s.len() / f.w) });
    let mut ka = vec![0; 27 * f.w.div_ceil(8)];
    if f.ns > 0 {
        let mut a = a.to_vec();
        a.resize(f.w + 24, 0);
        unsafe {
            wk_ka(a.as_ptr(), f.w, ka.as_mut_ptr());
        }
    }
    let key = f.key5();
    let mut l0: Vec<Dg> = zeroed(lim as usize);
    l0.par_chunks_mut(1 << u).enumerate().for_each_init(
        || zeroed::<V>(8 * (q + 9)),
        |buf, (un, o)| unsafe {
            let x0 = (un as u64) << u;
            wk_head(buf.as_mut_ptr() as _, tw.as_ptr() as _, 8 * ws, m as _, u as _, x0, nq);
            for (k, o) in o.chunks_mut(1 << (u - 3)).enumerate() {
                let (p, x) = (buf.as_mut_ptr().add(k * (q + 9)), x0 + (k << (u - 3)) as u64);
                crate::wide::ntt(p as _, p as _, 8 * ws, u - 3, x, lim, 8 * q);
                let mut sl = [[[0u64; 8]; 8]; 64];
                let (sp, tp) = if tape.is_empty() {
                    (seed.as_ptr(), tweak(T_PRG, 0, 0, x))
                } else {
                    crate::blake2::groups(tape, "salt", 8 * lim as usize, x, &mut sl[..o.len().div_ceil(8)]);
                    (sl.as_ptr() as _, !0)
                };
                wk_leaves(
                    p as _,
                    f.w,
                    if f.ns > 0 { ka.as_ptr() } else { std::ptr::null() },
                    key.as_ptr(),
                    sp,
                    tp,
                    f.level << 40 | x,
                    o.len(),
                    o.as_mut_ptr(),
                );
            }
        },
    );
    finish(l0.par_chunks(1 << d).map(|c| tree(c.to_vec(), f, d)).collect(), f, d, vec![])
}
pub fn finish(tr: Vec<Vec<Vec<Dg>>>, f: Fmt, d: usize, kept: Vec<Vec<u64>>) -> Commit {
    // a top node is not hashed on its own: its two children go straight into the root hash
    let (k, t) = (kx(&f.key(), 31), tr.len());
    let (mut s, mut cv) = (k, vec![]);
    for (j, x) in tr.iter().enumerate() {
        s = compress(&s, &x.last().unwrap().concat().try_into().unwrap(), f.ct(4, 0, j as u64), lfk(j, 8 * t));
        if j % 16 == 15 || j + 1 == t {
            cv.push(std::mem::replace(&mut s, k));
        }
    }
    fn up(f: &Fmt, at: usize, k: &Dg, cv: &[Dg], root: bool) -> Dg {
        if cv.len() == 1 {
            return cv[0];
        }
        let h = cv.len().next_power_of_two() / 2;
        compress(
            k,
            &[up(f, at, k, &cv[..h], false), up(f, at + h, k, &cv[h..], false)].concat().try_into().unwrap(),
            f.ct(5, h as u64, at as u64),
            64 | (20 | 8 * root as u64) << 32,
        )
    }
    let root = up(&f, 0, &k, &cv, true);
    Commit { root, tr, d, kept }
}
impl Commit {
    pub fn path(&self, j: usize, mut x: usize, out: &mut Vec<u64>) {
        let lv = &self.tr[j];
        let mut r = self.d;
        let mut i = 0;
        while r > 0 {
            r -= 1;
            out.extend(lv[i][x ^ 1]);
            x >>= 1;
            i += 1;
        }
    }
}
pub fn open_columns(c: &Commit, msg: &[u64], w: usize, m: usize, xs: &[u64], dim: usize) -> Vec<Vec<u64>> {
    if !c.kept.is_empty() && m >= c.d + 3 {
        return xs.iter().map(|&x| c.kept[x as usize >> m][(x as usize & ((1 << m) - 1)) * w..][..w].to_vec()).collect();
    }
    let tn: Vec<Vec<u64>> = xs.par_iter().map(|&x| tensor(x, m)).collect();
    columns(msg, w, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), dim)
}
/// sum_j g[j] * tensor(xs[j], m), sharing the top layers of a coset by transposed butterflies
pub fn weights(xs: &[u64], g: &[F], m: usize, d: usize) -> Vec<F> {
    let d = d.min(m);
    fn rec(xs: &[u64], g: &[F], m: usize, d: usize, o: &mut [F]) {
        if xs.is_empty() {
            return;
        }
        if m == d {
            for (e, k) in o.iter_mut().zip(tensor(xs[0], d)) {
                *e = g[0].mulk(k);
            }
            return;
        }
        let n = xs.len().min(1 << (m - 1 - d));
        let (a, b) = o.split_at_mut(1 << (m - 1));
        rayon::join(|| rec(&xs[..n], g, m - 1, d, a), || rec(&xs[n..], &g[n..], m - 1, d, b));
        let t = omega(xs[0] >> m << 1);
        for (x, y) in a.iter_mut().zip(b) {
            *x += *y;
            *y += x.mulk(t);
        }
    }
    xs.par_chunks(1 << (m - d))
        .zip(g.par_chunks(1 << (m - d)))
        .map(|(x, g)| {
            let mut o = vec![F::ZERO; 1 << m];
            rec(x, g, m, d, &mut o);
            o
        })
        .reduce_with(|mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        })
        .unwrap()
}
/// The codeword columns at the points whose tensors are tn (cache-blocked over positions).
pub fn columns(msg: &[u64], w: usize, tn: &[&[u64]], dim: usize) -> Vec<Vec<u64>> {
    let ch = tn[0].len().min(64);
    let n = (dim + ch - 1) / ch * ch;
    let w8 = (w + 7) & !7;
    #[cfg(target_feature = "vpclmulqdq")]
    if ch >= 2 {
        let z = unsafe { _mm512_setzero_si512() };
        let ns = w8 / 8;
        // x t + y u = (x + u)(y + t) + x y + t u; the last row sums x y
        let (nt, zs) = (tn.len(), [0u64; 64]);
        let acc = (0..n / ch)
            .into_par_iter()
            .fold(
                || vec![[z; 2]; (nt + 4) * ns],
                |mut acc, k| unsafe {
                    for j in (0..=nt).step_by(4) {
                        let tj: [*const u64; 4] =
                            std::array::from_fn(|i| tn.get(j + i).map_or(&zs[..], |t| &t[k * ch..][..ch]).as_ptr());
                        for c in 0..ns {
                            let mut a: [[V; 2]; 4] = std::array::from_fn(|i| acc[(j + i) * ns + c]);
                            for p in (0..ch).step_by(2) {
                                let q = msg.as_ptr().add((k * ch + p) * w + 8 * c);
                                let (x, y) = (_mm512_loadu_si512(q as _), _mm512_loadu_si512(q.add(w) as _));
                                for i in 0..4 {
                                    let (x, y) = (
                                        _mm512_xor_si512(x, _mm512_set1_epi64(*tj[i].add(p + 1) as i64)),
                                        _mm512_xor_si512(y, _mm512_set1_epi64(*tj[i].add(p) as i64)),
                                    );
                                    a[i] = [
                                        _mm512_xor_si512(a[i][0], _mm512_clmulepi64_epi128::<0>(x, y)),
                                        _mm512_xor_si512(a[i][1], _mm512_clmulepi64_epi128::<0x11>(x, y)),
                                    ];
                                }
                            }
                            for i in 0..4 {
                                acc[(j + i) * ns + c] = a[i];
                            }
                        }
                    }
                    acc
                },
            )
            .reduce_with(|mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    for i in 0..2 {
                        x[i] = unsafe { _mm512_xor_si512(x[i], y[i]) };
                    }
                }
                a
            })
            .unwrap();
        return acc
            .chunks(ns)
            .zip(tn)
            .map(|(c, t)| unsafe {
                let u = t[..n].chunks_exact(2).fold(_mm_setzero_si128(), |s, t| _mm_xor_si128(s, kwide(t[0], t[1])));
                (0..w)
                    .map(|i| {
                        kred(_mm_xor_si128(
                            u,
                            std::mem::transmute::<V, [__m128i; 4]>(_mm512_xor_si512(
                                c[i / 8][i & 1],
                                acc[nt * ns + i / 8][i & 1],
                            ))[i / 2 % 4],
                        ))
                    })
                    .collect()
            })
            .collect();
    }
    let acc = (0..n / ch)
        .into_par_iter()
        .fold(
            || vec![0u128; tn.len() * w8],
            |mut acc, k| unsafe {
                for c in (0..w).step_by(8) {
                    for (j, tj) in tn.iter().enumerate() {
                        let o = acc.as_mut_ptr().add(j * w8 + c) as *mut __m128i;
                        let mut a: [__m128i; 8] = std::array::from_fn(|i| _mm_loadu_si128(o.add(i)));
                        for p in k * ch..(k + 1) * ch {
                            let t = _mm_cvtsi64_si128(*tj.get_unchecked(p) as i64);
                            let q = msg.as_ptr().add(p * w + c);
                            for i in 0..4 {
                                let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                                a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128(x, t, 0));
                                a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128(x, t, 1));
                            }
                        }
                        for i in 0..8 {
                            _mm_storeu_si128(o.add(i), a[i]);
                        }
                    }
                }
                acc
            },
        )
        .reduce_with(|mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        })
        .unwrap();
    acc.chunks(w8).map(|c| c[..w].iter().map(|&x| kred(unsafe { std::mem::transmute(x) })).collect()).collect()
}
include!("decode.rs");
