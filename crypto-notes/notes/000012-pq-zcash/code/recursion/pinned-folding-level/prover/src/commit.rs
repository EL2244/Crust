//! Reed-Solomon encoding over K and the stratified Merkle commitment, with sealed leaves (D2), chained tops (D4)
//! and a faster transform on vector carry-less multiplication as options.
use crate::shape::{lg, Shape, SALT};
use prover::field::*;
use prover::hash::*;
use prover::pcs::{columns, digits, dress, omega_fast, tensor, Fmt, GRP};
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

static FAST: AtomicBool = AtomicBool::new(false);
/// Selects the faster transform for the whole process. Proofs do not depend on it.
pub fn use_fast_transform(on: bool) {
    FAST.store(on, Relaxed);
}

/// l + h t on eight words
#[inline]
#[target_feature(enable = "vpclmulqdq")]
unsafe fn mul_add8(h: V, t: V, l: V) -> V {
    let (a, b) = (_mm512_clmulepi64_epi128::<0>(h, t), _mm512_clmulepi64_epi128::<1>(h, t));
    let (lo, hi) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
    let u = _mm512_ternarylogic_epi64(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi), 0x96);
    let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u));
    _mm512_ternarylogic_epi64(_mm512_xor_si512(l, lo), v, _mm512_slli_epi64::<3>(v), 0x96)
}
/// Two layers of butterflies on four quarters of n words. Words of src from len on are zero.
#[inline]
#[target_feature(enable = "vpclmulqdq")]
unsafe fn radix4(dst: *mut u64, src: *const u64, n: usize, len: usize, t: [u64; 3]) {
    let t = t.map(|x| _mm512_set1_epi64(x as i64));
    let step = |[a, b, c, d]: [V; 4]| {
        let (a, b) = (mul_add8(c, t[0], a), mul_add8(d, t[0], b));
        let (c, d) = (_mm512_xor_si512(a, c), _mm512_xor_si512(b, d));
        let (a, c) = (mul_add8(b, t[1], a), mul_add8(d, t[2], c));
        [a, _mm512_xor_si512(a, b), c, _mm512_xor_si512(c, d)]
    };
    let whole = n.min(len.saturating_sub(3 * n)) & !7;
    for i in (0..whole).step_by(8) {
        let x = step(std::array::from_fn(|q| _mm512_loadu_si512(src.add(q * n + i) as _)));
        (0..4).for_each(|q| _mm512_storeu_si512(dst.add(q * n + i) as _, x[q]));
    }
    let mask = |k: usize| if k >= 8 { 0xff } else { (1u8 << k) - 1 };
    for i in (whole..n).step_by(8) {
        let load = |q: usize| _mm512_maskz_loadu_epi64(mask((n - i).min(len.saturating_sub(q * n + i))), src.wrapping_add(q * n + i) as _);
        let x = step(std::array::from_fn(load));
        (0..4).for_each(|q| _mm512_mask_storeu_epi64(dst.add(q * n + i) as _, mask(n - i), x[q]));
    }
}
/// Parts of at most 2^PART points stay in cache, and done(x, log of their number) is called as each is finished.
const PART: usize = 9;
#[target_feature(enable = "vpclmulqdq")]
unsafe fn transform_fast(
    dst: *mut u64,
    src: *const u64,
    w: usize,
    m: usize,
    x0: u64,
    lim: u64,
    len: usize,
    done: Option<&mut dyn FnMut(u64, usize)>,
) {
    match done {
        Some(done) if m <= PART => {
            transform_fast(dst, src, w, m, x0, lim, len, None);
            return done(x0, m);
        }
        _ if m == 0 => return std::ptr::copy(src, dst, w),
        _ if m == 1 => {
            let t = _mm512_set1_epi64(omega_fast(x0) as i64);
            for i in (0..w).step_by(8) {
                let k = if w - i >= 8 { 0xff } else { (1u8 << (w - i)) - 1 };
                let h = _mm512_maskz_loadu_epi64(k, src.add(w + i) as _);
                let r = mul_add8(h, t, _mm512_maskz_loadu_epi64(k, src.add(i) as _));
                _mm512_mask_storeu_epi64(dst.add(i) as _, k, r);
                _mm512_mask_storeu_epi64(dst.add(w + i) as _, k, _mm512_xor_si512(r, h));
            }
        }
        mut done => {
            let (q, u) = (w << (m - 2), x0 >> (m - 2));
            radix4(dst, src, q, len, [omega_fast(u >> 1), omega_fast(u), omega_fast(u + 2)]);
            for j in 0..4 {
                let x = x0 + ((j as u64) << (m - 2));
                if m > 2 && x < lim {
                    let done = done.as_mut().map(|f| &mut **f as &mut dyn FnMut(u64, usize));
                    transform_fast(dst.add(j * q), dst.add(j * q), w, m - 2, x, lim, q, done);
                }
            }
        }
    }
}
/// Values on the points x0.. x0 + 2^m below lim of w interleaved polynomials, whose words from len on are zero.
unsafe fn transform(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64, len: usize, done: &mut dyn FnMut(u64, usize)) {
    if FAST.load(Relaxed) {
        transform_fast(dst, src, w, m, x0, lim, len, Some(done))
    } else {
        prover::pcs::ntt(dst, src, w, m, x0, lim, 0);
        done(x0, m)
    }
}
/// Values of w interleaved polynomials on the first 2^m points.
pub fn values(msg: &[u64], w: usize, m: usize) -> Vec<u64> {
    let mut v = msg[..msg.len().min(w << m) / w * w].to_vec();
    v.resize(w << m, 0);
    unsafe { transform(v.as_mut_ptr(), v.as_ptr(), w, m, 0, 1 << m, w << m, &mut |_, _| ()) };
    v
}
/// Coefficients from the values on the points x0.. x0 + v.len().
pub fn interpolate(v: &mut [u64], x0: u64) {
    let h = v.len() / 2;
    if h > 0 {
        let (a, b) = v.split_at_mut(h);
        interpolate(a, x0);
        interpolate(b, x0 + h as u64);
        let t = omega_fast(x0 / h as u64);
        for (x, y) in a.iter_mut().zip(b) {
            *y ^= *x;
            *x ^= kmul(*y, t);
        }
    }
}

/// How the leaves and trees of one level are hashed.
#[derive(Clone, Copy)]
pub struct Format {
    pub level: usize,
    pub w: usize,
    pub coset: bool,
    pub sealed: bool,
    pub bin: bool,
    pub chained: bool,
    pub d: usize,
    pub t: usize,
    pub sid: u64,
}
impl Format {
    pub fn of(sh: &Shape, l: usize, recursion_level: u64) -> Format {
        let hide = l == 0 && sh.zk;
        let (coset, sealed) = (hide && !sh.opt.sealed, hide && sh.opt.sealed);
        Format {
            level: l,
            w: sh.leaf_words(l),
            coset,
            sealed,
            bin: sh.bin,
            chained: sh.chained(l),
            d: sh.lv[l].d,
            t: sh.lv[l].t,
            sid: sh.sid() | recursion_level << 28,
        }
    }
    /// words under a leaf's chain
    pub fn chain_words(&self) -> usize {
        self.w + SALT * self.coset as usize
    }
    pub fn chain_calls(&self) -> usize {
        ((self.chain_words().max(4) + 3) / 8).max(1)
    }
    pub fn tweak(&self, tag: u64, step: usize, index: u64) -> u64 {
        tweak(tag, self.level as u64, step as u64, index) | self.sid
    }
    fn baseline(&self) -> Fmt {
        Fmt { level: self.level as u64, w: self.w, salt: false, ns: SALT * self.coset as usize, bin: self.bin, zero: 0, sid: self.sid }
    }
}
/// The prover's randomness for level 0: the key sent with the root, and the seed of the salts.
pub struct Hiding {
    pub key: Vec<u64>,
    pub seed: Dg,
}
impl Hiding {
    pub fn none() -> Hiding {
        Hiding { key: vec![], seed: [0; 4] }
    }
    /// What an opened leaf shows: salt and coded data, data and salt, or data.
    pub fn opened(&self, f: Format, x: u64, data: &[u64]) -> Vec<u64> {
        let s = prover::pcs::salts(&self.seed, x);
        if f.coset {
            let mut o = vec![0; f.chain_words()];
            unsafe { dress(f.baseline(), &self.key, &s, data.as_ptr(), o.as_mut_ptr()) };
            return o;
        }
        [data, if f.sealed { &s[..] } else { &[] }].concat()
    }
}
/// b + T_a s for the key (a, b)
#[inline(always)]
pub fn seal_mask(key: &[u64], s: &[u64; 8]) -> Dg {
    std::array::from_fn(|i| unsafe {
        key[11 + i] ^ kred((0..8).fold(_mm_setzero_si128(), |u, k| _mm_xor_si128(u, kwide(key[i + k], s[k]))))
    })
}

unsafe fn scatter(o: &[V; 16], dst: *mut Dg) {
    let ix = _mm512_slli_epi32::<3>(_mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
    for i in 0..8 {
        _mm512_i32scatter_epi32((dst as *mut i32).add(i) as *mut _, ix, o[i], 4);
    }
}
unsafe fn gather(src: *const Dg, step: usize) -> [V; 8] {
    let ix =
        _mm512_mullo_epi32(_mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15), _mm512_set1_epi32(8 * step as i32));
    std::array::from_fn(|i| _mm512_i32gather_epi32(ix, (src as *const i32).add(i) as *const _, 4))
}
/// digests of the leaves from x0 on, sixteen at a time
unsafe fn leaves(buf: *const u64, f: Format, hide: &Hiding, x0: u64, out: &mut [Dg]) {
    let (seed, n) = (bcast(&hide.seed), f.chain_words());
    let mut coded = vec![0u64; 16 * n + 16];
    for p in (0..out.len()).step_by(16) {
        let (x, mut src) = (x0 + p as u64, buf.add(p * f.w));
        let mut salt = [_mm512_setzero_si512(); 16];
        if f.coset || f.sealed {
            let (lo, hi) = tw16(tweak(T_PRG, 0, 0, x));
            salt = compress16(&seed, &salt, lo, hi);
        }
        let mut by_leaf = salt;
        if f.coset || f.sealed {
            transpose16(&mut by_leaf);
        }
        if f.coset {
            for l in 0..16 {
                dress(f.baseline(), &hide.key, &std::mem::transmute(by_leaf[l]), src.add(l * f.w), coded.as_mut_ptr().add(l * n));
            }
            src = coded.as_ptr();
        }
        let load = |o: usize| {
            let mask = if n >= o + 8 { 0xff } else { (1u8 << n.saturating_sub(o)) - 1 };
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mask, src.add(l * n + o) as *const i64));
            transpose16(&mut m);
            m
        };
        let mut st = load(0);
        for c in 0..f.chain_calls() {
            let (lo, hi) = tw16(f.tweak(T_LEAF, c, x));
            st = compress16(&std::array::from_fn(|i| st[i]), &load(4 + 8 * c), lo, hi);
        }
        if f.sealed {
            let masks: [Dg; 16] = std::array::from_fn(|l| seal_mask(&hide.key, &std::mem::transmute(by_leaf[l])));
            let (m, (lo, hi)) = (gather(masks.as_ptr(), 1), tw16(f.tweak(T_LEAF, f.chain_calls(), x)));
            st = compress16(&std::array::from_fn(|i| _mm512_xor_si512(st[i], m[i])), &salt, lo, hi);
        }
        scatter(&st, out.as_mut_ptr().add(p));
    }
}
/// out[i] = h3 under tweak t0 + i of src[k][i step], with 0 for an absent source
fn nodes(src: [Option<&[Dg]>; 3], step: usize, t0: u64, out: &mut [Dg]) {
    if out.len() < 16 {
        for (i, o) in out.iter_mut().enumerate() {
            let g = |k: usize| src[k].map_or([0; 4], |s| s[i * step]);
            *o = h3(t0 + i as u64, &g(0), &g(1), &g(2));
        }
        return;
    }
    for p in (0..out.len()).step_by(16) {
        unsafe {
            let g = |k: usize| src[k].map_or([_mm512_setzero_si512(); 8], |s| gather(s.as_ptr().add(p * step), step));
            let (k, a, b, (lo, hi)) = (g(0), g(1), g(2), tw16(t0 + p as u64));
            scatter(&compress16(&k, &std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }), lo, hi), out.as_mut_ptr().add(p));
        }
    }
}
/// The layers of stratum j's tree. A chained tree stops at the two children of its top node.
fn tree(l0: Vec<Dg>, f: Format, j: u64) -> Vec<Vec<Dg>> {
    let (mut lv, mut r, mut s) = (vec![l0], f.d, 0);
    while r >= 3 && !f.bin {
        r -= 3;
        let (n, c) = (1 << r, lv.last().unwrap());
        let (mut mid, mut up) = (vec![[0; 4]; 3 * n], vec![[0; 4]; n]);
        for (hi, g) in GRP.iter().enumerate() {
            nodes(
                [Some(&c[g[0]..]), Some(&c[g[1]..]), (hi < 2).then(|| &c[g[2]..])],
                8,
                f.tweak(T_NODE, 4 * s + hi, j << r),
                &mut mid[hi * n..(hi + 1) * n],
            );
        }
        nodes([Some(&mid[..]), Some(&mid[n..]), Some(&mid[2 * n..])], 1, f.tweak(T_NODE, 4 * s + 3, j << r), &mut up);
        lv.extend([mid, up]);
        s += 1;
    }
    while r > f.chained as usize {
        r -= 1;
        let (c, mut up) = (lv.last().unwrap(), vec![[0; 4]; 1 << r]);
        nodes([None, Some(&c[..]), Some(&c[1..])], 2, f.tweak(T_NODE, 4 * s, j << r), &mut up);
        lv.push(up);
        s += 1;
    }
    lv
}

pub struct Commit {
    pub root: Dg,
    f: Format,
    trees: Vec<Vec<Vec<Dg>>>,
    kept: Vec<Vec<V>>,
}
/// msg: 2^m positions of f.w words and 8 words of slack, zero from position dim on.
pub fn commit(msg: &[u64], f: Format, m: usize, dim: usize, hide: &Hiding) -> Commit {
    assert!(msg.len() >= (f.w << m) + 8);
    let m = m.min(lg(dim));
    let (d, u, lim) = (f.d, m.max(f.d), (f.t as u64) << f.d);
    let keep = m >= d + 3; // codewords of high rate are kept for opening, the others are evaluated again
    let chunk = m.max(4);
    let unit = |buf: &mut Vec<V>, i: usize| unsafe {
        let (x0, p) = ((i as u64) << u, buf.as_mut_ptr() as *mut u64);
        let n = ((lim - x0) as usize).min(1 << u);
        let mut l0: Vec<Dg> = zeroed(n);
        for c in (0..n).step_by(1 << chunk) {
            let mut hash = |x: u64, lg: usize| {
                let (i, base) = ((x - x0) as usize, p as usize);
                let part = |(k, o): (usize, &mut [Dg])| {
                    leaves((base as *const u64).add((i - c + 4096 * k) * f.w), f, hide, x + 4096 * k as u64, o)
                };
                l0[i..n.min(i + (1 << lg))].par_chunks_mut(4096).enumerate().for_each(part);
            };
            if m >= 4 {
                transform(p, msg.as_ptr(), f.w, m, x0 + c as u64, lim, f.w * dim, &mut hash);
                continue;
            }
            for s in (0..1 << chunk).step_by(1 << m) {
                transform(p.add(s * f.w), msg.as_ptr(), f.w, m, x0 + (c + s) as u64, lim, f.w * dim, &mut |_, _| ());
            }
            hash(x0 + c as u64, chunk);
        }
        let trees: Vec<_> = l0.par_chunks(1 << d).enumerate().map(|(i, c)| tree(c.to_vec(), f, (x0 >> d) + i as u64)).collect();
        let len = buf.len();
        (trees, if keep { std::mem::replace(buf, zeroed(len)) } else { vec![] })
    };
    let units = (lim as usize).div_ceil(1 << u);
    let (trees, kept): (Vec<_>, Vec<_>) = (0..units).into_par_iter().map_init(|| zeroed::<V>((f.w << chunk) / 8 + 2), unit).unzip();
    let trees: Vec<_> = trees.into_iter().flatten().collect();
    let tops: Vec<&Vec<Dg>> = trees.iter().map(|x: &Vec<Vec<Dg>>| x.last().unwrap()).collect();
    let root = if f.chained {
        tops.iter().enumerate().fold([0; 4], |s, (j, c)| h3(f.tweak(T_ROOT, 1, j as u64), &s, &c[0], &c[1]))
    } else {
        tops[1..]
            .chunks(2)
            .enumerate()
            .fold(tops[0][0], |s, (i, c)| h3(f.tweak(T_ROOT, 0, i as u64), &s, &c[0][0], c.get(1).map_or(&[0; 4], |x| &x[0])))
    };
    Commit { root, f, trees, kept }
}
impl Commit {
    /// appends the siblings on the path of leaf x
    pub fn path(&self, x: u64, out: &mut Vec<u64>) {
        let (lv, mut r, mut i) = (&self.trees[x as usize >> self.f.d], self.f.d, 0);
        let mut x = x as usize & ((1 << r) - 1);
        while r >= 3 && !self.f.bin {
            let (hi, lo) = digits(x);
            (r, x) = (r - 3, x >> 3);
            out.extend((0..3).filter(|k| *k != lo && GRP[hi][*k] < 8).flat_map(|k| lv[i][8 * x + GRP[hi][k]]));
            out.extend((0..3).filter(|k| *k != hi).flat_map(|k| lv[i + 1][(k << r) + x]));
            i += 2;
        }
        for _ in 0..r {
            out.extend(lv[i][x ^ 1]);
            (x, i) = (x >> 1, i + 1);
        }
    }
    /// the columns of the codeword at the points xs
    pub fn columns(&self, msg: &[u64], m: usize, dim: usize, xs: &[u64]) -> Vec<Vec<u64>> {
        let (w, m) = (self.f.w, m.min(lg(dim)));
        if m >= self.f.d + 3 {
            let words = |v: &[V], o: usize| unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, 8 * v.len())[o..o + w].to_vec() };
            return xs.iter().map(|&x| words(&self.kept[x as usize >> m], (x as usize & ((1 << m) - 1)) * w)).collect();
        }
        let tn: Vec<Vec<u64>> = xs.par_iter().map(|&x| tensor(x, m)).collect();
        columns(msg, w, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), dim)
    }
}
