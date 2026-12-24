//! Native evaluation of the public matrices without full eq tables: compiled glue matrices, 8-lane kernels for the block matrices.
use crate::block::*;
use crate::circuit::*;
use crate::field::*;
use crate::hash::*;
use crate::verify::dot;
use std::arch::x86_64::*;
use std::collections::HashMap;
use std::sync::Arc;
#[derive(Clone, Copy)]
#[repr(C)]
pub struct F8(pub [V; 3]);
unsafe impl crate::field::Zeroable for F8 {}
#[derive(Clone, Copy)]
pub struct W8(pub [V; 6]);
#[cfg(target_feature = "vpclmulqdq")]
#[inline(always)]
unsafe fn cl<const M: i32>(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<M>(a, b)
}
#[cfg(not(target_feature = "vpclmulqdq"))]
#[inline(always)]
unsafe fn cl<const M: i32>(a: V, b: V) -> V {
    let (a, b): ([__m128i; 4], [__m128i; 4]) = (std::mem::transmute(a), std::mem::transmute(b));
    std::mem::transmute([
        _mm_clmulepi64_si128::<M>(a[0], b[0]),
        _mm_clmulepi64_si128::<M>(a[1], b[1]),
        _mm_clmulepi64_si128::<M>(a[2], b[2]),
        _mm_clmulepi64_si128::<M>(a[3], b[3]),
    ])
}
#[inline(always)]
fn x2(a: V, b: V) -> V {
    unsafe { _mm512_xor_si512(a, b) }
}
#[inline(always)]
fn x3(a: V, b: V, c: V) -> V {
    unsafe { _mm512_ternarylogic_epi64(a, b, c, 0x96) }
}
impl F8 {
    #[inline(always)]
    pub fn zero() -> F8 {
        unsafe { F8([_mm512_setzero_si512(); 3]) }
    }
    #[inline(always)]
    pub fn all(a: &F) -> F8 {
        unsafe { F8([_mm512_set1_epi64(a.0[0] as i64), _mm512_set1_epi64(a.0[1] as i64), _mm512_set1_epi64(a.0[2] as i64)]) }
    }
    /// elements at the word offsets ix from p, in the lanes set in the mask m
    #[inline(always)]
    pub unsafe fn gather(p: *const u64, ix: V, m: u8) -> F8 {
        F8(std::array::from_fn(|l| _mm512_mask_i64gather_epi64::<8>(_mm512_setzero_si512(), m, ix, p.add(l) as _)))
    }
    #[inline(always)]
    pub fn mulk(self, k: V) -> F8 {
        unsafe {
            W8([
                cl::<0>(self.0[0], k),
                cl::<0>(self.0[1], k),
                cl::<0>(self.0[2], k),
                cl::<0x11>(self.0[0], k),
                cl::<0x11>(self.0[1], k),
                cl::<0x11>(self.0[2], k),
            ])
            .red()
        }
    }
    pub fn pack(v: &[F]) -> Vec<F8> {
        v.chunks(8)
            .map(|c| {
                if c.len() == 8 {
                    return unsafe { F8::load(c.as_ptr()) };
                }
                let mut o = [[0u64; 8]; 3];
                for (i, e) in c.iter().enumerate() {
                    for l in 0..3 {
                        o[l][i] = e.0[l];
                    }
                }
                unsafe { std::mem::transmute(o) }
            })
            .collect()
    }
    #[inline(always)]
    pub fn un(self) -> [F; 8] {
        let mut o = [F::ZERO; 8];
        unsafe {
            self.store(o.as_mut_ptr());
        }
        o
    }
    /// 8 consecutive elements
    #[inline(always)]
    pub unsafe fn load(p: *const F) -> F8 {
        let p = p as *const V;
        let (a, b, c) = (_mm512_loadu_si512(p), _mm512_loadu_si512(p.add(1)), _mm512_loadu_si512(p.add(2)));
        F8([
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 3, 6, 9, 12, 15, 0, 0), b),
                _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 10, 13),
                c,
            ),
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 4, 7, 10, 13, 0, 0, 0), b),
                _mm512_setr_epi64(0, 1, 2, 3, 4, 8, 11, 14),
                c,
            ),
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(a, _mm512_setr_epi64(2, 5, 8, 11, 14, 0, 0, 0), b),
                _mm512_setr_epi64(0, 1, 2, 3, 4, 9, 12, 15),
                c,
            ),
        ])
    }
    #[inline(always)]
    pub unsafe fn store(self, p: *mut F) {
        let (p, [x, y, z]) = (p as *mut V, self.0);
        _mm512_storeu_si512(
            p,
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(x, _mm512_setr_epi64(0, 8, 0, 1, 9, 0, 2, 10), y),
                _mm512_setr_epi64(0, 1, 8, 3, 4, 9, 6, 7),
                z,
            ),
        );
        _mm512_storeu_si512(
            p.add(1),
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(x, _mm512_setr_epi64(0, 3, 11, 0, 4, 12, 0, 5), y),
                _mm512_setr_epi64(10, 1, 2, 11, 4, 5, 12, 7),
                z,
            ),
        );
        _mm512_storeu_si512(
            p.add(2),
            _mm512_permutex2var_epi64(
                _mm512_permutex2var_epi64(x, _mm512_setr_epi64(13, 0, 6, 14, 0, 7, 15, 0), y),
                _mm512_setr_epi64(0, 13, 2, 3, 14, 5, 6, 15),
                z,
            ),
        );
    }
    #[inline(always)]
    pub fn add(self, o: F8) -> F8 {
        F8([x2(self.0[0], o.0[0]), x2(self.0[1], o.0[1]), x2(self.0[2], o.0[2])])
    }
    #[inline(always)]
    pub fn mask(self, m: u8) -> F8 {
        unsafe {
            F8([_mm512_maskz_mov_epi64(m, self.0[0]), _mm512_maskz_mov_epi64(m, self.0[1]), _mm512_maskz_mov_epi64(m, self.0[2])])
        }
    }
    #[inline(always)]
    pub fn al<const N: i32>(h: &F8, l: &F8) -> F8 {
        unsafe {
            F8([
                _mm512_alignr_epi64::<N>(h.0[0], l.0[0]),
                _mm512_alignr_epi64::<N>(h.0[1], l.0[1]),
                _mm512_alignr_epi64::<N>(h.0[2], l.0[2]),
            ])
        }
    }
    #[inline(always)]
    pub fn sq(self) -> F8 {
        unsafe {
            let [p, q, r] = self.0;
            let (a, b) = (cl::<0>(r, r), cl::<0x11>(r, r));
            W8([cl::<0>(p, p), a, x2(a, cl::<0>(q, q)), cl::<0x11>(p, p), b, x2(b, cl::<0x11>(q, q))]).red()
        }
    }
    #[inline(always)]
    pub fn mul(self, o: F8) -> F8 {
        let mut w = W8::zero();
        w.fma(self, o);
        w.red()
    }
}
impl W8 {
    #[inline(always)]
    pub fn zero() -> W8 {
        unsafe { W8([_mm512_setzero_si512(); 6]) }
    }
    #[inline(always)]
    pub fn fma(&mut self, a: F8, b: F8) {
        unsafe {
            let ([p, q, r], [x, y, z]) = (a.0, b.0);
            let (pq, pr, qr, xy, xz, yz) = (x2(p, q), x2(p, r), x2(q, r), x2(x, y), x2(x, z), x2(y, z));
            let s = &mut self.0;
            macro_rules! h {
                ($m:expr, $o:expr) => {
                    let (p0, p1) = (cl::<$m>(p, x), cl::<$m>(q, y));
                    let u = x2(p0, cl::<$m>(qr, yz));
                    s[$o] = x3(s[$o], u, x2(p1, cl::<$m>(r, z)));
                    s[$o + 1] = x3(s[$o + 1], u, cl::<$m>(pq, xy));
                    s[$o + 2] = x3(s[$o + 2], x2(p0, p1), cl::<$m>(pr, xz));
                };
            }
            h!(0, 0);
            h!(0x11, 3);
        }
    }
    #[inline(always)]
    pub fn red(self) -> F8 {
        unsafe {
            let f = |e: V, o: V| {
                let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o));
                let u = x3(hi, _mm512_srli_epi64::<60>(hi), _mm512_srli_epi64::<61>(hi));
                x3(x3(lo, u, _mm512_add_epi64(u, u)), _mm512_slli_epi64::<3>(u), _mm512_slli_epi64::<4>(u))
            };
            F8([f(self.0[0], self.0[3]), f(self.0[1], self.0[4]), f(self.0[2], self.0[5])])
        }
    }
    /// only for sum(): both halves go to one accumulator
    #[inline(always)]
    pub fn fmak(&mut self, a: F8, k: V) {
        unsafe {
            for l in 0..3 {
                self.0[l] = x3(self.0[l], cl::<0>(a.0[l], k), cl::<0x11>(a.0[l], k));
            }
        }
    }
    #[inline(always)]
    pub fn fmk(&mut self, a: F8, k: V) {
        unsafe {
            for l in 0..3 {
                self.0[l] = x2(self.0[l], cl::<0>(a.0[l], k));
                self.0[3 + l] = x2(self.0[3 + l], cl::<0x11>(a.0[l], k));
            }
        }
    }
    /// sum of the lanes
    #[inline(always)]
    pub fn sum(self) -> F {
        unsafe {
            let f = |e: V, o: V| {
                let t = x2(e, o);
                let t = _mm256_xor_si256(_mm512_castsi512_si256(t), _mm512_extracti64x4_epi64::<1>(t));
                _mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256::<1>(t))
            };
            Wide(f(self.0[0], self.0[3]), f(self.0[1], self.0[4]), f(self.0[2], self.0[5])).red()
        }
    }
}
#[inline(always)]
pub fn dot8(a: &[F8], b: &[F8]) -> F {
    let mut w = W8::zero();
    for (x, y) in a.iter().zip(b) {
        w.fma(*x, *y);
    }
    w.sum()
}
/// sum_i v[i] k[i] in K, lane by lane
#[inline(always)]
pub fn dotk(v: &[V], k: &[u64]) -> V {
    unsafe {
        let mut w = W8::zero();
        for (v, k) in v.iter().zip(k) {
            let k = _mm512_set1_epi64(*k as i64);
            w.0[0] = x2(w.0[0], cl::<0>(*v, k));
            w.0[3] = x2(w.0[3], cl::<0x11>(*v, k));
        }
        w.red().0[0]
    }
}
/// eq_table, 8 lanes
fn eq_table(r: &[F], s: F) -> Vec<F> {
    if r.len() < 5 {
        return crate::field::eq_table(r, s);
    }
    let mut t = zeroed::<F>(1 << r.len());
    t[..8].copy_from_slice(&crate::field::eq_table(&r[..3], s));
    for b in 3..r.len() {
        let (x, p) = (F8::all(&r[b]), t.as_mut_ptr());
        for i in (0..1 << b).step_by(8) {
            unsafe {
                let u = F8::load(p.add(i));
                let y = u.mul(x);
                y.store(p.add(i + (1 << b)));
                u.add(y).store(p.add(i));
            }
        }
    }
    t
}
/// (a0, a1 | a2, a0+a1 | a0+a2, a1+a2): two carry-less multiplications give the six products
#[inline(always)]
fn ex(a: &F) -> V {
    unsafe {
        let v = _mm512_maskz_loadu_epi64(7, a.0.as_ptr() as _);
        x2(
            _mm512_permutexvar_epi64(_mm512_setr_epi64(0, 1, 2, 0, 0, 1, 3, 3), v),
            _mm512_permutexvar_epi64(_mm512_setr_epi64(3, 3, 3, 1, 2, 2, 3, 3), v),
        )
    }
}
#[derive(Clone, Copy)]
struct LoHi(V, V);
impl LoHi {
    #[inline(always)]
    fn zero() -> LoHi {
        unsafe { LoHi(_mm512_setzero_si512(), _mm512_setzero_si512()) }
    }
    #[inline(always)]
    fn fma(&mut self, a: V, b: V) {
        unsafe {
            self.0 = x2(self.0, cl::<0>(a, b));
            self.1 = x2(self.1, cl::<0x11>(a, b));
        }
    }
    #[inline(always)]
    fn wide(self) -> Wide {
        unsafe {
            let (p0, p1, p2, q01, q02, q12) = (
                _mm512_castsi512_si128(self.0),
                _mm512_castsi512_si128(self.1),
                _mm512_extracti32x4_epi32::<1>(self.0),
                _mm512_extracti32x4_epi32::<1>(self.1),
                _mm512_extracti32x4_epi32::<2>(self.0),
                _mm512_extracti32x4_epi32::<2>(self.1),
            );
            let u = _mm_xor_si128(p0, q12);
            Wide(_mm_ternarylogic_epi64(u, p1, p2, 0x96), _mm_xor_si128(u, q01), _mm_ternarylogic_epi64(p0, p1, q02, 0x96))
        }
    }
    #[inline(always)]
    fn red(self) -> F {
        self.wide().red()
    }
}
/// y_j = sum_i moore[j][i] s_i
pub fn moore_mul(s: &[F]) -> Vec<F> {
    let s = F8::pack(s);
    moore()
        .iter()
        .map(|m| unsafe {
            let mut w = W8::zero();
            for (s, m) in s.iter().zip(m.chunks(8)) {
                let m = _mm512_loadu_si512(m.as_ptr() as *const _);
                for l in 0..3 {
                    w.0[l] = x3(w.0[l], cl::<0>(s.0[l], m), cl::<0x11>(s.0[l], m));
                }
            }
            w.sum()
        })
        .collect()
}
#[inline(always)]
fn lanes(v: &[&[F]], i: usize) -> F8 {
    let mut o = [F::ZERO; 8];
    for (o, e) in o.iter_mut().zip(v) {
        *o = e[i];
    }
    unsafe { F8::load(o.as_ptr()) }
}
/// the first n entries of s * eq(r, .)
pub fn eq_pre(r: &[F], mut s: F, n: usize) -> Vec<F> {
    let m = (n.next_power_of_two().trailing_zeros() as usize).min(r.len());
    for x in &r[m..] {
        s = s * (F::ONE + *x);
    }
    if m < 2 || 4 * n >= 3 << m {
        let mut t = eq_table(&r[..m], s);
        t.resize(n, F::ZERO);
        return t;
    }
    let mut t = eq_table(&r[..m - 1], s);
    let h = t.len();
    for i in 0..h {
        let p = t[i] * r[m - 1];
        if i + h < n {
            t.push(p);
        }
        t[i] += p;
    }
    t
}
pub fn batch_inv(v: &[F]) -> Vec<F> {
    if v.iter().any(|x| x.is_zero()) {
        return v.iter().map(|x| x.inv()).collect();
    }
    let mut p = Vec::with_capacity(v.len());
    let mut a = F::ONE;
    for x in v {
        p.push(a);
        a = a * *x;
    }
    a = a.inv();
    for i in (0..v.len()).rev() {
        p[i] = p[i] * a;
        a = a * v[i];
    }
    p
}

/// (c0 A + c1 B + c2 C)(ej x eb), word-major: entry 8 * word + bit / 8
pub fn block_right(ej: &[F], eb: &[F], c: &[F]) -> Vec<F8> {
    if c[2] == F::ONE {
        br::<false>(ej, eb, c)
    } else {
        br::<true>(ej, eb, c)
    }
}
fn br<const G: bool>(ej: &[F], eb: &[F], c: &[F]) -> Vec<F8> {
    type W = [F8; 4];
    let mut out = zeroed::<F8>(191 * 8);
    let z = F8::zero();
    let e8 = F8::pack(&eb[..64]);
    let (c0, c1, c2) = (F8::all(&c[0]), F8::all(&c[1]), F8::all(&c[2]));
    let w32 = |q: usize| -> W {
        let e = F8::all(&ej[q / 2]);
        std::array::from_fn(|i| e.mul(e8[4 * (q & 1) + i]))
    };
    let x = |a: &W, b: &W| -> W { std::array::from_fn(|i| a[i].add(b[i])) };
    let cb = |a: F8, b: F8, u: F8| {
        let mut s = W8::zero();
        s.fma(a, c0);
        s.fma(b, c1);
        if G {
            s.fma(u, c2);
            s.red()
        } else {
            s.red().add(u)
        }
    };
    let cc = |u: F8| if G { u.mul(c2) } else { u };
    let one = F8::all(&(ej[J_LF] * eb[CTL]));
    let m: [W; 16] = std::array::from_fn(|i| w32(2 * J_M + i));
    let ow: [W; 8] = std::array::from_fn(|i| w32(2 * J_OUT + i));
    let mut v: [W; 16] = std::array::from_fn(|i| {
        if i < 8 {
            w32(2 * J_K + i)
        } else if i < 12 {
            std::array::from_fn(|b| one.mask((IV[i - 8] >> (8 * b)) as u8))
        } else {
            let mut w = w32(2 * J_T + i - 12);
            if i >= 14 {
                w[1..].fill(z);
            }
            w
        }
    });
    for j in 0..3 {
        for w in 0..4 {
            let e = F8::all(&(ej[J_LF] * eb[CTL + 1 + 2 * j + w / 2] * c[0]));
            let u = F8::all(&((ej[J_CUR + w] + ej[child(j) + w]) * c[1]));
            for i in 0..8 {
                out[(168 + 4 * j + w) * 8 + i] = e.add(u.mul(e8[i]));
            }
        }
    }
    let add = |out: &mut [F8], s: &W, y: &W, o: &W| {
        let k = x(&x(s, y), o);
        for i in 0..4 {
            let f = if i == 3 { 0x7f } else { 0xff };
            out[i] = cb(o[i].add(y[i]).mask(f), o[i].add(s[i]).mask(f), k[i].mask(f).add(F8::al::<1>(&k[(i + 1) & 3], &k[i])));
        }
    };
    let mut q = 0;
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            for hf in 0..2 {
                let mm = &m[SCHED[r][2 * g + hf]];
                let mj = w32(zq(q));
                let a = x(&v[ia], mm);
                for i in 0..4 {
                    out[4 * q + i] = cb(a[i], v[ib][i].add(mm[i]), mj[i].add(mm[i]));
                }
                let s = x(&a, &v[ib]);
                let y: W = std::array::from_fn(|i| F8::al::<7>(&mj[i], if i > 0 { &mj[i - 1] } else { &z }));
                let o = w32(zq(q + 1));
                add(&mut out[4 * q + 4..4 * q + 8], &s, &y, &o);
                let t = x(&v[id], &o);
                v[id] = std::array::from_fn(|i| t[(i + 2 - hf) & 3]);
                v[ia] = o;
                let o = if gone(q + 2) { x(&w32(zq(312 + 6 * (ic - 8) + 4)), &ow[ic - 8]) } else { w32(zq(q + 2)) };
                add(&mut out[4 * q + 8..4 * q + 12], &v[ic], &v[id], &o);
                let t = x(&v[ib], &o);
                v[ib] = if hf == 0 {
                    std::array::from_fn(|i| F8::al::<4>(&t[(i + 2) & 3], &t[(i + 1) & 3]))
                } else {
                    std::array::from_fn(|i| F8::al::<7>(&t[(i + 1) & 3], &t[i]))
                };
                v[ic] = o;
                q += 3;
            }
        }
    }
    for i in 0..8 {
        for k in 0..4 {
            out[(360 + i) * 4 + k] = cc(ow[i][k].add(v[i][k]).add(v[i + 8][k]));
        }
    }
    let e = F8::all(&(ej[J_LF] * eb[63] * c[0]));
    for i in 0..8 {
        let u = F8::all(&(ej[J_CUR + i / 2] + ej[J_K + i / 2]));
        for k in 0..4 {
            out[(374 + i) * 4 + k] = e.add(u.mul(e8[4 * (i & 1) + k]).add(v[8 + i][k]).mul(c1));
        }
    }
    let w = |j: usize| -> [F8; 8] {
        let e = F8::all(&ej[j]);
        std::array::from_fn(|i| e.mul(e8[i]))
    };
    let (xx, y, k, co, an) = (w(J_X), w(J_Y), w(J_C), w(J_CO), w(J_AND));
    for i in 0..8 {
        out[184 * 8 + i] =
            cb(xx[i].add(k[i]), y[i].add(k[i]), k[i].add(F8::al::<1>(if i < 7 { &k[i + 1] } else { &co[0] }, &k[i])));
        out[185 * 8 + i] = cc(if i == 0 { co[0].mask(0xfe).add(F8::al::<7>(&k[0], &z).mask(2)) } else { co[i] });
        out[186 * 8 + i] = cb(xx[i], y[i], an[i]);
    }
    out
}
/// e^T times matrix k of the sum block, column by column
fn left0(k: usize, e: &[F]) -> Vec<F> {
    static T: std::sync::OnceLock<Vec<Gr>> = std::sync::OnceLock::new();
    let g = &T.get_or_init(|| {
        let m = mats();
        (0..3)
            .map(|k| {
                Gr::new(
                    (0..64)
                        .flat_map(|i| (0..RW).map(move |j| ix(j, i)))
                        .flat_map(|r| {
                            m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize].iter().map(move |y| (*y as u32, r as u32, 0))
                        })
                        .collect(),
                    1 << 14,
                )
            })
            .collect()
    })[k];
    let mut i = 0;
    g.0.iter()
        .map(|&n| {
            let mut s = F::ZERO;
            while i < n as usize {
                s += unsafe { *e.get_unchecked(g.1.get_unchecked(i).0 as usize) };
                i += 1;
            }
            s
        })
        .collect()
}
/// Block matrices live in slots 3k..3k+3 of id 0; (right product, left product) per kind.
pub const KINDS: [(fn(&[F], &[F], &[F]) -> Vec<F8>, fn([F; 3], &[F], &[F]) -> Vec<F>); 2] =
    [(block_right, left_mul), (crate::wide::right2, crate::wide::left2)];

/// Glue matrices as groups (row, block, pattern). Rows: r local sums | r global sums | top segments; blocks: nl local | fixed. A pattern is a K-combination of table entries coef[slot] * y^kind * ej[word] (kind 3: a packed triple).
#[derive(Default)]
pub struct Comp {
    kb: usize,
    nl: usize,
    fb: Vec<u32>,
    r: usize,
    seg: Vec<(usize, usize)>,
    rows: usize,
    tab: Vec<(u8, u8, u8)>,
    n1: usize,
    pp: Vec<(u32, u32)>,
    un: Vec<u32>,
    tm: Vec<(u32, u64)>,
    gp: Vec<u32>,
    g: Vec<(u32, u32)>,
    bi: Vec<u32>,
    bp: Vec<u32>,
    bq: Vec<u32>,
    /// (row, pattern) by block and (row, block) by pattern
    gb: Gr,
    gt: Gr,
}
#[derive(Default)]
struct Gr(Vec<u32>, Vec<(u32, u32)>);
impl Gr {
    fn new(mut v: Vec<(u32, u32, u32)>, n: usize) -> Gr {
        v.sort();
        let mut e = vec![0; n];
        for (i, x) in v.iter().enumerate() {
            e[x.0 as usize] = i as u32 + 1;
        }
        for i in 1..n {
            e[i] = e[i].max(e[i - 1]);
        }
        Gr(e, v.iter().map(|x| (x.1, x.2)).collect())
    }
}
#[inline(always)]
fn sums<T>(e: &[u32], g: &[(u32, u32)], a: &[V], b: &[V], f: impl Fn(LoHi) -> T) -> Vec<T> {
    let mut i = 0;
    e.iter()
        .map(|&e| unsafe {
            let mut w = LoHi::zero();
            while i < e as usize {
                let g = g.get_unchecked(i);
                w.fma(*a.get_unchecked(g.0 as usize), *b.get_unchecked(g.1 as usize));
                i += 1;
            }
            f(w)
        })
        .collect()
}
/// row factors: summed per pair (many claims only), copy factor, expanded
pub struct Rw(Vec<F>, Vec<F>, Arc<Vec<V>>);
#[derive(Default)]
pub struct Cache(std::sync::OnceLock<Vec<Arc<Comp>>>, pub std::sync::Mutex<Vec<Vec<u64>>>);
impl Clone for Cache {
    fn clone(&self) -> Cache {
        Cache::default()
    }
}
/// Splits the matrices into rows common to sets of circuits and a rest each; M is unchanged, a common part is evaluated once.
pub fn share(r: &mut [Option<Circuit>]) {
    let mut cl: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
    for (i, c) in r.iter().enumerate() {
        if let Some(c) = c {
            cl.entry((c.kb, c.tb)).or_default().push(i);
        }
    }
    for ((_, tb), ids) in cl {
        fn m(c: &Option<Circuit>, s: usize) -> &Csr {
            let c = c.as_ref().unwrap();
            if c.tb == 0 {
                &c.top[s]
            } else {
                &c.rep[s]
            }
        }
        let mut sets: HashMap<Vec<usize>, (usize, Vec<(usize, usize)>)> = HashMap::new();
        for s in 0..NS {
            for n in 0..ids.iter().map(|i| m(&r[*i], s).ptr.len()).max().unwrap() {
                let mut l: Vec<usize> =
                    ids.iter().copied().filter(|i| n < m(&r[*i], s).ptr.len() && !m(&r[*i], s).row(n).is_empty()).collect();
                while l.len() > 1 {
                    let a = m(&r[l[0]], s).row(n);
                    let (x, y): (Vec<usize>, Vec<usize>) = l.iter().partition(|i| m(&r[**i], s).row(n) == a);
                    if x.len() > 1 {
                        let e = sets.entry(x).or_default();
                        e.0 += a.len();
                        e.1.push((s, n));
                    }
                    l = y;
                }
            }
        }
        let cut = |c: &Circuit, keep: &dyn Fn(usize, usize) -> bool, rest: bool| {
            let mut p = Circuit::empty(&c.sh);
            (p.kb, p.tb) = (c.kb, c.tb);
            if tb > 0 && rest {
                p.top = c.top.clone();
            }
            for s in 0..NS {
                let (a, o) = if tb == 0 { (&c.top[s], &mut p.top[s]) } else { (&c.rep[s], &mut p.rep[s]) };
                for n in 0..a.ptr.len() {
                    if keep(s, n) {
                        o.ent.extend(a.row(n));
                    }
                    o.ptr.push(o.ent.len() as u32);
                }
                while (tb == 0 || !rest) && o.ptr.len() > 0 && o.row(o.ptr.len() - 1).is_empty() {
                    o.ptr.pop();
                }
            }
            Arc::new(p.comp())
        };
        let mut out: HashMap<usize, (std::collections::HashSet<(usize, usize)>, Vec<Arc<Comp>>)> = HashMap::new();
        for (x, (w, rows)) in sets {
            if w * (x.len() - 1) < 3000 {
                continue;
            }
            let h: std::collections::HashSet<_> = rows.iter().copied().collect();
            let p = cut(
                x.iter().map(|i| r[*i].as_ref().unwrap()).min_by_key(|c| c.sh.cap()).unwrap(),
                &|s, n| h.contains(&(s, n)),
                false,
            );
            for i in x {
                let e = out.entry(i).or_default();
                e.0.extend(&h);
                e.1.push(p.clone());
            }
        }
        for (i, (h, mut p)) in out {
            let c = r[i].as_mut().unwrap();
            p.push(cut(c, &|s, n| !h.contains(&(s, n)), true));
            c.cache.0 = p.into();
        }
    }
}
/// the distinct parts, each with the ids that use it; csum sums their coefficients in the selector table es
fn gather(r: &[Option<Circuit>], n: usize) -> Vec<(Arc<Comp>, Vec<usize>)> {
    let mut o: Vec<(Arc<Comp>, Vec<usize>)> = vec![];
    for (i, c) in r[..n].iter().enumerate().skip(1) {
        for p in c.iter().flat_map(|c| c.parts()) {
            match o.iter_mut().find(|x| Arc::ptr_eq(&x.0, p)) {
                Some(x) => x.1.push(i),
                None => o.push((p.clone(), vec![i])),
            }
        }
    }
    o
}
fn csum(es: &[F], ids: &[usize]) -> Vec<F> {
    (0..NS).map(|s| ids.iter().fold(F::ZERO, |a, i| a + es[NS * i + s])).collect()
}
impl Circuit {
    pub fn parts(&self) -> &[Arc<Comp>] {
        self.cache.0.get_or_init(|| vec![Arc::new(self.comp())])
    }
    pub fn comp(&self) -> Comp {
        {
            let kb = self.kb;
            assert!(kb <= 8);
            let flat = self.tb == 0;
            let mx = |m: &[Csr]| m.iter().map(|x| x.ptr.len()).max().unwrap();
            let mut c = Comp {
                kb,
                nl: if flat {
                    self.top.iter().flat_map(|m| &m.ent).map(|e| (e.0 as usize >> 8) + 1).max().unwrap_or(1)
                } else {
                    self.sh.cap() >> kb
                },
                r: mx(if flat { &self.top } else { &self.rep }),
                ..Default::default()
            };
            c.rows = if flat { c.r } else { 2 * c.r };
            let mut off = [0; NS];
            if !flat {
                let mut b: Vec<usize> = (0..NS).filter(|s| !self.top[*s].ptr.is_empty()).map(|s| self.base(s)).collect();
                b.sort();
                b.dedup();
                for b in b {
                    let mut n = 0;
                    for s in 0..NS {
                        if self.base(s) == b {
                            off[s] = c.rows;
                            n = n.max(self.top[s].ptr.len());
                        }
                    }
                    c.seg.push((b, n));
                    c.rows += n;
                }
            }
            let (mut tab, mut pat, mut fb, mut g) = (HashMap::new(), HashMap::new(), HashMap::new(), vec![]);
            let mut ps: Vec<Vec<(u32, u64)>> = vec![];
            for s in 0..NS {
                for (top, m) in [(false, &self.rep[s]), (true, &self.top[s])] {
                    for n in 0..m.ptr.len() {
                        for e in m.row(n).chunk_by(|a, b| a.0 >> 8 == b.0 >> 8) {
                            let b = e[0].0 >> 8;
                            let mut p = vec![];
                            let mut i = 0;
                            let mut t = |k: usize, j: u32| {
                                let l = c.tab.len() as u32;
                                *tab.entry((s, k, j & 255)).or_insert_with(|| {
                                    c.tab.push((s as u8, k as u8, j as u8));
                                    l
                                })
                            };
                            while i < e.len() {
                                let k = e[i].1 .0[0];
                                if i + 2 < e.len()
                                    && e[i + 2].0 == e[i].0 + 2
                                    && [e[i].1 .0, e[i + 1].1 .0, e[i + 2].1 .0] == [[k, 0, 0], [0, k, 0], [0, 0, k]]
                                {
                                    p.push((t(3, e[i].0), k));
                                    i += 3;
                                } else {
                                    for l in 0..3 {
                                        if e[i].1 .0[l] != 0 {
                                            p.push((t(l, e[i].0), e[i].1 .0[l]));
                                        }
                                    }
                                    i += 1;
                                }
                            }
                            let pi = if p.len() == 1 && p[0].1 == 1 {
                                p[0].0
                            } else {
                                let l = ps.len() as u32;
                                1 << 31
                                    | *pat.entry(p.clone()).or_insert_with(|| {
                                        ps.push(p);
                                        l
                                    })
                            };
                            let loc = flat || (!top && b as usize >= self.tb);
                            let bi = if loc {
                                b >> kb
                            } else {
                                let l = c.fb.len() as u32;
                                c.nl as u32
                                    + *fb.entry(b).or_insert_with(|| {
                                        c.fb.push(b);
                                        l
                                    })
                            };
                            g.push((
                                if loc {
                                    n
                                } else if top {
                                    off[s] + n
                                } else {
                                    c.r + n
                                },
                                bi,
                                pi,
                            ));
                        }
                    }
                }
            }
            c.n1 = c.tab.len();
            for p in &ps {
                c.un.extend(p.iter().filter(|x| x.1 == 1).map(|x| x.0));
                c.tm.extend(p.iter().filter(|x| x.1 != 1));
                c.pp.push((c.un.len() as u32, c.tm.len() as u32));
            }
            g.sort();
            c.gp = vec![0; c.rows];
            for (i, x) in g.iter().enumerate() {
                c.gp[x.0] = i as u32 + 1;
            }
            for i in 1..c.rows {
                c.gp[i] = c.gp[i].max(c.gp[i - 1]);
            }
            c.g = g.iter().map(|x| (x.1, if x.2 >> 31 == 1 { (x.2 ^ 1 << 31) + c.n1 as u32 } else { x.2 })).collect();
            // groups of one row and block merge into one, under the sum of their patterns
            let (mut i, mut m, mut sum) = (0, vec![], HashMap::new());
            for e in &mut c.gp {
                for q in c.g[i..*e as usize].chunk_by(|a, b| a.0 == b.0) {
                    m.push((
                        q[0].0,
                        if q.len() == 1 {
                            q[0].1
                        } else {
                            *sum.entry(q.iter().map(|x| x.1).collect::<Vec<_>>()).or_insert_with(|| {
                                c.un.extend(q.iter().map(|x| x.1));
                                c.pp.push((c.un.len() as u32, c.tm.len() as u32));
                                (c.n1 + c.pp.len() - 1) as u32
                            })
                        },
                    ));
                }
                i = *e as usize;
                *e = m.len() as u32;
            }
            c.g = m;
            // distinct (block, pattern) pairs by block: bi per group, bp ends per block, bq patterns
            let mut d = c.g.clone();
            d.sort();
            d.dedup();
            c.bi = c.g.iter().map(|x| d.binary_search(x).unwrap() as u32).collect();
            c.bq = d.iter().map(|x| x.1).collect();
            c.bp = vec![0; c.nl + c.fb.len()];
            for (i, x) in d.iter().enumerate() {
                c.bp[x.0 as usize] = i as u32 + 1;
            }
            for i in 1..c.bp.len() {
                c.bp[i] = c.bp[i].max(c.bp[i - 1]);
            }
            let g: Vec<u32> = (0..c.rows)
                .flat_map(|r| std::iter::repeat_n(r as u32, (c.gp[r] - if r > 0 { c.gp[r - 1] } else { 0 }) as usize))
                .collect();
            c.gb = Gr::new(g.iter().zip(&c.g).map(|(a, x)| (x.0, *a, x.1)).collect(), c.bp.len());
            c.gt = Gr::new(g.iter().zip(&c.g).map(|(a, x)| (x.1, *a, x.0)).collect(), c.n1 + c.pp.len());
            c
        }
    }
}
#[inline(always)]
fn ym(a: F) -> F {
    let [x, y, z] = a.0;
    F([z, x ^ z, y])
}
impl Comp {
    fn pats(&self, coef: &[F], ej: &[F]) -> Vec<F> {
        let mut t = Vec::with_capacity(self.n1 + self.pp.len());
        t.extend(self.tab.iter().map(|&(s, k, j)| {
            let (e, j) = (ej[j as usize], j as usize);
            coef[s as usize]
                * match k {
                    0 => e,
                    1 => ym(e),
                    2 => ym(ym(e)),
                    _ => e + ym(ej[j + 1] + ym(ej[j + 2])),
                }
        }));
        let (mut a, mut b) = (0, 0);
        for &(u, v) in &self.pp {
            let mut s = F::ZERO;
            unsafe {
                while a < u as usize {
                    s += *t.get_unchecked(*self.un.get_unchecked(a) as usize);
                    a += 1;
                }
                if b < v as usize {
                    let mut w = Wide::zero();
                    while b < v as usize {
                        let x = self.tm.get_unchecked(b);
                        w.acc(t.get_unchecked(x.0 as usize).widek(x.1));
                        b += 1;
                    }
                    s += w.red();
                }
            }
            t.push(s);
        }
        t
    }
    /// block factors at the point p (local ones without their copy factor el), and el
    fn blocks(&self, p: &[F]) -> (Vec<F>, Vec<F>) {
        let el = eq_table(&p[..self.kb], F::ONE);
        let mut b = eq_pre(&p[self.kb..], F::ONE, self.nl);
        for &f in &self.fb {
            b.push(b[f as usize >> self.kb] * el[f as usize & (el.len() - 1)]);
        }
        (b, el)
    }
    /// row factors at the point p summed per (block, pattern) pair, and the copy factor
    pub fn rowsat(&self, p: &[F], er: &[F], ev: &Arc<Vec<V>>, many: bool) -> Rw {
        let pre = self.kb == 0 && self.rows == self.r && er.len() >= self.r;
        let mut r = if pre { vec![] } else { eq_pre(&p[self.kb..], F::ONE, self.r) };
        if self.rows > self.r {
            r.extend_from_within(..);
            let (l, h) = (
                eq_table(&p[..8], F::ONE),
                eq_pre(&p[8..], F::ONE, self.seg.iter().map(|s| (s.0 + s.1 >> 8) + 1).max().unwrap_or(1)),
            );
            for &(b, n) in &self.seg {
                r.extend((b..b + n).map(|i| l[i & 255] * h[i >> 8]));
            }
        }
        let mut u = vec![F::ZERO; self.bq.len() * many as usize];
        let mut i = 0;
        if many {
            for (&e, x) in self.gp.iter().zip(if pre { er } else { &r }) {
                for &b in &self.bi[i..e as usize] {
                    u[b as usize] += *x;
                }
                i = e as usize;
            }
        }
        Rw(u, eq_table(&p[..self.kb], F::ONE), if pre { ev.clone() } else { Arc::new(r.iter().map(ex).collect()) })
    }
    /// sum_slot coef M (blk x ej), and the pattern values
    fn right(&self, coef: &[F], ej: &[F], blk: &[F], eb: &[F]) -> (Sv, Vec<F>) {
        let t = self.pats(coef, ej);
        let own;
        let (b, el) = if self.kb == 0 && self.fb.is_empty() && eb.len() >= self.nl {
            (eb, vec![F::ONE])
        } else {
            own = self.blocks(blk);
            (&own.0[..], own.1.clone())
        };
        let (b, u): (Vec<V>, Vec<V>) = (b[..self.bp.len()].iter().map(ex).collect(), t.iter().map(ex).collect());
        let mut i = 0;
        let n = self
            .gp
            .iter()
            .map(|&e| unsafe {
                if i == e as usize {
                    return F::ZERO;
                }
                let mut w = LoHi::zero();
                while i < e as usize {
                    let g = self.g.get_unchecked(i);
                    w.fma(*b.get_unchecked(g.0 as usize), *u.get_unchecked(g.1 as usize));
                    i += 1;
                }
                w.red()
            })
            .collect();
        (Sv { el, n, r: self.r, two: self.rows > self.r, seg: self.seg.clone() }, t)
    }
    fn pats8(&self, coef: &[F8], ej: &[F8], t: &mut Vec<F8>) {
        let y8 = |a: F8| F8([a.0[2], x2(a.0[0], a.0[2]), a.0[1]]);
        t.clear();
        t.extend(self.tab.iter().map(|&(s, k, j)| {
            let (e, j) = (ej[j as usize], j as usize);
            coef[s as usize].mul(match k {
                0 => e,
                1 => y8(e),
                2 => y8(y8(e)),
                _ => e.add(y8(ej[j + 1].add(y8(ej[j + 2])))),
            })
        }));
        let (mut a, mut c) = (0, 0);
        for &(u, v) in &self.pp {
            let mut s = F8::zero();
            for x in &self.un[a..u as usize] {
                s = s.add(t[*x as usize]);
            }
            a = u as usize;
            if c < v as usize {
                let mut w = W8::zero();
                for x in &self.tm[c..v as usize] {
                    unsafe {
                        let (k, p): (V, F8) = (_mm512_set1_epi64(x.1 as i64), t[x.0 as usize]);
                        for l in 0..3 {
                            w.0[l] = x2(w.0[l], cl::<0>(p.0[l], k));
                            w.0[3 + l] = x2(w.0[3 + l], cl::<0x11>(p.0[l], k));
                        }
                    }
                }
                c = v as usize;
                s = s.add(w.red());
            }
            t.push(s);
        }
    }
    fn left8(&self, t: &[F8], u: &[F], n: &mut Vec<F8>) {
        if n.len() < self.bp.len() {
            n.resize(self.bp.len(), F8::zero());
        }
        let mut i = 0;
        for (o, &e) in n.iter_mut().zip(&self.bp) {
            if i == e as usize {
                continue;
            }
            let mut w = W8::zero();
            while i < e as usize {
                w.fma(F8::all(&u[i]), t[self.bq[i] as usize]);
                i += 1;
            }
            *o = o.add(w.red());
        }
    }
    fn flat(&self) -> bool {
        self.kb == 0 && self.rows == self.r && self.fb.is_empty()
    }
    /// right for 8 claims, one per lane, added to n; b: the local block factors
    fn right8(&self, t: &[F8], b: &[F8], el: &[F8], n: &mut Vec<F8>) {
        let fb: Vec<F8> = self.fb.iter().map(|&f| b[f as usize >> self.kb].mul(el[f as usize & (el.len() - 1)])).collect();
        if n.len() < self.rows {
            n.resize(self.rows, F8::zero());
        }
        let mut j = 0;
        for (o, &e) in n.iter_mut().zip(&self.gp) {
            let mut w = W8::zero();
            if j == e as usize {
                continue;
            }
            while j < e as usize {
                let (k, h) = (self.g[j].0 as usize, self.g[j].1 as usize);
                if let Some(x) = self.g.get(j + 6) {
                    for l in 0..3 {
                        unsafe {
                            _mm_prefetch::<_MM_HINT_T0>(&t[x.1 as usize].0[l] as *const V as _);
                        }
                    }
                }
                w.fma(if k < self.nl { b[k] } else { fb[k - self.nl] }, t[h]);
                j += 1;
            }
            *o = o.add(w.red());
        }
    }
    /// up to 8 claims, one per lane
    fn left(&self, t: &[&[F]], rw: &Rw) -> Vec<Sv> {
        let mut n: Vec<Vec<F>> = t.iter().map(|_| Vec::with_capacity(self.bp.len())).collect();
        if t.len() < 3 {
            for (n, t) in n.iter_mut().zip(t) {
                let t: Vec<V> = t.iter().map(ex).collect();
                *n = sums(&self.gb.0, &self.gb.1, &rw.2, &t, LoHi::red);
            }
        } else {
            let t: Vec<F8> = (0..t[0].len()).map(|i| lanes(t, i)).collect();
            let mut o = vec![];
            self.left8(&t, &rw.0, &mut o);
            n = unl(&o, n.len());
        }
        n.into_iter()
            .map(|n| Sv { el: rw.1.clone(), n, r: self.nl, two: false, seg: self.fb.iter().map(|&b| (b as usize, 1)).collect() })
            .collect()
    }
    /// pm[slot * 256 + word] at row factors rw and block point blk
    fn words(&self, rw: &Rw, blk: &[F], eb: &[F]) -> Vec<F> {
        let (mut b, el) = if self.kb == 0 && self.fb.is_empty() && eb.len() >= self.nl {
            (eb[..self.nl].to_vec(), vec![F::ONE])
        } else {
            self.blocks(blk)
        };
        let u = dot(&el, &rw.1);
        if self.kb > 0 {
            for x in &mut b[..self.nl] {
                *x = *x * u;
            }
        }
        let mut w = sums(&self.gt.0, &self.gt.1, &rw.2, &b.iter().map(ex).collect::<Vec<_>>(), LoHi::wide);
        for (p, &(u, v)) in self.pp.iter().enumerate().rev() {
            let (mut a, mut c) = if p > 0 { (self.pp[p - 1].0 as usize, self.pp[p - 1].1 as usize) } else { (0, 0) };
            let x = w[self.n1 + p];
            while a < u as usize {
                w[self.un[a] as usize].acc(x);
                a += 1;
            }
            if c < v as usize {
                let x = x.red();
                while c < v as usize {
                    w[self.tm[c].0 as usize].acc(x.widek(self.tm[c].1));
                    c += 1;
                }
            }
        }
        let mut o = vec![F::ZERO; NS * 256];
        for (x, &(s, k, j)) in w.iter().zip(&self.tab) {
            let (x, i) = (x.red(), s as usize * 256 + j as usize);
            match k {
                0 => o[i] += x,
                1 => o[i] += ym(x),
                2 => o[i] += ym(ym(x)),
                _ => {
                    o[i] += x;
                    o[i + 1] += ym(x);
                    o[i + 2] += ym(ym(x));
                }
            }
        }
        o
    }
}
/// The vector v[i * k + c] = n[i] el[c] (+ n[r + i]) plus segments (base, length) holding the rest of n.
#[derive(Default)]
pub struct Sv {
    el: Vec<F>,
    n: Vec<F>,
    r: usize,
    two: bool,
    seg: Vec<(usize, usize)>,
}
impl Sv {
    /// o[l] += sum_h u[h] v[256 h + l]
    fn lo(&self, u: &[F], o: &mut [F]) {
        let q = 256 / self.el.len();
        if self.n.is_empty() {
            return;
        }
        let col = |n: &[F]| -> Vec<F> {
            if q >= 8 {
                let mut o = vec![F8::zero(); q / 8];
                for (n, u) in n.chunks(8 * q).zip(u.chunks(8)) {
                    for (j, o) in o.iter_mut().enumerate() {
                        let mut w = W8::zero();
                        for (c, u) in n.chunks(q).zip(u) {
                            w.fma(ld8(&c[c.len().min(8 * j)..]), F8::all(u));
                        }
                        *o = o.add(w.red());
                    }
                }
                return o.iter().flat_map(|w| w.un()).collect();
            }
            let mut w = vec![Wide::zero(); q];
            for (c, u) in n.chunks(q).zip(u) {
                for (w, x) in w.iter_mut().zip(c) {
                    w.acc(x.wide(u));
                }
            }
            w.iter().map(|w| w.red()).collect()
        };
        for (o, a) in o.chunks_mut(self.el.len()).zip(col(&self.n[..self.r])) {
            if q == 256 {
                o[0] += a
            } else {
                for (o, e) in o.iter_mut().zip(&self.el) {
                    *o += a * *e;
                }
            }
        }
        let mut i = self.r;
        if self.two {
            for (o, a) in o.chunks_mut(self.el.len()).zip(col(&self.n[i..2 * i])) {
                for o in o {
                    *o += a;
                }
            }
            i *= 2;
        }
        if !self.seg.is_empty() {
            let mut w = [Wide::zero(); 256];
            for &(b, n) in &self.seg {
                for x in b..b + n {
                    w[x & 255].acc(self.n[i].wide(&u[x >> 8]));
                    i += 1;
                }
            }
            for (o, w) in o.iter_mut().zip(w) {
                *o += w.red();
            }
        }
    }
    /// o[h] += sum_l e[l] v[256 h + l], e = eq(p, .)
    fn hi(&self, e: &[F], o: &mut [F]) {
        let k = self.el.len();
        let q = 256 / k;
        let own: Vec<F>;
        let f = if k == 1 {
            e
        } else {
            own = e.chunks(k).map(|c| dot(c, &self.el)).collect();
            &own
        };
        if self.n.is_empty() {
            return;
        }
        let f = F8::pack(f);
        for (o, c) in o.iter_mut().zip(self.n[..self.r].chunks(q)) {
            *o += vdot(c, &f);
        }
        let mut i = self.r;
        if self.two {
            let f: Vec<F> = e.chunks(k).map(|c| c.iter().fold(F::ZERO, |s, x| s + *x)).collect();
            let f = F8::pack(&f);
            for (o, c) in o.iter_mut().zip(self.n[i..2 * i].chunks(q)) {
                *o += vdot(c, &f);
            }
            i *= 2;
        }
        for &(b, n) in &self.seg {
            let mut x = b;
            while x < b + n {
                let y = (b + n).min((x | 255) + 1);
                o[x >> 8] += dot(&self.n[i..i + y - x], &e[x & 255..]);
                i += y - x;
                x = y;
            }
        }
    }
}
/// One claim u^T M v with u = uh x ul (8 low variables), v = sel x blk x ej: the parts of M v and their collapse lo over uh.
#[derive(Default)]
pub struct Pv {
    pub ul: Vec<F>,
    pub uh: Vec<F>,
    pub lo: Vec<F>,
    sel: (usize, Vec<F>),
    ej: Vec<F>,
    blk: Vec<F>,
    raw: Vec<F>,
    b: Vec<(usize, [F; 3], Vec<F8>)>,
    g: Vec<(Arc<Comp>, Vec<F>, Sv, Vec<F>)>,
    /// from all_many: (selector, word tables) of its group, lane; flat entries of g then hold no patterns
    grp: Option<(std::sync::Arc<[Vec<F8>; 2]>, usize)>,
}
impl Pv {
    pub fn new(ul: Vec<F>, uh: Vec<F>, word: &[F], blk: &[F]) -> Pv {
        Pv { ul, uh, lo: vec![F::ZERO; 256], ej: eq_table(word, F::ONE), blk: blk.to_vec(), ..Default::default() }
    }
    pub fn at(row: &[F], word: &[F], blk: &[F]) -> Pv {
        Pv::new(eq_table(&row[..8], F::ONE), eq_table(&row[8..], F::ONE), word, blk)
    }
    /// the block factor is this table on the first 64 blocks
    pub fn raw(mut self, s: Vec<F>) -> Pv {
        self.raw = s;
        self
    }
    pub fn block(mut self, kind: usize, c: [F; 3]) -> Pv {
        let n = KINDS[kind].0(&self.ej, &if self.raw.is_empty() { eq_pre(&self.blk, F::ONE, 64) } else { self.raw.clone() }, &c);
        let u = F8::pack(&self.uh[..64]);
        for (o, r) in self.lo.iter_mut().zip(n.chunks(8)) {
            *o += dot8(r, &u);
        }
        self.b.push((kind, c, n));
        self.sel = (3 * kind, c.to_vec());
        self
    }
    fn part(&mut self, p: &Arc<Comp>, coef: Vec<F>, eb: &[F]) {
        let (mut s, t) = p.right(&coef, &self.ej, &self.blk, eb);
        if let Some(g) = self.g.iter_mut().find(|g| g.0.flat() && p.flat()) {
            if g.2.r < s.r {
                std::mem::swap(&mut g.2, &mut s);
            }
            for (a, b) in g.2.n.iter_mut().zip(std::mem::take(&mut s.n)) {
                *a += b;
            }
            s.r = 0;
        }
        self.g.push((p.clone(), coef, s, t));
    }
    fn done(&mut self) {
        for g in &self.g {
            g.2.lo(&self.uh, &mut self.lo);
        }
    }
    fn eb<'a>(&self, p: impl Iterator<Item = &'a Arc<Comp>>) -> Vec<F> {
        eq_pre(&self.blk, F::ONE, p.filter(|p| p.kb == 0).map(|p| p.nl).max().unwrap_or(1))
    }
    pub fn glue(mut self, id: usize, c: &Circuit, coef: &[F]) -> Pv {
        let eb = self.eb(c.parts().iter());
        for p in c.parts() {
            self.part(p, coef[..NS].to_vec(), &eb);
        }
        self.done();
        self.sel = (NS * id, coef[..NS].to_vec());
        self
    }
    /// all circuits of the table r under the selector point
    pub fn all(mut self, r: &[Option<Circuit>], sel: &[F]) -> Pv {
        let es = eq_table(sel, F::ONE);
        for k in 0..KINDS.len() {
            self = self.block(k, es[3 * k..3 * k + 3].try_into().unwrap());
        }
        let g = gather(r, es.len() / NS);
        let eb = self.eb(g.iter().map(|x| &x.0));
        for (p, ids) in &g {
            let c = csum(&es, ids);
            self.part(p, c, &eb);
        }
        self.done();
        self.sel = (0, es);
        self
    }
    pub fn val(&self) -> F {
        dot(&self.lo, &self.ul)
    }
    /// names the circuit of a single glue claim
    pub fn id(mut self, id: usize) -> Pv {
        self.sel.0 = NS * id;
        self
    }
    fn hi(&self, e: &[F]) -> Vec<F> {
        let mut o = vec![F::ZERO; self.uh.len()];
        for g in &self.g {
            g.2.hi(e, &mut o);
        }
        for b in &self.b {
            for h in [0, 2, 4, 6] {
                let (mut w, mut x) = (W8::zero(), W8::zero());
                for (r, e) in b.2.chunks_exact(8).zip(e) {
                    let e = F8::all(e);
                    w.fma(r[h], e);
                    x.fma(r[h + 1], e);
                }
                for (o, a) in o[8 * h..].iter_mut().zip(w.red().un().into_iter().chain(x.red().un())) {
                    *o += a;
                }
            }
        }
        o
    }
}
fn unl(v: &[F8], n: usize) -> Vec<Vec<F>> {
    let mut o: Vec<Vec<F>> = (0..n).map(|_| zeroed(v.len())).collect();
    for (k, c) in v.chunks(64).enumerate() {
        for (l, o) in o.iter_mut().enumerate() {
            for (o, x) in o[64 * k..].iter_mut().zip(c) {
                let p = x as *const F8 as *const u64;
                *o = unsafe { F([*p.add(l), *p.add(8 + l), *p.add(16 + l)]) };
            }
        }
    }
    o
}
/// Pv::at(row, word, blk).all(r, sel) for many points [row, word, blk, sel] of one format, 8 at a time; circuits without copies share one vector.
pub fn all_many(r: &[Option<Circuit>], p: &[[Vec<F>; 4]]) -> Vec<Pv> {
    use rayon::prelude::*;
    assert!(p.iter().all(|x| (0..4).all(|i| x[i].len() == p[0][i].len())));
    p.par_chunks(8)
        .flat_map_iter(|p| {
            if p.len() < 4 {
                return p.iter().map(|p| Pv::at(&p[0], &p[1], &p[2]).all(r, &p[3])).collect();
            }
            let no = vec![None; r.len()];
            let mut v: Vec<Pv> = p.iter().map(|p| Pv::at(&p[0], &p[1], &p[2]).all(&no, &p[3])).collect();
            let pt = gather(r, v[0].sel.1.len() / NS);
            let pk = |t: Vec<Vec<F>>| -> Vec<F8> {
                let t: Vec<&[F]> = t.iter().map(|x| &x[..]).collect();
                (0..t[0].len()).map(|i| lanes(&t, i)).collect()
            };
            let (es, ej) = (
                pk(v.iter().map(|x| pt.iter().flat_map(|p| csum(&x.sel.1, &p.1)).collect()).collect()),
                pk(v.iter().map(|x| x.ej.clone()).collect()),
            );
            let b: Vec<_> = (0..9)
                .map(|k| {
                    pt.iter().filter(|c| c.0.kb == k).map(|c| c.0.nl).max().map(|n| {
                        (
                            {
                                let x = pk(p.iter().map(|p| p[2][k..].to_vec()).collect());
                                let mut t = vec![F8::all(&F::ONE)];
                                for (b, x) in x.iter().enumerate().rev() {
                                    let m = n.div_ceil(1 << b);
                                    t = t
                                        .iter()
                                        .flat_map(|e| {
                                            let p = e.mul(*x);
                                            [e.add(p), p]
                                        })
                                        .take(m)
                                        .collect();
                                }
                                t.resize(n, F8::zero());
                                t
                            },
                            pk(p.iter().map(|p| eq_table(&p[2][..k], F::ONE)).collect()),
                        )
                    })
                })
                .collect();
            let (mut sum, mut at, mut t) = (vec![], None, vec![]);
            for (i, (c, ids)) in pt.iter().enumerate() {
                let (flat, (b, el), mut n) = (c.flat(), b[c.kb].as_ref().unwrap(), vec![]);
                c.pats8(&es[NS * i..], &ej, &mut t);
                c.right8(&t, b, el, if flat { &mut sum } else { &mut n });
                if flat {
                    at = Some(v[0].g.len());
                    t.clear();
                }
                for (((x, t), n), el) in v.iter_mut().zip(unl(&t, p.len())).zip(unl(&n, p.len())).zip(unl(el, p.len())) {
                    let s = Sv { el, r: c.r.min(n.len()), n, two: c.rows > c.r, seg: c.seg.clone() };
                    s.lo(&x.uh, &mut x.lo);
                    x.g.push((c.clone(), csum(&x.sel.1, ids), s, t));
                }
            }
            if let Some(a) = at {
                for (x, n) in v.iter_mut().zip(unl(&sum, p.len())) {
                    let s = &mut x.g[a].2;
                    (s.r, s.n) = (n.len(), n);
                    s.lo(&x.uh, &mut x.lo);
                }
            }
            let a = std::sync::Arc::new([es, ej]);
            for (l, x) in v.iter_mut().enumerate() {
                x.grp = Some((a.clone(), l));
            }
            v
        })
        .collect()
}
type Ps = Vec<(Vec<F>, Vec<F>)>;
pub fn msg(ps: &Ps) -> [F; 2] {
    let (mut s, mut t) = (Wide::zero(), Wide::zero());
    for (a, b) in ps {
        if a.len() == 1 {
            let w = a[0].wide(&b[0]);
            s.acc(w);
            t.acc(w);
        } else {
            for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
                s.acc(p[0].wide(&q[0]));
                t.acc((p[0] + p[1]).wide(&(q[0] + q[1])));
            }
        }
    }
    [s.red(), t.red()]
}
pub fn bind(ps: &mut Ps, x: F) {
    for (a, b) in ps {
        for v in [a, b] {
            let n = v.len();
            if n == 1 {
                v[0] = v[0] + x * v[0];
            } else {
                for i in 0..n / 2 {
                    v[i] = v[2 * i] + x * (v[2 * i] + v[2 * i + 1]);
                }
                v.truncate(n / 2);
            }
        }
    }
}
/// Prover side of the accumulation sumcheck (rows, blocks, words, selector); round(message) returns the challenge. Returns M at the final point.
pub fn accumulate(
    r: &[Option<Circuit>],
    (ng, ib, nb): (usize, usize, usize),
    cl: &[&Pv],
    mu: &[F],
    mut round: impl FnMut([F; 2]) -> F,
) -> F {
    use rayon::prelude::*;
    let one = F::ONE;
    let mut run = |ps: &mut Ps, n: usize| -> Vec<F> {
        (0..n)
            .map(|_| {
                let x = round(msg(ps));
                bind(ps, x);
                x
            })
            .collect()
    };
    let sc = |v: &[F], s: F| -> Vec<F> { v.iter().map(|x| *x * s).collect() };
    let mut ps: Ps = cl.iter().zip(mu).map(|(c, m)| (sc(&c.ul, *m), c.lo.clone())).collect();
    let mut pr = run(&mut ps, 8);
    let ew = eq_table(&pr, one);
    ps = cl.par_iter().zip(&ps).map(|(c, p)| (sc(&c.uh, p.0[0]), c.hi(&ew))).collect();
    pr.extend(run(&mut ps, ng - 8));
    let pt = gather(r, 1 << ib);
    let at = |p: &Arc<Comp>| pt.iter().position(|x| Arc::ptr_eq(&x.0, p)).unwrap();
    let mx = |f: fn(&Comp) -> usize| pt.iter().filter(|p| p.0.kb == 0).map(|p| f(&p.0)).max().unwrap_or(1);
    let er = eq_pre(&pr, one, mx(|c| c.r));
    let ev = Arc::new(er.iter().map(ex).collect());
    let rw: Vec<_> = pt
        .par_iter()
        .map(|c| {
            c.0.rowsat(
                &pr,
                &er,
                &ev,
                cl.iter().flat_map(|x| &x.g).filter(|g| Arc::ptr_eq(&g.0, &c.0)).count() > 2
                    || cl.iter().any(|x| x.grp.is_some()),
            )
        })
        .collect();
    let eb = eq_pre(&pr[8..], one, 64);
    let e0: Vec<F> = {
        let w = F8::pack(&ew);
        eb.iter()
            .flat_map(|b| {
                let b = F8::all(b);
                w.iter().flat_map(move |x| x.mul(b).un())
            })
            .collect()
    };
    let u: Vec<Vec<F8>> = (0..3 * KINDS.len())
        .into_par_iter()
        .map(|s| {
            let mut c = [F::ZERO; 3];
            c[s % 3] = one;
            if s < 3 { left0(s, &e0) } else { KINDS[s / 3].1(c, &eb, &ew) }
                .chunks(256)
                .flat_map(|x| F8::pack(&x[..208]))
                .collect()
        })
        .collect();
    let mut jb: Vec<(usize, usize, &[F])> = cl
        .iter()
        .enumerate()
        .flat_map(|(i, c)| c.g.iter().filter(|g| c.grp.is_none() || !g.0.flat()).map(move |g| (at(&g.0), i, &g.3[..])))
        .collect();
    jb.sort_by_key(|x| x.0);
    let jb: Vec<_> = jb.chunk_by(|a, b| a.0 == b.0).flat_map(|c| c.chunks(8)).collect();
    let mut sg: Vec<Vec<Sv>> = cl.iter().map(|_| vec![]).collect();
    for (j, o) in jb.iter().zip(
        jb.par_iter().map(|j| pt[j[0].0].0.left(&j.iter().map(|x| x.2).collect::<Vec<_>>(), &rw[j[0].0])).collect::<Vec<_>>(),
    ) {
        for (j, mut o) in j.iter().zip(o) {
            let f = |s: &Sv| s.el.len() == 1 && s.seg.is_empty();
            match sg[j.1].iter_mut().find(|s| f(s) && f(&o)) {
                Some(s) => {
                    if s.r < o.r {
                        std::mem::swap(s, &mut o);
                    }
                    for (a, b) in s.n.iter_mut().zip(&o.n) {
                        *a += *b;
                    }
                }
                None => sg[j.1].push(o),
            }
        }
    }
    let mut gs: Vec<usize> = (0..cl.len()).filter(|i| cl[*i].grp.is_some()).collect();
    let ad = |i: &usize| std::sync::Arc::as_ptr(&cl[*i].grp.as_ref().unwrap().0) as usize;
    gs.sort_by_key(ad);
    let gs: Vec<_> = gs.chunk_by(|a, b| ad(a) == ad(b)).collect();
    for (j, o) in gs.iter().zip(
        gs.par_iter()
            .map(|j| {
                let (a, mut n, mut t) = (&cl[j[0]].grp.as_ref().unwrap().0, vec![], vec![]);
                for (i, g) in cl[j[0]].g.iter().enumerate() {
                    let c = &g.0;
                    if c.flat() {
                        c.pats8(&a[0][NS * i..], &a[1], &mut t);
                        c.left8(&t, &rw[at(c)].0, &mut n);
                    }
                }
                unl(&n, 8)
            })
            .collect::<Vec<_>>(),
    ) {
        for i in *j {
            let n = o[cl[*i].grp.as_ref().unwrap().1].clone();
            sg[*i].push(Sv { el: vec![one], r: n.len(), n, ..Default::default() });
        }
    }
    let sv: Vec<(Vec<F>, Vec<Sv>)> = cl
        .par_iter()
        .zip(sg)
        .map(|(c, mut s)| {
            if !c.b.is_empty() {
                let mut w = vec![W8::zero(); 64];
                let ej = F8::pack(&c.ej[..208]);
                for b in &c.b {
                    for k in 0..3 {
                        let a = F8::all(&b.1[k]);
                        let e: Vec<F8> = ej.iter().map(|x| x.mul(a)).collect();
                        for (w, u) in w.iter_mut().zip(u[3 * b.0 + k].chunks_exact(26)) {
                            let mut t = *w;
                            for i in 0..26 {
                                t.fma(u[i], e[i]);
                            }
                            *w = t;
                        }
                    }
                }
                s.push(Sv { el: vec![one], n: w.iter().map(|w| w.sum()).collect(), r: 64, ..Default::default() });
            }
            (eq_table(&c.blk[c.blk.len().min(8)..], one), s)
        })
        .collect();
    ps = cl
        .par_iter()
        .zip(&ps)
        .zip(&sv)
        .map(|((c, p), s)| {
            let a = if c.raw.is_empty() {
                eq_pre(&c.blk[..c.blk.len().min(8)], p.0[0], 256 >> (8 - c.blk.len().min(8)))
            } else {
                sc(&c.raw, p.0[0])
            };
            let mut o = vec![F::ZERO; 256];
            for v in &s.1 {
                v.lo(&s.0, &mut o);
            }
            o.truncate(a.len());
            (a, o)
        })
        .collect();
    let mut br = run(&mut ps, nb.min(8));
    if nb > 8 {
        let e = eq_table(&br, one);
        ps = ps
            .par_iter()
            .zip(&sv)
            .map(|(p, s)| {
                if s.0.len() == 1 {
                    return p.clone();
                }
                let mut o = vec![F::ZERO; s.0.len()];
                for v in &s.1 {
                    v.hi(&e, &mut o);
                }
                (sc(&s.0, p.0[0]), o)
            })
            .collect();
        br.extend(run(&mut ps, nb - 8));
    }
    let ebr = eq_pre(&br, one, mx(|c| c.nl));
    let pm: Vec<Vec<F>> = (0..pt.len() + 1)
        .into_par_iter()
        .map(|i| {
            if i == 0 {
                let e = eq_pre(&br, one, 64);
                u.iter()
                    .flat_map(|u| {
                        let mut w = [W8::zero(); 32];
                        for (u, e) in u.chunks(26).zip(&e) {
                            for (w, u) in w.iter_mut().zip(u) {
                                w.fma(*u, F8::all(e));
                            }
                        }
                        w.into_iter().flat_map(|w| w.red().un())
                    })
                    .collect()
            } else {
                pt[i - 1].0.words(&rw[i - 1], &br, &ebr)
            }
        })
        .collect();
    let p8: Vec<Vec<F8>> = pm.iter().map(|p| F8::pack(p)).collect();
    ps = cl
        .par_iter()
        .zip(&ps)
        .map(|(c, p)| {
            let mut w = [W8::zero(); 32];
            let mut f = |m: &[F8], e: &[F], lo: usize| {
                for (m, e) in m.chunks(32).zip(e) {
                    if !e.is_zero()
                        && unsafe {
                            m[lo..].iter().any(|x| {
                                _mm512_test_epi64_mask(x.0[0], x.0[0])
                                    | _mm512_test_epi64_mask(x.0[1], x.0[1])
                                    | _mm512_test_epi64_mask(x.0[2], x.0[2])
                                    != 0
                            })
                        }
                    {
                        let e = F8::all(e);
                        for j in lo..32 {
                            w[j].fma(m[j], e);
                        }
                    }
                }
            };
            for b in &c.b {
                f(&p8[0][96 * b.0..], &b.1, 0);
            }
            for g in &c.g {
                f(&p8[1 + at(&g.0)], &g.1, J_IO / 8);
            }
            (sc(&c.ej, p.0[0]), w.iter().flat_map(|w| w.red().un()).collect())
        })
        .collect();
    let wr = run(&mut ps, 8);
    let ew = F8::pack(&eq_table(&wr, one));
    let (mut v, mut m) = (vec![F::ZERO; NS << ib], vec![F::ZERO; NS << ib]);
    for (c, p) in cl.iter().zip(&ps) {
        for (a, e) in v[c.sel.0..].iter_mut().zip(&c.sel.1) {
            *a += *e * p.0[0];
        }
    }
    for (i, p) in p8.iter().enumerate() {
        for (s, p) in p.chunks(32).enumerate() {
            let x = dot8(p, &ew);
            for j in if i == 0 { &[0][..] } else { &pt[i - 1].1 } {
                m[NS * j + s] += x;
            }
        }
    }
    ps = vec![(v, m)];
    run(&mut ps, 5 + ib);
    ps[0].1[0]
}
/// the first 8 elements of v, zero padded
#[inline(always)]
pub fn ld8(v: &[F]) -> F8 {
    unsafe {
        let (p, m) = (v.as_ptr() as *const i64, (1u32 << 3 * v.len().min(8)) - 1);
        let [a, b, c] = [0, 8, 16].map(|i| _mm512_maskz_loadu_epi64((m >> i) as u8, p.wrapping_add(i)));
        F8([0, 1, 2].map(|l| {
            let ix = _mm512_add_epi64(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 18, 21), _mm512_set1_epi64(l));
            _mm512_mask_permutexvar_epi64(_mm512_permutex2var_epi64(a, ix, b), if l == 0 { 0xc0 } else { 0xe0 }, ix, c)
        }))
    }
}
fn vdot(a: &[F], b: &[F8]) -> F {
    let mut w = W8::zero();
    for (x, y) in a.chunks(8).zip(b) {
        w.fma(ld8(x), *y);
    }
    w.sum()
}
