//! The challenge field F = GF(2^192): eight elements at a time, polynomials in the basis chi_p, and Lagrange weights.
use crate::small::*;
pub use prover::field::{eq_table, omega, F};
use prover::pcs::omega_fast;
use std::arch::x86_64::*;

/// Eight elements of F, by 64-bit limbs. A vector over F is a list of such blocks.
pub type V3 = [V; 3];
pub const Z3: V3 = [Z; 3];
/// An unreduced sum of products.
pub type Acc = [V3; 2];
pub const A0: Acc = [Z3; 2];

#[inline(always)]
unsafe fn clm<const I: i32>(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128(a, b, I)
}
#[inline(always)]
pub unsafe fn add(a: &V3, b: &V3) -> V3 {
    [x2(a[0], b[0]), x2(a[1], b[1]), x2(a[2], b[2])]
}
#[inline(always)]
unsafe fn half<const I: i32>(s: &mut V3, a: &V3, b: &V3) {
    let (p0, p1, p2) = (clm::<I>(a[0], b[0]), clm::<I>(a[1], b[1]), clm::<I>(a[2], b[2]));
    let q = |i: usize, j: usize| clm::<I>(x2(a[i], a[j]), x2(b[i], b[j]));
    let u = x2(p0, q(1, 2));
    *s = [x3(s[0], u, x2(p1, p2)), x3(s[1], u, q(0, 1)), x3(s[2], q(0, 2), x2(p0, p1))];
}
#[inline(always)]
pub unsafe fn mac(s: &mut Acc, a: &V3, b: &V3) {
    half::<0>(&mut s[0], a, b);
    half::<0x11>(&mut s[1], a, b);
}
/// s += a k, for k in the subfield GF(2^64)
#[inline(always)]
pub unsafe fn mack(s: &mut Acc, a: &V3, k: V) {
    for i in 0..3 {
        s[0][i] = x2(s[0][i], clm::<0>(a[i], k));
        s[1][i] = x2(s[1][i], clm::<0x11>(a[i], k));
    }
}
#[inline(always)]
unsafe fn red1(e: V, o: V) -> V {
    let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o));
    let h = x3(hi, _mm512_srli_epi64(hi, 61), _mm512_srli_epi64(hi, 60));
    x3(x2(lo, h), _mm512_add_epi64(h, h), x2(_mm512_slli_epi64(h, 3), _mm512_slli_epi64(h, 4)))
}
#[inline(always)]
pub unsafe fn red(s: &Acc) -> V3 {
    [red1(s[0][0], s[1][0]), red1(s[0][1], s[1][1]), red1(s[0][2], s[1][2])]
}
#[inline(always)]
pub unsafe fn mul(a: &V3, b: &V3) -> V3 {
    let mut s = A0;
    mac(&mut s, a, b);
    red(&s)
}
#[inline(always)]
pub unsafe fn splat(a: &F) -> V3 {
    a.0.map(|x| _mm512_set1_epi64(x as i64))
}
/// a + r (a + b)
#[inline(always)]
pub unsafe fn fold(a: &V3, b: &V3, r: &V3) -> V3 {
    add(a, &mul(r, &add(a, b)))
}
#[inline(always)]
pub fn unpack(a: &V3) -> [F; 8] {
    let w: &[[u64; 8]; 3] = unsafe { std::mem::transmute(a) };
    std::array::from_fn(|i| F([w[0][i], w[1][i], w[2][i]]))
}
#[inline(always)]
pub fn pack(a: &[F]) -> V3 {
    let w: [[u64; 8]; 3] = std::array::from_fn(|k| std::array::from_fn(|i| a.get(i).map_or(0, |x| x.0[k])));
    unsafe { std::mem::transmute(w) }
}
pub fn total(s: &Acc) -> F {
    unpack(&unsafe { red(s) }).iter().fold(F::ZERO, |a, b| a + *b)
}
pub fn blocks(a: &[F]) -> Vec<V3> {
    a.chunks(8).map(pack).collect()
}
pub fn elements(a: &[V3]) -> Vec<F> {
    a.iter().flat_map(unpack).collect()
}
pub fn dot(a: &[V3], b: &[V3]) -> F {
    let mut s = A0;
    for (x, y) in a.iter().zip(b) {
        unsafe { mac(&mut s, x, y) }
    }
    total(&s)
}
/// a += c b
pub fn axpy(a: &mut [V3], c: F, b: &[V3]) {
    unsafe {
        let c = splat(&c);
        for (x, y) in a.iter_mut().zip(b) {
            *x = add(x, &mul(&c, y));
        }
    }
}
pub fn bytes<T>(a: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u8, std::mem::size_of_val(a)) }
}
pub fn bytes_mut<T>(a: &mut [T]) -> &mut [u8] {
    unsafe { std::slice::from_raw_parts_mut(a.as_mut_ptr() as *mut u8, std::mem::size_of_val(a)) }
}
pub fn read_f(b: &[u8]) -> F {
    F(std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())))
}
pub fn read_fs(b: &[u8]) -> Vec<F> {
    b.chunks(24).map(read_f).collect()
}

/// The even and the odd entries of 16 elements.
#[inline(always)]
unsafe fn deal2(a: &V3, b: &V3) -> (V3, V3) {
    let e = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
    let o = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
    (
        std::array::from_fn(|k| _mm512_permutex2var_epi64(a[k], e, b[k])),
        std::array::from_fn(|k| _mm512_permutex2var_epi64(a[k], o, b[k])),
    )
}
/// The coefficients (p0, p2) of a plain round on the lowest variable. f may be shorter than w.
pub fn plain_round(f: &[V3], w: &[V3]) -> [F; 2] {
    let (mut s0, mut s2) = (A0, A0);
    for (f, w) in f.chunks(2).zip(w.chunks(2)) {
        unsafe {
            let (a, b) = deal2(&f[0], f.get(1).unwrap_or(&Z3));
            let (c, d) = deal2(&w[0], w.get(1).unwrap_or(&Z3));
            mac(&mut s0, &a, &c);
            mac(&mut s2, &add(&a, &b), &add(&c, &d));
        }
    }
    [total(&s0), total(&s2)]
}
/// Folds the lowest variable at r.
pub fn fold_low(f: &mut Vec<V3>, r: F) {
    let n = f.len().div_ceil(2);
    unsafe {
        let r = splat(&r);
        for i in 0..n {
            let (a, b) = deal2(&f[2 * i], f.get(2 * i + 1).unwrap_or(&Z3));
            f[i] = fold(&a, &b, &r);
        }
    }
    f.truncate(n);
}

/// s_i(y) for i < n
pub fn s_all(y: F, n: usize) -> Vec<F> {
    let mut s = vec![y];
    for i in 1..n {
        let t = s[i - 1];
        s.push(t.sq() + t);
    }
    s
}
/// c chi_p(y) for p < 2^n
pub fn ten(y: F, n: usize, c: F) -> Vec<F> {
    let mut t = vec![c];
    for s in s_all(y, n) {
        for i in 0..t.len() {
            let e = t[i] * s;
            t.push(e);
        }
    }
    t
}
/// a[p] += c chi_p(y), for a of length 2^n with n >= 7
pub fn add_ten(a: &mut [V3], y: F, n: usize, c: F) {
    let h = n / 2;
    let lo = blocks(&ten(y, h, c));
    let s = s_all(y, n);
    let mut hi = vec![F::ONE];
    for s in &s[h..] {
        for i in 0..hi.len() {
            let e = hi[i] * *s;
            hi.push(e);
        }
    }
    for (a, e) in a.chunks_mut(lo.len()).zip(hi) {
        axpy(a, e, &lo);
    }
}
/// The multilinear extension of p -> chi_p(y) at rho, from s = s_all(y)
pub fn ten_at(s: &[F], rho: &[F]) -> F {
    rho.iter().zip(s).fold(F::ONE, |t, (r, s)| t * (F::ONE + *r + *r * *s))
}
pub fn eval(c: &[F], y: F) -> F {
    let n = c.len().next_power_of_two().trailing_zeros() as usize;
    c.iter().zip(ten(y, n, F::ONE)).fold(F::ZERO, |s, (a, b)| s + *a * b)
}
/// Coefficients to values on the a.len() points from x0, and back.
pub fn fft_f(a: &mut [F], x0: usize) {
    let n = a.len();
    if n == 1 {
        return;
    }
    let (h, t) = (n / 2, omega_fast((2 * x0 / n) as u64));
    let (l, r) = a.split_at_mut(h);
    for (u, v) in l.iter_mut().zip(r.iter_mut()) {
        *u += v.mulk(t);
        *v += *u;
    }
    fft_f(l, x0);
    fft_f(r, x0 + h);
}
pub fn ifft_f(a: &mut [F], x0: usize) {
    let n = a.len();
    if n == 1 {
        return;
    }
    let (h, t) = (n / 2, omega_fast((2 * x0 / n) as u64));
    let (l, r) = a.split_at_mut(h);
    ifft_f(l, x0);
    ifft_f(r, x0 + h);
    for (u, v) in l.iter_mut().zip(r.iter_mut()) {
        *v += *u;
        *u += v.mulk(t);
    }
}
/// The FFT on rows of w vectors each, in place or from src, for the points of [x0, x0 + 2^lg) below lim.
pub unsafe fn fft_rows(dst: *mut V, src: *const V, w: usize, lg: usize, x0: usize, lim: usize) {
    let h = w << (lg - 1);
    let t = _mm512_set1_epi64(omega_fast((x0 >> (lg - 1)) as u64) as i64);
    for i in 0..h {
        let v = *src.add(h + i);
        let u = x2(*src.add(i), red1(clm::<0>(v, t), clm::<0x11>(v, t)));
        *dst.add(i) = u;
        *dst.add(h + i) = x2(u, v);
    }
    if lg > 1 {
        fft_rows(dst, dst, w, lg - 1, x0, lim);
        let x1 = x0 + (1 << (lg - 1));
        if x1 < lim {
            fft_rows(dst.add(h), dst.add(h), w, lg - 1, x1, lim);
        }
    }
}
pub fn invert_all(a: &[F]) -> Vec<F> {
    let mut p = vec![F::ONE];
    for x in a {
        let e = *p.last().unwrap() * *x;
        p.push(e);
    }
    let mut i = p[a.len()].inv();
    let mut o = vec![F::ZERO; a.len()];
    for j in (0..a.len()).rev() {
        o[j] = i * p[j];
        i = i * a[j];
    }
    o
}
/// Whether r has degree 12 over K.
pub fn full_degree(r: F) -> bool {
    r.frob(96) != r && r.frob(64) != r
}
/// lambda_pi(r) for the m lanes and the 192 masks; r is not one of the points.
pub fn plane_weights(m: usize, r: F) -> Vec<F> {
    let lg = m.trailing_zeros() as usize;
    let z = s_all(r, lg + 1)[lg];
    let mut w: Vec<F> =
        invert_all(&(0..m).map(|l| r + F::k(omega(l as u64))).collect::<Vec<_>>()).iter().map(|x| *x * z).collect();
    for c in &ten(r, 4, z)[..12] {
        w.extend(tables().beta.map(|b| c.mulk(b)));
    }
    w
}
/// lambda'_d(r) for the m + 32 points from omega_m
pub fn helper_weights(m: usize, r: F) -> Vec<F> {
    let lg = m.trailing_zeros() as usize;
    let s = s_all(r, lg + 1);
    let c = omega((2 * m >> 5) as u64);
    let z = (s[lg] + F::ONE) * (s[5] + F::k(c));
    let den: Vec<F> = (m..2 * m + 32)
        .map(|x| (r + F::k(omega(x as u64))).mulk(if x < 2 * m { omega((x >> 5) as u64) ^ c } else { omega(3) }))
        .collect();
    invert_all(&den).iter().map(|x| *x * z).collect()
}
/// The coefficients of W = sum of val[pi] lambda_pi, for values in F on the m + 192 planes, padded to n.
pub fn plane_poly(val: &[F], n: usize) -> Vec<F> {
    let m = val.len() - 192;
    let mut c = val[..m].to_vec();
    ifft_f(&mut c, 0);
    c.extend(val[m..].chunks(16).map(|v| v.iter().zip(tables().beta).fold(F::ZERO, |s, (a, b)| s + a.mulk(b))));
    c.resize(n, F::ZERO);
    c
}
