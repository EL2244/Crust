//! The ring of ML-DSA and the routines of FIPS 204 that the signers share. Not constant-time.
use crate::keccak::*;
use std::array::from_fn;
pub const Q: i32 = 8380417;
pub const G2: i32 = (Q - 1) / 32;
pub type Poly = [i32; 256];
pub const ZP: Poly = [0; 256];
const QINV: i32 = 58728449;
const fn pw(mut b: i64, mut e: u32) -> i64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q as i64;
        }
        b = b * b % Q as i64;
        e >>= 1;
    }
    r
}
pub fn inv(a: i32) -> i32 {
    pw(md(a) as i64, Q as u32 - 2) as i32
}
const R: i64 = (1i64 << 32) % Q as i64;
/// Powers of 1753 in bit-reversed order, times 2^32.
const ZETA: Poly = {
    let mut z = [0; 256];
    let mut i = 0;
    while i < 256 {
        z[i] = (pw(1753, (i as u8).reverse_bits() as u32) * R % Q as i64) as i32;
        i += 1;
    }
    z
};
/// a 2^-32 modulo q, in (-q, q), for |a| < 2^31 q.
#[inline(always)]
fn mont(a: i64) -> i32 {
    let t = (a as i32).wrapping_mul(QINV);
    ((a - t as i64 * Q as i64) >> 32) as i32
}
#[inline(always)]
fn fm(a: i32, b: i32) -> i32 {
    mont(a as i64 * b as i64)
}
/// A representative in (-q, q), for any i32 below 2^31 - 2^22.
#[inline(always)]
fn red(a: i32) -> i32 {
    a - ((a + (1 << 22)) >> 23) * Q
}
/// The representative in [0, q).
#[inline(always)]
pub fn md(a: i32) -> i32 {
    let a = red(a);
    a + (a >> 31 & Q)
}
/// The centered representative.
#[inline(always)]
pub fn cen(a: i32) -> i32 {
    let a = md(a);
    a - ((Q / 2 - a) >> 31 & Q)
}

#[inline(always)]
fn layer<const N: usize, const INV: bool>(w: &mut Poly) {
    for (b, c) in w.chunks_exact_mut(2 * N).enumerate() {
        let (x, y) = c.split_at_mut(N);
        if INV {
            let z = ZETA[256 / N - 1 - b];
            for j in 0..N {
                let (t, u) = (x[j], y[j]);
                x[j] = t + u;
                y[j] = fm(u - t, z);
            }
        } else {
            let z = ZETA[128 / N + b];
            for j in 0..N {
                let t = fm(y[j], z);
                y[j] = x[j] - t;
                x[j] += t;
            }
        }
    }
}
/// The short layers run on the transposed 16 by 16 array, so that every butterfly spans 16 lanes.
const ZT: [[[i32; 16]; 8]; 4] = {
    let mut z = [[[0; 16]; 8]; 4];
    let mut l = 0;
    while l < 4 {
        let mut g = 0;
        while g < (1 << l) {
            let mut r = 0;
            while r < 16 {
                z[l][g][r] = ZETA[(16 << l) + (r << l) + g];
                r += 1;
            }
            g += 1;
        }
        l += 1;
    }
    z
};
#[inline(always)]
fn tr(w: &Poly) -> Poly {
    from_fn(|i| w[i % 16 * 16 + i / 16])
}
#[inline(always)]
fn short<const L: usize, const INV: bool>(w: &mut Poly) {
    let n = 8 >> L;
    for g in 0..1 << L {
        for j in 0..n {
            let (p, q) = w.split_at_mut(16 * (2 * n * g + j + n));
            let (x, y) = (&mut p[16 * (2 * n * g + j)..][..16], &mut q[..16]);
            if INV {
                let z = &ZT[L][(1 << L) - 1 - g];
                for r in 0..16 {
                    let (t, u) = (x[r], y[r]);
                    x[r] = t + u;
                    y[r] = fm(u - t, z[15 - r]);
                }
            } else {
                let z = &ZT[L][g];
                for r in 0..16 {
                    let t = fm(y[r], z[r]);
                    y[r] = x[r] - t;
                    x[r] += t;
                }
            }
        }
    }
}
/// The transform of FIPS 204, for inputs below q in size; outputs in [0, q).
pub fn ntt(x: &Poly) -> Poly {
    let mut w = *x;
    layer::<128, false>(&mut w);
    layer::<64, false>(&mut w);
    layer::<32, false>(&mut w);
    layer::<16, false>(&mut w);
    let mut w = tr(&w);
    short::<0, false>(&mut w);
    short::<1, false>(&mut w);
    short::<2, false>(&mut w);
    short::<3, false>(&mut w);
    tr(&w).map(md)
}
/// The inverse transform times 2^32, centered, for inputs below q in size.
fn intt_r(x: &Poly) -> Poly {
    let mut w = tr(x);
    short::<3, true>(&mut w);
    short::<2, true>(&mut w);
    short::<1, true>(&mut w);
    short::<0, true>(&mut w);
    let mut w = tr(&w).map(red);
    layer::<16, true>(&mut w);
    layer::<32, true>(&mut w);
    layer::<64, true>(&mut w);
    layer::<128, true>(&mut w);
    const F: i32 = (pw(256, Q as u32 - 2) * R % Q as i64 * R % Q as i64) as i32;
    w.map(|v| cen(fm(v, F)))
}
/// The inverse transform, centered.
pub fn intt(x: &Poly) -> Poly {
    intt_r(&x.map(|v| fm(v, 1)))
}
pub fn nttv<const N: usize>(x: &[Poly; N]) -> [Poly; N] {
    from_fn(|i| ntt(&x[i]))
}
/// The sum of at most 16 products of transforms, as centered coefficients.
pub fn dot(a: &[Poly], x: &[Poly]) -> Poly {
    let mut s = [0i64; 256];
    for (p, q) in a.iter().zip(x) {
        for i in 0..256 {
            s[i] += p[i] as i64 * q[i] as i64
        }
    }
    intt_r(&s.map(mont))
}
pub fn mul(c: &Poly, x: &Poly) -> Poly {
    intt_r(&from_fn(|i| fm(c[i], x[i])))
}
/// Matrix times vector and scalar times vector: transforms in, centered coefficients out.
pub fn mv<const K: usize, const L: usize>(a: &[[Poly; L]; K], x: &[Poly; L]) -> [Poly; K] {
    from_fn(|k| dot(&a[k], x))
}
pub fn sc<const N: usize>(c: &Poly, x: &[Poly; N]) -> [Poly; N] {
    from_fn(|i| mul(c, &x[i]))
}
pub fn map<const N: usize>(x: &[Poly; N], f: impl Fn(i32) -> i32) -> [Poly; N] {
    from_fn(|k| x[k].map(&f))
}
pub fn zip<const N: usize>(x: &[Poly; N], y: &[Poly; N], f: impl Fn(i32, i32) -> i32) -> [Poly; N] {
    from_fn(|k| from_fn(|i| f(x[k][i], y[k][i])))
}
pub fn within(x: &[Poly], lo: i32, hi: i32) -> bool {
    x.iter().all(|p| p.iter().fold(true, |s, &v| s & (v >= lo) & (v <= hi)))
}
pub fn inf(x: &[Poly]) -> i32 {
    x.iter().flatten().map(|v| v.abs()).max().unwrap()
}
/// Power2Round at d = 13.
#[inline(always)]
pub fn p2r(x: i32) -> (i32, i32) {
    let x = md(x);
    let t = (x + 4095) >> 13;
    (t, x - (t << 13))
}
/// Decompose at gamma2 = (q - 1) / 32: (Hi, Lo). As in note 000003, Hi is the floor of (x + gamma2 - 1) / (2 gamma2),
/// with 16 mapped to 0, and the product with ceil(2^48 / (2 gamma2)) gives that quotient exactly below 2^24.
#[inline(always)]
pub fn dec(x: i32) -> (i32, i32) {
    const INVERSE: u64 = (1 << 48) / (2 * G2 as u64) + 1;
    let x = md(x);
    let h = (((x + G2 - 1) as u32 as u64 * INVERSE) >> 48) as i32;
    (h & 15, x - h * 2 * G2 - (h >> 4))
}
#[inline(always)]
pub fn use_hint(h: i32, x: i32) -> i32 {
    let (a, b) = dec(x);
    (a + h * if b > 0 { 1 } else { -1 }) & 15
}

pub fn pack(x: &[Poly], n: u32, f: impl Fn(i32) -> i32) -> Vec<u8> {
    let (mut o, mut a, mut k) = (Vec::with_capacity(x.len() * 32 * n as usize), 0u64, 0);
    for &v in x.iter().flatten() {
        a |= (f(v) as u64) << k;
        k += n;
        if k >= 32 {
            o.extend((a as u32).to_le_bytes());
            a >>= 32;
            k -= 32;
        }
    }
    o
}
/// Number i of n bits (n at most 25).
#[inline(always)]
pub fn bits(b: &[u8], n: usize, i: usize) -> i32 {
    let p = n * i / 8;
    let w = if p + 4 <= b.len() { u32::from_le_bytes(b[p..p + 4].try_into().unwrap()) } else { b[p..].iter().rev().fold(0, |s, &v| s << 8 | v as u32) };
    (w >> (n * i % 8) & ((1 << n) - 1)) as i32
}
pub fn unpack<const N: usize>(b: &[u8], n: usize, f: impl Fn(i32) -> i32) -> [Poly; N] {
    assert!(b.len() == 32 * n * N);
    from_fn(|k| from_fn(|i| f(bits(b, n, 256 * k + i))))
}
/// Bit k of byte 256 p + i is bit p of coefficient i of polynomial k.
pub fn planes(x: &[Poly], n: usize) -> Vec<u8> {
    let mut o = vec![0u8; 256 * n];
    for (p, c) in o.chunks_exact_mut(256).enumerate() {
        for (k, v) in x.iter().enumerate() {
            for i in 0..256 {
                c[i] |= ((v[i] >> p & 1) << k) as u8
            }
        }
    }
    o
}
pub fn unplanes<const N: usize>(b: &[u8]) -> [Poly; N] {
    from_fn(|k| {
        let mut v = ZP;
        for (p, c) in b.chunks_exact(256).enumerate() {
            for i in 0..256 {
                v[i] |= (c[i] as i32 >> k & 1) << p
            }
        }
        v
    })
}
/// ExpandA, in the transform domain.
pub fn expand_a<const K: usize, const L: usize>(rho: &[u8]) -> Box<[[Poly; L]; K]> {
    Box::new(from_fn(|i| {
        from_fn(|j| {
            let mut x = shake128(&[rho, &[j as u8, i as u8]]);
            from_fn(|_| loop {
                let v = bits(&x.take::<3>(), 23, 0);
                if v < Q {
                    break v;
                }
            })
        })
    }))
}
/// Polynomial j of ExpandS at eta = 2. It always reads two blocks.
pub fn expand_s(seed: &[u8], j: usize) -> Poly {
    let mut x = shake256(&[seed, &(j as u16).to_le_bytes()]);
    let b = x.take::<272>();
    let mut it = b.into_iter().chain(std::iter::repeat_with(|| x.byte())).flat_map(|b| [b as i32 & 15, b as i32 >> 4]).filter(|&b| b < 15);
    from_fn(|_| 2 - it.next().unwrap() % 5)
}
/// SampleInBall with 60 nonzero coefficients; None if it does not end within one block.
pub fn ball(ct: &[u8]) -> Option<Poly> {
    let b = shake256(&[ct]).take::<136>();
    let (mut c, mut it) = (ZP, b[8..].iter());
    for i in 196..256 {
        let j = *it.find(|&&j| j as usize <= i)? as usize;
        c[i] = c[j];
        c[j] = 1 - 2 * (b[(i - 196) / 8] as i32 >> ((i - 196) % 8) & 1);
    }
    Some(c)
}
