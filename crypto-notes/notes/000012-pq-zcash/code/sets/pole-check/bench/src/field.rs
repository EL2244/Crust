// F_p and F_p[i], p = 2^61-1; tables of inverses
use std::time::Instant;
use std::arch::x86_64::*;
const P: u64 = (1 << 61) - 1;
#[inline(always)]
fn red(x: u64) -> u64 {
    let y = (x & P) + (x >> 61);
    if y >= P { y - P } else { y }
}
#[inline(always)]
fn lazy(x: u64) -> u64 {
    (x & P) + (x >> 61)
}
#[inline(always)]
fn r128(x: u128) -> u64 {
    let lo = (x as u64) & P;
    let mid = ((x >> 61) as u64) & P;
    let hi = (x >> 122) as u64;
    red(lo + mid + hi)
}
#[inline(always)]
fn mul(a: u64, b: u64) -> u64 {
    let x = a as u128 * b as u128;
    red(((x as u64) & P) + ((x >> 61) as u64))
}
fn pw(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, a)
        }
        a = mul(a, a);
        e >>= 1
    }
    r
}
#[derive(Clone, Copy, PartialEq, Debug, Default)]
struct E(u64, u64);
#[inline(always)]
fn eadd(a: E, b: E) -> E {
    E(red(a.0 + b.0), red(a.1 + b.1))
}
#[inline(always)]
fn esub(a: E, b: E) -> E {
    E(red(a.0 + P - b.0), red(a.1 + P - b.1))
}
#[inline(always)]
fn emul(a: E, b: E) -> E {
    E(
        r128(a.0 as u128 * b.0 as u128 + a.1 as u128 * (P - b.1) as u128),
        r128(a.0 as u128 * b.1 as u128 + a.1 as u128 * b.0 as u128),
    )
}
#[inline(always)]
fn esc(a: E, k: u64) -> E {
    E(mul(a.0, k), mul(a.1, k))
}
struct R(u64);
impl R {
    #[inline(always)]
    fn n(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
}
fn huge<T: Copy + Default>(n: usize) -> Vec<T> {
    let mut v: Vec<T> = Vec::with_capacity(n);
    unsafe {
        let a = v.as_ptr() as usize;
        let s = (a + 4095) & !4095;
        let l = n * std::mem::size_of::<T>();
        if l > 1 << 22 {
            libc::madvise(s as *mut _, l - 4096, libc::MADV_HUGEPAGE);
        }
    }
    v.resize(n, T::default());
    v
}
#[inline(always)]
fn pf<T>(p: *const T) {
    unsafe { _mm_prefetch(p as *const i8, _MM_HINT_T0) }
}
fn binv(v: &[u64]) -> Vec<u64> {
    let n = v.len();
    let mut pre = vec![1u64; n + 1];
    for i in 0..n {
        pre[i + 1] = mul(pre[i], v[i])
    }
    let mut acc = pw(pre[n], P - 2);
    let mut o = huge::<u64>(n);
    for i in (0..n).rev() {
        o[i] = mul(acc, pre[i]);
        acc = mul(acc, v[i])
    }
    o
}
// W[x]=1/(r-x), r=a+bi
fn wtab(r: E, h: usize) -> Vec<E> {
    let b2 = mul(r.1, r.1);
    let nm: Vec<u64> = (0..h)
        .map(|x| {
            let a = red(r.0 + P - x as u64);
            red(mul(a, a) + b2)
        })
        .collect();
    let iv = binv(&nm);
    let mut w = huge::<E>(h);
    for x in 0..h {
        let a = red(r.0 + P - x as u64);
        w[x] = E(mul(a, iv[x]), mul(P - r.1, iv[x]))
    }
    w
}
// inv[d+h] = 1/d for d in (-h,h), 0 at d=0
fn itab(h: usize) -> Vec<u64> {
    let v: Vec<u64> = (1..h as u64).collect();
    let iv = binv(&v);
    let mut t = huge::<u64>(2 * h);
    for d in 1..h {
        t[h + d] = iv[d - 1];
        t[h - d] = P - iv[d - 1]
    }
    t
}
