//! Eight exponentiations modulo p at once, for 4p <= 2^(29 L), L a multiple of 3 and L <= 24. Entry [i][l] is limb or column i of lane l.
//! LLVM vectorises the loops over the lanes; the barriers keep wasm code scalar, which is faster there.
//! Values stay below 2p. Branches depend on lengths and the public exponent only.
use crate::fp::{csub, Fp, FpCtx};
use alloc::vec::Vec;
use sylvanite_ct::wasm_barrier64;

const M29: u64 = 0x1fff_ffff;

pub type Limbs<const L: usize> = [[u32; 8]; L];
type Cols<const L: usize> = [[u64; 8]; L];

/// p, -p^-1 mod 2^29 and the element 1, in every lane.
pub struct Lanes<const L: usize> {
    pub p: Limbs<L>,
    pub ninv: [u32; 8],
    pub one: Limbs<L>,
}

#[inline(always)]
fn get32<const L: usize>(a: &Limbs<L>, i: usize, l: usize) -> u32 {
    a[i][l]
}

#[inline(always)]
fn get64<const L: usize>(a: &Cols<L>, i: usize, l: usize) -> u64 {
    a[i][l]
}

#[inline(always)]
fn set32<const L: usize>(a: &mut Limbs<L>, i: usize, l: usize, x: u32) {
    a[i][l] = x;
}

#[inline(always)]
fn set64<const L: usize>(a: &mut Cols<L>, i: usize, l: usize, x: u64) {
    a[i][l] = x;
}

#[inline(always)]
fn low(x: u64) -> u32 {
    (x & M29) as u32
}

/// t + x a.
#[inline(always)]
fn mac(t: u64, x: u32, a: u32) -> u64 {
    t + x as u64 * a as u64
}

/// t + x a + y b + z c.
#[inline(always)]
fn dot3(t: u64, x: u32, y: u32, z: u32, a: u32, b: u32, c: u32) -> u64 {
    mac(mac(mac(t, x, a), y, b), z, c)
}

/// m < 2^29 such that 2^29 divides t + m p0, and the quotient.
#[inline(always)]
fn clear(p0: u32, ninv: u32, t: u64) -> (u32, u64) {
    let m = low(mac(0, low(t), ninv));
    (m, mac(t, m, p0) >> 29)
}

/// Writes to q the three limbs m that clear columns 0 .. 3 of t + x b + m p, x being limbs i .. i + 3 of a,
/// and adds the carry to column 3.
#[inline(always)]
fn head<const L: usize>(c: &Lanes<L>, t: &mut Cols<L>, a: &Limbs<L>, i: usize, b: &Limbs<L>, q: &mut Limbs<3>) {
    let mut l = 0;
    while l < 8 {
        let x = get32(a, i, l);
        let y = get32(a, i + 1, l);
        let z = get32(a, i + 2, l);
        let b0 = get32(b, 0, l);
        let b1 = get32(b, 1, l);
        let b2 = get32(b, 2, l);
        let p0 = get32(&c.p, 0, l);
        let p1 = get32(&c.p, 1, l);
        let p2 = get32(&c.p, 2, l);
        let (m, c0) = clear(p0, c.ninv[l], mac(wasm_barrier64(get64(t, 0, l)), x, b0));
        let (n, c1) = clear(p0, c.ninv[l], dot3(get64(t, 1, l) + c0, x, y, m, b1, b0, p1));
        let s = dot3(get64(t, 2, l) + c1, x, y, z, b2, b1, b0);
        let (o, c2) = clear(p0, c.ninv[l], mac(mac(s, m, p2), n, p1));
        set32(q, 0, l, m);
        set32(q, 1, l, n);
        set32(q, 2, l, o);
        let t3 = get64(t, 3, l) + c2;
        set64(t, 3, l, t3);
        l += 1;
    }
}

/// Columns j .. j + 3 of t + x b + m p, moved down by three places; m is in q.
#[inline(always)]
fn three<const L: usize>(p: &Limbs<L>, t: &mut Cols<L>, a: &Limbs<L>, i: usize, b: &Limbs<L>, q: &Limbs<3>, j: usize) {
    let mut l = 0;
    while l < 8 {
        let x = get32(a, i, l);
        let y = get32(a, i + 1, l);
        let z = get32(a, i + 2, l);
        let m = get32(q, 0, l);
        let n = get32(q, 1, l);
        let o = get32(q, 2, l);
        let b0 = get32(b, j - 2, l);
        let b1 = get32(b, j - 1, l);
        let b2 = get32(b, j, l);
        let b3 = get32(b, j + 1, l);
        let b4 = get32(b, j + 2, l);
        let p0 = get32(p, j - 2, l);
        let p1 = get32(p, j - 1, l);
        let p2 = get32(p, j, l);
        let p3 = get32(p, j + 1, l);
        let p4 = get32(p, j + 2, l);
        let u = dot3(dot3(wasm_barrier64(get64(t, j, l)), x, y, z, b2, b1, b0), m, n, o, p2, p1, p0);
        let v = dot3(dot3(get64(t, j + 1, l), x, y, z, b3, b2, b1), m, n, o, p3, p2, p1);
        let w = dot3(dot3(get64(t, j + 2, l), x, y, z, b4, b3, b2), m, n, o, p4, p3, p2);
        set64(t, j - 3, l, u);
        set64(t, j - 2, l, v);
        set64(t, j - 1, l, w);
        l += 1;
    }
}

/// three, when the limbs of b up to j + 2 are zero.
#[inline(always)]
fn three_p<const L: usize>(p: &Limbs<L>, t: &mut Cols<L>, q: &Limbs<3>, j: usize) {
    let mut l = 0;
    while l < 8 {
        let m = get32(q, 0, l);
        let n = get32(q, 1, l);
        let o = get32(q, 2, l);
        let p0 = get32(p, j - 2, l);
        let p1 = get32(p, j - 1, l);
        let p2 = get32(p, j, l);
        let p3 = get32(p, j + 1, l);
        let p4 = get32(p, j + 2, l);
        let u = dot3(wasm_barrier64(get64(t, j, l)), m, n, o, p2, p1, p0);
        let v = dot3(get64(t, j + 1, l), m, n, o, p3, p2, p1);
        let w = dot3(get64(t, j + 2, l), m, n, o, p4, p3, p2);
        set64(t, j - 3, l, u);
        set64(t, j - 2, l, v);
        set64(t, j - 1, l, w);
        l += 1;
    }
}

/// Columns L .. L + 3 of x b + m p, moved down by three places.
#[inline(always)]
fn tail<const L: usize>(p: &Limbs<L>, t: &mut Cols<L>, a: &Limbs<L>, i: usize, b: &Limbs<L>, q: &Limbs<3>) {
    let mut l = 0;
    while l < 8 {
        let y = get32(a, i + 1, l);
        let z = get32(a, i + 2, l);
        let n = get32(q, 1, l);
        let o = get32(q, 2, l);
        let b0 = get32(b, L - 2, l);
        let b1 = get32(b, L - 1, l);
        let p0 = get32(p, L - 2, l);
        let p1 = get32(p, L - 1, l);
        let u = dot3(wasm_barrier64(mac(0, y, b1)), z, n, o, b0, p1, p0);
        let v = mac(mac(0, z, b1), o, p1);
        set64(t, L - 3, l, u);
        set64(t, L - 2, l, v);
        set64(t, L - 1, l, 0);
        l += 1;
    }
}

/// three_p for j = 3, 6, .. below start; returns the next j.
#[inline(always)]
fn shift_p<const L: usize>(p: &Limbs<L>, t: &mut Cols<L>, q: &Limbs<3>, start: usize) -> usize {
    let mut j = 3;
    while j < start {
        three_p(p, t, q, j);
        j += 3;
    }
    j
}

/// three for j = from, from + 3, .. below L.
#[inline(always)]
fn shift<const L: usize>(p: &Limbs<L>, t: &mut Cols<L>, a: &Limbs<L>, i: usize, b: &Limbs<L>, q: &Limbs<3>, from: usize) {
    let mut j = from;
    while j < L {
        three(p, t, a, i, b, q, j);
        j += 3;
    }
}

/// t <- (t + x b + m p) / 2^87. The limbs of b below start, a multiple of 3, are zero.
#[inline(always)]
fn step<const L: usize>(c: &Lanes<L>, t: &mut Cols<L>, a: &Limbs<L>, i: usize, b: &Limbs<L>, start: usize) {
    let mut q = [[0u32; 8]; 3];
    head(c, t, a, i, b, &mut q);
    let j = shift_p(&c.p, t, &q, start);
    shift(&c.p, t, a, i, b, &q, j);
    tail(&c.p, t, a, i, b, &q);
}

/// The low limb of t + c; the rest replaces c.
#[inline(always)]
fn carry_row(t: &[u64; 8], c: &mut [u64; 8]) -> [u32; 8] {
    let mut r = [0u32; 8];
    let mut l = 0;
    while l < 8 {
        let s = t[l] + c[l];
        r[l] = low(s);
        c[l] = s >> 29;
        l += 1;
    }
    r
}

/// Limbs of the values of the columns, which are below 2^(29 L).
#[inline(always)]
fn carry<const L: usize>(t: &Cols<L>) -> Limbs<L> {
    let mut r = [[0u32; 8]; L];
    let mut c = [0u64; 8];
    let mut i = 0;
    while i < L {
        r[i] = carry_row(&t[i], &mut c);
        i += 1;
    }
    r
}

/// a * b / 2^(29 L) mod p, below 2p.
fn mul<const L: usize>(c: &Lanes<L>, a: &Limbs<L>, b: &Limbs<L>) -> Limbs<L> {
    sylvanite_ct::avx2! { _ =>
        let mut t = [[0u64; 8]; L];
        let mut i = 0;
        while i < L {
            step(c, &mut t, a, i, b, 0);
            i += 3;
        }
        carry(&t)
    }
}

#[inline(always)]
fn twice_row(a: &[u32; 8]) -> [u32; 8] {
    let mut r = [0u32; 8];
    let mut l = 0;
    while l < 8 {
        r[l] = 2 * a[l];
        l += 1;
    }
    r
}

/// Every limb doubled.
#[inline(always)]
fn twice<const L: usize>(a: &Limbs<L>) -> Limbs<L> {
    let mut r = [[0u32; 8]; L];
    let mut i = 0;
    while i < L {
        r[i] = twice_row(&a[i]);
        i += 1;
    }
    r
}

/// a * a / 2^(29 L) mod p, below 2p. Three limbs at a time are multiplied by themselves and by twice the higher limbs.
fn sqr<const L: usize>(c: &Lanes<L>, a: &Limbs<L>) -> Limbs<L> {
    sylvanite_ct::avx2! { _ =>
        let mut t = [[0u64; 8]; L];
        let mut b = twice(a);
        let mut i = 0;
        while i < L {
            b[i] = a[i];
            b[i + 1] = a[i + 1];
            b[i + 2] = a[i + 2];
            step(c, &mut t, a, i, &b, i);
            b[i] = [0u32; 8];
            b[i + 1] = [0u32; 8];
            b[i + 2] = [0u32; 8];
            i += 3;
        }
        carry(&t)
    }
}

fn lane<const L: usize>(a: &Limbs<L>, l: usize) -> [u32; L] {
    let mut r = [0u32; L];
    let mut i = 0;
    while i < L {
        r[i] = get32(a, i, l);
        i += 1;
    }
    r
}

fn set_lane<const L: usize>(a: &mut Limbs<L>, l: usize, v: &[u32; L]) {
    let mut i = 0;
    while i < L {
        set32(a, i, l, v[i]);
        i += 1;
    }
}

/// v in every lane.
fn splat<const L: usize>(v: &[u32; L]) -> Limbs<L> {
    let mut r = [[0u32; 8]; L];
    let mut i = 0;
    while i < L {
        r[i] = [v[i]; 8];
        i += 1;
    }
    r
}

/// x[o .. o + n] in the first n lanes and 1 in the others.
fn load<const L: usize>(c: &Lanes<L>, x: &[Fp<L>], o: usize, n: usize) -> Limbs<L> {
    let mut r = c.one;
    let mut l = 0;
    while l < n {
        set_lane(&mut r, l, &x[o + l].v);
        l += 1;
    }
    r
}

/// Appends the first n lanes, reduced.
fn store<const L: usize>(p: &[u32; L], a: &Limbs<L>, n: usize, out: &mut Vec<Fp<L>>) {
    let mut l = 0;
    while l < n {
        out.push(Fp { v: csub(p, &lane(a, l)) });
        l += 1;
    }
}

fn table<const L: usize>(c: &Lanes<L>, x: &Limbs<L>) -> [Limbs<L>; 16] {
    let mut t = [c.one; 16];
    let mut i = 1;
    while i < 16 {
        t[i] = mul(c, &t[i - 1], x);
        i += 1;
    }
    t
}

/// r^(2^64) * x^w for t[i] = x^i. fresh says that r = 1; the second result says so of the first.
fn pow_word<const L: usize>(c: &Lanes<L>, t: &[Limbs<L>; 16], r: &Limbs<L>, fresh: bool, w: u64) -> (Limbs<L>, bool) {
    let mut r = *r;
    let mut fresh = fresh;
    let mut s = 64u32;
    while s > 0 {
        s -= 4;
        if !fresh {
            r = sqr(c, &sqr(c, &sqr(c, &sqr(c, &r))));
        }
        let n = ((w >> s) & 15) as usize;
        if n != 0 {
            r = mul(c, &r, &t[n]);
            fresh = false;
        }
    }
    (r, fresh)
}

/// x^e in every lane.
pub fn pow<const L: usize>(c: &Lanes<L>, x: &Limbs<L>, e: &[u64]) -> Limbs<L> {
    let t = table(c, x);
    let mut r = c.one;
    let mut fresh = true;
    let mut i = e.len();
    while i > 0 {
        i -= 1;
        let (a, f) = pow_word(c, &t, &r, fresh, e[i]);
        r = a;
        fresh = f;
    }
    r
}

/// The e-th power of every entry of x, for a public exponent e in little-endian words.
pub fn pow_all<const L: usize>(f: &FpCtx<L>, x: &[Fp<L>], e: &[u64]) -> Vec<Fp<L>> {
    let c = Lanes { p: splat(&f.p), ninv: [f.ninv as u32; 8], one: splat(&f.one.v) };
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        let left = x.len() - i;
        if left >= 6 {
            let n = if left < 8 { left } else { 8 };
            store(&f.p, &pow(&c, &load(&c, x, i, n), e), n, &mut out);
            i += n;
        } else {
            out.push(f.pow_pub(&x[i], e));
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{FP_BYTES, FP_LIMBS};
    use crate::params_prf::{PRF_G, PRF_P};

    #[test]
    fn matches_one_by_one() {
        let c = FpCtx::<FP_LIMBS>::new(&PRF_P, FP_BYTES);
        let mut x: Vec<_> = (0..23u64).map(|i| c.from_wide(&[i.wrapping_mul(0x9e37_79b9_7f4a_7c15); 12])).collect();
        x[1] = c.neg(&c.one);
        x[2].v = c.neg(&Fp { v: core::array::from_fn(|i| (i == 0) as u32) }).v;
        for n in 0..x.len() {
            let r = pow_all(&c, &x[..n], &PRF_G);
            assert!(r.len() == n && (0..n).all(|i| r[i].v == c.pow_pub(&x[i], &PRF_G).v));
        }
    }

    /// The widest modulus, 2^694 - 1, and values with full limbs: no column overflows.
    #[test]
    fn full_limbs() {
        let mut p = [u64::MAX; 11];
        p[10] >>= 10;
        let f = FpCtx::<24>::new(&p, 87);
        let c = Lanes { p: splat(&f.p), ninv: [f.ninv as u32; 8], one: splat(&f.one.v) };
        let mut v = [M29 as u32; 24];
        v[23] >>= 1;
        for low in 0..64 {
            v[0] = M29 as u32 - 2 - low;
            let x = Fp { v: csub(&f.p, &v) };
            let want = f.sqr(&x).v;
            assert_eq!(csub(&f.p, &lane(&sqr(&c, &splat(&v)), 3)), want);
            assert_eq!(csub(&f.p, &lane(&mul(&c, &splat(&v), &splat(&v)), 3)), want);
        }
    }

    #[test]
    fn parts_fill_every_entry() {
        assert_eq!(twice(&[[3; 8]; 6]), [[6; 8]; 6]);
        let c = Lanes { p: [[5; 8]; 6], ninv: [0; 8], one: [[1; 8]; 6] };
        assert_eq!(load(&c, &[Fp { v: [2; 6] }; 4], 1, 3), [[2, 2, 2, 1, 1, 1, 1, 1]; 6]);
        let mut t = [[9; 8]; 6];
        tail(&c.p, &mut t, &c.one, 0, &c.one, &[[1; 8]; 3]);
        assert_eq!(t[3..], [[12; 8], [6; 8], [0; 8]]);
    }
}
