//! The parts of FIPS 204 that the protocol calls: ExpandA and SampleInBall on bounded streams, and mldsa's ring.
use crate::params::Level;
use mldsa::MAX_K;
use mldsa::MAX_L;
use mldsa::ring;
use zeroize::Zeroize;

pub(crate) const Q: i32 = 8_380_417;
/// The 256 coefficients of a polynomial, or of its transform.
pub(crate) type Poly = [i32; 256];
/// The matrix A in the transform domain, as mldsa holds it, on the heap.
pub(crate) type Matrix = Box<mldsa::Matrix>;

/// The inverse mod q of the common denominator D of shares, which is 1, 2, 6, 12 or 60.
pub(crate) fn inverse(d: u64) -> i32 {
    match d {
        1 => 1,
        2 => 4_190_209,
        6 => 6_983_681,
        12 => 7_682_049,
        _ => 6_564_660,
    }
}
/// a mod q in 0..q-1, for any a.
#[inline(always)]
pub(crate) fn freeze(a: i32) -> i32 {
    let t = (a >> 1).wrapping_add(1 << 21) >> 22;
    let r = a.wrapping_sub(t.wrapping_mul(Q));
    r.wrapping_add((r >> 31) & Q)
}

/// The coefficients mod q, as mldsa holds them.
fn residues(p: &Poly) -> mldsa::Poly {
    let mut a = [0u32; 256];
    for i in 0..256 {
        a[i] = freeze(p[i]) as u32;
    }
    a
}
/// The coefficients of a, which lie below q.
fn signed(a: &mldsa::Poly) -> Poly {
    let mut p = [0i32; 256];
    for i in 0..256 {
        p[i] = a[i] as i32;
    }
    p
}
/// The transform of any integer polynomial, with values in 0..q-1.
pub(crate) fn ntt(p: &Poly) -> Poly {
    let mut a = residues(p);
    ring::ntt(&mut a);
    let out = signed(&a);
    a.zeroize();
    out
}
/// The entry of A in row r and column s, out of the transform, with values in 0..q-1.
pub(crate) fn entry(a: &Matrix, r: usize, s: usize) -> Poly {
    let mut x = a.rows[r][s];
    ring::intt(&mut x);
    signed(&x)
}
/// Adds the product of two transforms to sum, which holds at most 64 products.
pub(crate) fn add_product(a: &Poly, b: &Poly, sum: &mut [i64; 256]) {
    for i in 0..256 {
        sum[i] = sum[i].wrapping_add((a[i] as i64).wrapping_mul(b[i] as i64));
    }
}
fn reduced(sum: &[i64; 256]) -> mldsa::Poly {
    let mut a = [0u32; 256];
    for i in 0..256 {
        a[i] = ring::reduce(sum[i] as u64);
    }
    a
}
/// The polynomial whose transform is sum, with values in 0..q-1.
pub(crate) fn settle(sum: &[i64; 256]) -> Poly {
    let mut a = reduced(sum);
    ring::intt(&mut a);
    let out = signed(&a);
    a.zeroize();
    out
}
fn all_residues(v: &[Poly], count: usize, out: &mut [mldsa::Poly; MAX_L]) {
    for s in 0..count {
        out[s] = residues(&v[s]);
    }
}
fn all_signed(w: &[mldsa::Poly; MAX_K], count: usize, out: &mut [Poly]) {
    for r in 0..count {
        out[r] = signed(&w[r]);
    }
}
/// Sets out to A v mod q.
pub(crate) fn mat_vec(a: &Matrix, v: &[Poly], out: &mut [Poly]) {
    let (mut hat, mut w) = ([[0u32; 256]; MAX_L], [[0u32; 256]; MAX_K]);
    all_residues(v, a.l, &mut hat);
    ring::vector_ntt(&mut hat, a.l);
    a.times_ntt(&hat, &mut w);
    ring::vector_intt(&mut w, a.k);
    all_signed(&w, a.k, out);
    hat.zeroize();
    w.zeroize();
}

/// The values below q among 448 triples of bytes, with zeros where they run out.
fn triples(bytes: &[u8; 1344]) -> mldsa::Poly {
    let (mut a, mut j) = ([0u32; 256], 0);
    for t in 0..448 {
        let v = bytes[3 * t] as u32 + 256 * bytes[3 * t + 1] as u32 + 65536 * (bytes[3 * t + 2] % 128) as u32;
        if v < mldsa::Q && j < 256 {
            a[j] = v;
            j += 1;
        }
    }
    a
}
/// RejNTTPoly on 1,344 bytes of SHAKE128 (eight blocks). The values run out with chance under 2^-200.
fn uniform(rho: &[u8; 32], r: usize, s: usize) -> mldsa::Poly {
    let mut input = rho.to_vec();
    input.push(s as u8);
    input.push(r as u8);
    let mut bytes = [0u8; 1344];
    crate::hash::shake128(&input, &mut bytes);
    triples(&bytes)
}
fn expand_row(rho: &[u8; 32], r: usize, l: usize) -> [mldsa::Poly; MAX_L] {
    let mut row = [[0u32; 256]; MAX_L];
    for s in 0..l {
        row[s] = uniform(rho, r, s);
    }
    row
}
fn expand_rows(rho: &[u8; 32], k: usize, l: usize, rows: &mut [[mldsa::Poly; MAX_L]; MAX_K]) {
    for r in 0..k {
        rows[r] = expand_row(rho, r, l);
    }
}
/// ExpandA.
pub(crate) fn expand_a(level: &Level, rho: &[u8; 32]) -> Matrix {
    let mut a = Box::new(mldsa::Matrix { k: level.k, l: level.l, rows: [[[0; 256]; MAX_L]; MAX_K] });
    expand_rows(rho, level.k, level.l, &mut a.rows);
    a
}
/// SampleInBall on 256 bytes: eight of signs, then the places.
fn ball(bytes: &[u8; 256], tau: usize) -> Poly {
    let mut c = [0i32; 256];
    let (mut i, mut n) = (256 - tau, 0);
    for at in 8..256 {
        let j = bytes[at] as usize;
        if i < 256 && j <= i {
            c[i] = c[j];
            c[j] = 1 - 2 * ((bytes[n / 8] >> (n % 8)) & 1) as i32;
            i += 1;
            n += 1;
        }
    }
    c
}
/// SampleInBall on a public seed, with coefficients -1, 0 and 1, from 256 bytes of SHAKE256. Where the places run out,
/// which happens with chance under 2^-200, c has fewer than tau terms, and the filter of steering refuses it.
pub(crate) fn sample_in_ball(seed: &[u8], tau: usize) -> Poly {
    let mut bytes = [0u8; 256];
    crate::hash::shake256(seed, &mut bytes);
    ball(&bytes, tau)
}
/// Power2Round on a value in 0..q-1.
pub(crate) fn power2round(r: i32) -> (i32, i32) {
    let (r1, r0) = mldsa::round::power2round(r as u32);
    (r1 as i32, r0)
}
