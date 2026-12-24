//! Vectors mod q and mod 2^b: signed rotations, rounding to b bits and packing.
pub use crate::suite::{K, L};
use mldsa::encode::{pack, unpack};
use mldsa::ring::{add_assign, lifted, sub};
use mldsa::{Matrix, Poly, Q, SignedPoly};
use zeroize::Zeroize;

/// A vector of K polynomials, mod q or mod 2^b.
pub type VecK = [Poly; K];
/// A vector of L polynomials mod q.
pub type VecL = [Poly; L];
/// A vector of K polynomials over the integers.
pub type ShortK = [SignedPoly; K];
/// A vector of L polynomials over the integers.
pub type ShortL = [SignedPoly; L];

/// Bits of a packed value mod q.
pub const Q_BITS: u32 = 23;

/// Bytes of n polynomials at this many bits a value.
pub const fn packed_len(n: usize, bits: u32) -> usize {
    32 * n * bits as usize
}

/// A x1 + x2 mod q, for coefficients of size below q.
#[inline(never)]
pub fn image(a: &Matrix, x1: &ShortL, x2: &ShortK) -> VecK {
    let mut v = [[0; 256]; L];
    for i in 0..L {
        v[i] = lifted(&x1[i]);
    }
    let mut out = [[0; 256]; K];
    a.times(&v, &mut out);
    for i in 0..K {
        let mut e = lifted(&x2[i]);
        add_assign(&mut out[i], &e);
        e.zeroize();
    }
    v.zeroize();
    out
}

/// X^g p over the integers, for a public g below 512.
#[inline(never)]
pub fn rotate_short(p: &SignedPoly, g: u16) -> SignedPoly {
    let e = g as usize % 256;
    let sign: i32 = if g >= 256 { -1 } else { 1 };
    let mut out = [0; 256];
    for j in 0..e {
        out[j] = p[256 + j - e].wrapping_mul(-sign);
    }
    for j in e..256 {
        out[j] = p[j - e].wrapping_mul(sign);
    }
    out
}

/// X^g p mod q, for a public g below 512.
pub fn rotate(p: &Poly, g: u16) -> Poly {
    let e = g as usize % 256;
    let mut out = [0; 256];
    for j in 0..e {
        out[j] = if g >= 256 { p[256 + j - e] } else { sub(0, p[256 + j - e]) };
    }
    for j in e..256 {
        out[j] = if g >= 256 { sub(0, p[j - e]) } else { p[j - e] };
    }
    out
}

/// X^g p mod 2^bits, for a public g below 512.
pub fn rotate_bits(p: &Poly, g: u16, bits: u32) -> Poly {
    let e = g as usize % 256;
    let mask = (1u32 << bits) - 1;
    let mut out = [0; 256];
    for j in 0..e {
        out[j] = if g >= 256 { p[256 + j - e] } else { 0u32.wrapping_sub(p[256 + j - e]) & mask };
    }
    for j in e..256 {
        out[j] = if g >= 256 { 0u32.wrapping_sub(p[j - e]) & mask } else { p[j - e] };
    }
    out
}

/// The exponent of -X^g.
pub fn negated(g: u16) -> u16 {
    (g + 256) % 512
}

/// Adds X^g v to sum, mod q.
pub fn add_rotated(sum: &mut VecK, v: &VecK, g: u16) {
    for i in 0..K {
        add_assign(&mut sum[i], &rotate(&v[i], g));
    }
}

fn add_bits(sum: &mut Poly, p: &Poly, bits: u32) {
    let mask = (1u32 << bits) - 1;
    for j in 0..256 {
        sum[j] = sum[j].wrapping_add(p[j]) & mask;
    }
}

/// Adds X^g v to sum, mod 2^bits.
pub fn add_rotated_bits(sum: &mut VecK, v: &VecK, g: u16, bits: u32) {
    for i in 0..K {
        add_bits(&mut sum[i], &rotate_bits(&v[i], g, bits), bits);
    }
}

/// The nearest integer to 2^bits x / q, mod 2^bits, for x below q and bits up to 23. Since q is odd there is no tie.
/// The estimate t of the quotient is short by at most 1, and no division reads x.
pub fn enc(x: u32, bits: u32) -> u32 {
    let n = ((x as u64) << bits).wrapping_add(4190208);
    let t = (n >> 22).wrapping_mul(8396807) >> 24;
    let rest = n.wrapping_sub(t.wrapping_mul(Q as u64)) as u32;
    let short = 1 ^ (rest.wrapping_sub(Q) >> 31);
    (t as u32).wrapping_add(short) & ((1u32 << bits) - 1)
}

/// The nearest integer to q x / 2^bits, with halves rounded up, for x below 2^bits and bits up to 23. It lies below q.
pub fn dec(x: u32, bits: u32) -> u32 {
    ((2 * Q as u64).wrapping_mul(x as u64).wrapping_add(1u64 << bits) >> (bits + 1)) as u32
}

/// enc on each coefficient.
pub fn enc_vector(w: &VecK, bits: u32) -> VecK {
    let mut out = [[0; 256]; K];
    for i in 0..K {
        for j in 0..256 {
            out[i][j] = enc(w[i][j], bits);
        }
    }
    out
}

/// dec on each coefficient.
pub fn dec_vector(x: &VecK, bits: u32) -> VecK {
    let mut out = [[0; 256]; K];
    for i in 0..K {
        for j in 0..256 {
            out[i][j] = dec(x[i][j], bits);
        }
    }
    out
}

/// Appends the first n polynomials of v at this many bits a value, up to 23.
pub fn put_polys(out: &mut Vec<u8>, v: &[Poly], n: usize, bits: u32) {
    let mut row = [0u8; 736];
    for i in 0..n {
        pack(&v[i], bits, &mut row, 0);
        out.extend_from_slice(&row[..packed_len(1, bits)]);
    }
}

/// Reads n polynomials from place from into v. The caller has tested the length.
pub fn get_polys(bytes: &[u8], from: usize, bits: u32, v: &mut [Poly], n: usize) {
    for i in 0..n {
        v[i] = unpack(bytes, from + packed_len(i, bits), bits);
    }
}

/// Reads K polynomials from place from. The caller has tested the length.
pub fn get_vector(bytes: &[u8], from: usize, bits: u32) -> VecK {
    let mut v = [[0; 256]; K];
    get_polys(bytes, from, bits, &mut v, K);
    v
}

fn poly_below_q(p: &Poly) -> bool {
    let mut good = true;
    for j in 0..256 {
        if p[j] >= Q {
            good = false;
        }
    }
    good
}

/// Whether all values of the first n polynomials lie below q. For public data.
pub fn below_q(v: &[Poly], n: usize) -> bool {
    let mut good = true;
    for i in 0..n {
        if !poly_below_q(&v[i]) {
            good = false;
        }
    }
    good
}

fn offset(z: &SignedPoly, bits: u32) -> Poly {
    let mut p = [0; 256];
    for j in 0..256 {
        p[j] = (z[j] as u32).wrapping_add(1 << (bits - 1)) & ((1u32 << bits) - 1);
    }
    p
}

/// Appends a response: each value plus 2^(bits - 1), mod 2^bits.
pub fn put_response(out: &mut Vec<u8>, z: &ShortL, bits: u32) {
    let mut row = [0u8; 736];
    for i in 0..L {
        pack(&offset(&z[i], bits), bits, &mut row, 0);
        out.extend_from_slice(&row[..packed_len(1, bits)]);
    }
}

fn recentre(p: &Poly, bits: u32) -> SignedPoly {
    let mut z = [0; 256];
    for j in 0..256 {
        z[j] = p[j] as i32 - (1 << (bits - 1));
    }
    z
}

/// Reads a response from the start of bytes. The caller has tested the length.
pub fn get_response(bytes: &[u8], bits: u32) -> ShortL {
    let mut z = [[0; 256]; L];
    for i in 0..L {
        z[i] = recentre(&unpack(bytes, packed_len(i, bits), bits), bits);
    }
    z
}
