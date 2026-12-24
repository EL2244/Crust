//! The field F = Z_q[U] / (U^9 - 10) of about 2^207 elements, for the modulus q of ML-DSA. The binomial is
//! irreducible since 10 is not a cube mod q. The points of the parties lie in Z_q, and so do Lagrange weights.
//! The calls here take reduced elements, and places that lie inside their slices.
use crate::search::Set;
use mldsa::Q;
use mldsa::ring::{mul, reduce, sub};
use zeroize::Zeroize;

/// An element, as its nine coefficients below q, lowest first.
pub type Elem = [u32; 9];
/// The bytes of an element.
pub const BYTES: usize = 26;
/// Zero.
pub const ZERO: Elem = [0; 9];

/// The point of the party with this index: parties are numbered from 1 and indexed from 0.
pub fn point(index: usize) -> u32 {
    index as u32 + 1
}

/// a x + c, for x in Z_q.
pub fn scale_add(a: &Elem, x: u32, c: &Elem) -> Elem {
    let mut out = ZERO;
    for k in 0..9 {
        out[k] = reduce(a[k] as u64 * x as u64 + c[k] as u64);
    }
    out
}

/// a b + c, as the sum of c and the terms a U^k b_k.
pub fn mul_add(a: &Elem, b: &Elem, c: &Elem) -> Elem {
    let mut sum = *c;
    let mut p = *a;
    for k in 0..9 {
        sum = scale_add(&p, b[k], &sum);
        p = [mul(p[8], 10), p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]];
    }
    sum
}

/// The value at x of the polynomial with count coefficients at the places start, start + step and so on.
pub fn eval(c: &[Elem], start: usize, step: usize, count: usize, x: u32) -> Elem {
    let mut value = ZERO;
    let mut k = count;
    while k > 0 {
        k -= 1;
        value = scale_add(&value, x, &c[start + k * step]);
    }
    value
}

/// a^(q - 2), the inverse of a public nonzero a mod q.
fn invert(a: u32) -> u32 {
    let mut power = 1;
    let mut square = a;
    let mut e = Q - 2;
    while e > 0 {
        if e % 2 == 1 {
            power = mul(power, square);
        }
        square = mul(square, square);
        e /= 2;
    }
    power
}

/// The Lagrange weight at 0 of the party with index j, among the points of a set of parties.
pub fn weight(set: &Set, n: usize, j: usize) -> u32 {
    let mut above = 1;
    let mut below = 1;
    for m in 0..n {
        if set[m] && m != j {
            above = mul(above, point(m));
            below = mul(below, sub(point(m), point(j)));
        }
    }
    mul(above, invert(below))
}

/// Appends the number a_0 + a_1 2^23 + ... + a_8 2^184 in 26 bytes, least first. It is formed in two parts.
pub fn encode(a: &Elem, out: &mut Vec<u8>) {
    let low = a[0] as u128 + ((a[1] as u128) << 23) + ((a[2] as u128) << 46) + ((a[3] as u128) << 69);
    let low = low + ((a[4] as u128) << 92) + (((a[5] % 8192) as u128) << 115);
    let high =
        (a[5] / 8192) as u128 + ((a[6] as u128) << 10) + ((a[7] as u128) << 33) + ((a[8] as u128) << 56);
    out.extend_from_slice(&low.to_le_bytes());
    out.extend_from_slice(&high.to_le_bytes()[..10]);
}

/// The 23 bits of x from this place on.
fn bits(x: u128, from: u32) -> u32 {
    ((x >> from) % (1 << 23)) as u32
}

/// The nine values in the 26 bytes from this place on. The last value takes 24 bits, so no two strings read alike.
fn read(bytes: &[u8], at: usize) -> Elem {
    let mut low = [0; 16];
    let mut high = [0; 16];
    low.copy_from_slice(&bytes[at..at + 16]);
    high[..10].copy_from_slice(&bytes[at + 16..at + 26]);
    let low = u128::from_le_bytes(low);
    let high = u128::from_le_bytes(high);
    let middle = (low >> 115) as u32 + (high % 1024) as u32 * 8192;
    let (a, b, c, d, e) = (bits(low, 0), bits(low, 23), bits(low, 46), bits(low, 69), bits(low, 92));
    [a, b, c, d, e, middle, bits(high, 10), bits(high, 33), (high >> 56) as u32]
}

/// Reads count elements from this place on, if all their values are below q. Only that verdict shows in time.
pub fn decode(bytes: &[u8], at: usize, count: usize) -> Option<Vec<Elem>> {
    let mut out = Vec::with_capacity(count);
    let mut over = 0;
    for m in 0..count {
        let a = read(bytes, at + BYTES * m);
        for k in 0..9 {
            over |= (Q - 1).wrapping_sub(a[k]) >> 31;
        }
        out.push(a);
    }
    if ct::open(over) != 0 {
        out.zeroize();
        return None;
    }
    Some(out)
}
