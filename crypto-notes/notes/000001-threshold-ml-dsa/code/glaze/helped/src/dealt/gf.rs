//! The binary fields: B = GF(2)[y]/(y^5 + y^2 + 1), and L = B[Z]/(Z^51 + Z^6 + Z^3 + Z + 1) with 2^255 elements. Calls
//! on bytes that the text calls public may branch. So may == on elements of L. No other step branches on a value.
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;

/// Bits of an element of B.
pub const SMALL: usize = 5;
/// The degree of L over B.
pub const DEGREE: usize = 51;
/// Bytes of an element of L.
pub const BYTES: usize = 32;
const PLANE: u64 = (1 << DEGREE) - 1;

/// The product in B.
pub fn mul(a: u8, b: u8) -> u8 {
    let (mut out, mut x) = (0u8, a);
    for c in 0..SMALL {
        out ^= x & ((b >> c) & 1).wrapping_neg();
        x = ((x << 1) & 31) ^ (((x >> 4) & 1).wrapping_neg() & 5);
    }
    out
}

/// The inverse in B, and zero for zero.
pub fn inverse(a: u8) -> u8 {
    let a2 = mul(a, a);
    let a6 = mul(mul(a2, a2), a2);
    let a12 = mul(a6, a6);
    mul(mul(a12, a12), a6)
}

/// The trace from B to GF(2), which is the sum of the bits 0 and 3.
pub fn trace(a: u8) -> u8 {
    (a ^ (a >> 3)) & 1
}

/// The basis dual to 1, y, ..., y^4: the trace of DUAL[c] x is bit c of x.
pub const DUAL: [u8; SMALL] = [23, 25, 9, 22, 11];

/// The weights of the public points xs in interpolation at x.
pub fn weights(xs: &[u8], x: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(xs.len());
    for j in 0..xs.len() {
        let (mut above, mut below) = (1, 1);
        for l in 0..xs.len() {
            if l != j {
                above = mul(above, x ^ xs[l]);
                below = mul(below, xs[j] ^ xs[l]);
            }
        }
        out.push(mul(above, inverse(below)));
    }
    out
}

/// The weight L_j of the place j among t places, with place j at the element j + 1, in interpolation at 0.
pub fn lagrange(t: usize, j: usize) -> u8 {
    let mut xs = Vec::with_capacity(t);
    for l in 0..t {
        xs.push(l as u8 + 1);
    }
    weights(&xs, 0)[j]
}

/// Sixty-four elements of B side by side: word c holds bit c of each.
pub type Lanes = [u64; SMALL];

/// Each lane times y.
#[inline(always)]
pub fn double(x: &Lanes) -> Lanes {
    [x[4], x[0], x[1] ^ x[4], x[2], x[3]]
}

/// Each lane times one element.
#[inline(always)]
pub fn scale(x: &Lanes, a: u8) -> Lanes {
    let (mut out, mut power) = ([0; SMALL], *x);
    for c in 0..SMALL {
        let mask = (((a >> c) & 1) as u64).wrapping_neg();
        for i in 0..SMALL {
            out[i] ^= power[i] & mask;
        }
        power = double(&power);
    }
    out
}

/// The products lane by lane.
#[inline(always)]
pub fn times(x: &Lanes, y: &Lanes) -> Lanes {
    let (mut out, mut power) = ([0; SMALL], *x);
    for c in 0..SMALL {
        for i in 0..SMALL {
            out[i] ^= power[i] & y[c];
        }
        power = double(&power);
    }
    out
}

/// An element of L: bit z of word c is the coefficient of y^c Z^z.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "dealer"), derive(Debug))]
pub struct Big(pub Lanes);

impl DefaultIsZeroes for Big {}

/// The product without carries of two words of 51 bits. Each fourth bit of a factor is read at a time, so that at most
/// 13 ones meet in a column.
#[inline(always)]
fn carryless(x: u64, y: u64) -> u128 {
    const HOLES: u64 = 0x1111_1111_1111_1111;
    let mut out = 0;
    for k in 0..4 {
        let mut sum = 0u128;
        for i in 0..4 {
            let (a, b) = (x & (HOLES << i), y & (HOLES << ((k + 4 - i) % 4)));
            sum ^= (a as u128).wrapping_mul(b as u128);
        }
        out |= sum & ((((HOLES as u128) << 64) | HOLES as u128) << k);
    }
    out
}

/// A sum of products before its reduction.
#[derive(Clone, Copy, Default)]
pub struct Sum([u128; 2 * SMALL - 1]);

impl DefaultIsZeroes for Sum {}

impl Sum {
    /// Zero.
    pub const ZERO: Sum = Sum([0; 2 * SMALL - 1]);

    /// Adds a b.
    pub fn add(&mut self, a: &Big, b: &Big) {
        let mut own = [0u128; SMALL];
        for i in 0..SMALL {
            own[i] = carryless(a.0[i], b.0[i]);
            self.0[2 * i] ^= own[i];
        }
        for i in 0..SMALL {
            for j in i + 1..SMALL {
                self.0[i + j] ^= carryless(a.0[i] ^ a.0[j], b.0[i] ^ b.0[j]) ^ own[i] ^ own[j];
            }
        }
    }

    /// The element.
    pub fn reduce(&self) -> Big {
        let mut p = self.0;
        for k in (SMALL..2 * SMALL - 1).rev() {
            p[k - 5] ^= p[k];
            p[k - 3] ^= p[k];
        }
        let mut out = [0; SMALL];
        for c in 0..SMALL {
            let high = (p[c] >> DEGREE) as u64;
            let once = (p[c] as u64 & PLANE) ^ high ^ (high << 1) ^ (high << 3) ^ (high << 6);
            let high = once >> DEGREE;
            out[c] = (once & PLANE) ^ high ^ (high << 1) ^ (high << 3) ^ (high << 6);
        }
        Big(out)
    }
}

impl Big {
    /// Zero.
    pub const ZERO: Big = Big([0; SMALL]);
    /// One.
    pub const ONE: Big = Big([1, 0, 0, 0, 0]);

    /// An element of B as an element of L.
    pub fn small(a: u8) -> Big {
        let mut out = [0; SMALL];
        for c in 0..SMALL {
            out[c] = ((a >> c) & 1) as u64;
        }
        Big(out)
    }

    /// From its 51 coefficients in B, lowest first.
    pub fn of(v: &[u8]) -> Big {
        let mut out = [0; SMALL];
        for z in 0..DEGREE {
            for c in 0..SMALL {
                out[c] |= (((v[z] >> c) & 1) as u64) << z;
            }
        }
        Big(out)
    }

    /// The sum.
    #[inline(always)]
    pub fn plus(&self, b: &Big) -> Big {
        let (a, b) = (&self.0, &b.0);
        Big([a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3], a[4] ^ b[4]])
    }

    /// The product with an element of B.
    pub fn scale(&self, a: u8) -> Big {
        Big(scale(&self.0, a))
    }

    /// The product with a secret element of B.
    pub fn times_small(&self, a: u8) -> Big {
        let mut masks = [0; SMALL];
        for c in 0..SMALL {
            masks[c] = core::hint::black_box((((a >> c) & 1) as u64).wrapping_neg());
        }
        Big(times(&self.0, &masks))
    }

    /// The product.
    pub fn times(&self, b: &Big) -> Big {
        let mut sum = Sum::ZERO;
        sum.add(self, b);
        sum.reduce()
    }

    /// The inverse, and zero for zero.
    #[cfg(any(test, feature = "dealer"))]
    pub fn inverse(&self) -> Big {
        let mut out = *self;
        for _ in 0..253 {
            out = out.times(&out).times(self);
        }
        out.times(&out)
    }

    /// The 32 bytes: word c fills the bits 51 c to 51 c + 50, and the last bit is zero.
    pub fn encode(&self, out: &mut Vec<u8>) {
        let (mut held, mut bits) = (0u128, 0);
        for c in 0..SMALL {
            held |= (self.0[c] as u128) << bits;
            bits += DEGREE;
            while bits >= 8 {
                out.push(held as u8);
                held >>= 8;
                bits -= 8;
            }
        }
        out.push(held as u8);
    }

    /// The first 255 bits of 32 bytes.
    pub fn of_stream(b: &[u8; BYTES]) -> Big {
        let mut out = [0; SMALL];
        for c in 0..SMALL {
            let (at, mut word) = (DEGREE * c, 0u64);
            for i in 0..8 {
                if at / 8 + i < BYTES {
                    word |= (b[at / 8 + i] as u64) << (8 * i);
                }
            }
            out[c] = (word >> (at % 8)) & PLANE;
        }
        Big(out)
    }

    /// From 32 bytes that have been sent, unless the last bit is set.
    pub fn decode(b: &[u8; BYTES]) -> Option<Big> {
        if b[BYTES - 1] >> 7 == 0 { Some(Big::of_stream(b)) } else { None }
    }

    /// From the next 32 bytes of a stream.
    pub fn draw(s: &mut Stream) -> Big {
        let mut b = zeroize::Zeroizing::new([0u8; BYTES]);
        s.squeeze(&mut b[..]);
        Big::of_stream(&b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_small_field() {
        for a in 0..32u8 {
            let (mut x, mut sum) = (a, 0);
            for _ in 0..5 {
                sum ^= x;
                x = mul(x, x);
            }
            assert_eq!((sum, x), (trace(a), a));
            assert!(a == 0 || mul(a, inverse(a)) == 1);
            (0..5).for_each(|c| assert_eq!(trace(mul(DUAL[c], a)), (a >> c) & 1));
            for b in 0..32u8 {
                assert_eq!(Big::small(a).times(&Big::small(b)), Big::small(mul(a, b)));
                assert_eq!(times(&Big::small(a).0, &Big::small(b).0), Big::small(mul(a, b)).0);
            }
        }
    }

    /// Z has degree 51 over GF(2), so the modulus is irreducible, also over B.
    #[test]
    fn the_large_field() {
        let z = Big([2, 0, 0, 0, 0]);
        let squared = |n| (0..n).fold(z, |x: Big, _| x.times(&x));
        assert!(squared(51) == z && squared(3) != z && squared(17) != z);
        let mut s = pingo::hash::xof("pingo/test", &[b"big"]);
        let (a, b, c) = (Big::draw(&mut s), Big::draw(&mut s), Big::draw(&mut s));
        assert_eq!(a.times(&b).times(&c), a.times(&b.times(&c)));
        assert_eq!(a.times(&b.plus(&c)), a.times(&b).plus(&a.times(&c)));
        assert_eq!(a.times(&a.inverse()), Big::ONE);
        assert_eq!(a.scale(19), a.times(&Big::small(19)));
        let all = Big([PLANE; SMALL]);
        assert_eq!(all.times(&all).times(&all.inverse()), all);
        let mut bytes = Vec::new();
        a.encode(&mut bytes);
        let mut bytes: [u8; BYTES] = bytes.try_into().unwrap();
        assert_eq!(Big::decode(&bytes), Some(a));
        bytes[31] |= 128;
        assert_eq!((Big::decode(&bytes), Big::of_stream(&bytes)), (None, a));
    }
}
