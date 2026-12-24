//! The field K = F_q[Z]/(Z^16 - 10), in which the check of products draws its weights and challenges
//! (proofs/stateless.md, section 1). Z^16 - 10 is irreducible, since 10 is not a square mod q and q = 1 mod 4.
//!
//! An element is its 16 coefficients below q, lowest first, and takes 3 bytes a coefficient, little endian. No
//! step branches on a coefficient, apart from reading, whose input is public.
use crate::Abort;
use crate::bytes::Reader;
use crate::params::Q;
use mldsa::Stream;
use mldsa::ring::{add, mul, reduce, sub};

/// The degree of K over F_q.
pub const DEGREE: usize = 16;
/// The value of Z^16 in K.
pub const ROOT: u32 = 10;

/// An element of K.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fq16(pub [u32; DEGREE]);

impl zeroize::DefaultIsZeroes for Fq16 {}

impl Fq16 {
    /// Zero.
    pub const ZERO: Fq16 = Fq16([0; DEGREE]);
    /// One.
    pub const ONE: Fq16 = Fq16([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    /// Bytes of an element.
    pub const BYTES: usize = 3 * DEGREE;

    /// A value of F_q as an element of K.
    pub fn base(x: u32) -> Fq16 {
        let mut c = [0; DEGREE];
        c[0] = x;
        Fq16(c)
    }

    /// The sum.
    pub fn add(&self, o: &Fq16) -> Fq16 {
        let mut c = [0; DEGREE];
        for i in 0..DEGREE {
            c[i] = add(self.0[i], o.0[i]);
        }
        Fq16(c)
    }

    /// The difference.
    pub fn sub(&self, o: &Fq16) -> Fq16 {
        let mut c = [0; DEGREE];
        for i in 0..DEGREE {
            c[i] = sub(self.0[i], o.0[i]);
        }
        Fq16(c)
    }

    /// The negative.
    pub fn neg(&self) -> Fq16 {
        Fq16::ZERO.sub(self)
    }

    /// The product, with Z^(16 + k) = 10 Z^k: each sum of 16 products lies below 16 q^2 < 2^50, so one reduction
    /// serves each coefficient.
    pub fn mul(&self, o: &Fq16) -> Fq16 {
        let mut wide = [0u64; 2 * DEGREE];
        for i in 0..DEGREE {
            wide[i] = mul(ROOT, o.0[i]) as u64;
            wide[DEGREE + i] = o.0[i] as u64;
        }
        let mut c = [0; DEGREE];
        for k in 0..DEGREE {
            let mut s = 0u64;
            for i in 0..DEGREE {
                s = s.wrapping_add((self.0[i] as u64).wrapping_mul(wide[DEGREE + k - i]));
            }
            c[k] = reduce(s);
        }
        Fq16(c)
    }

    /// The product with a value of F_q.
    pub fn scale(&self, x: u32) -> Fq16 {
        let mut c = [0; DEGREE];
        for i in 0..DEGREE {
            c[i] = mul(self.0[i], x);
        }
        Fq16(c)
    }

    /// A uniform element, from a stream.
    pub fn draw(stream: &mut Stream) -> Fq16 {
        let mut c = [0; DEGREE];
        nunatak::draw::uniform(stream, &mut c);
        Fq16(c)
    }

    /// Appends the element's bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        for i in 0..DEGREE {
            out.extend_from_slice(&self.0[i].to_le_bytes()[..3]);
        }
    }

    /// Reads an element, and refuses a coefficient of q or more, so that each element has one encoding.
    pub fn read(r: &mut Reader) -> Result<Fq16, Abort> {
        let bytes = r.take(Fq16::BYTES)?;
        let mut c = [0; DEGREE];
        let mut fits = true;
        for i in 0..DEGREE {
            c[i] = bytes[3 * i] as u32 | (bytes[3 * i + 1] as u32) << 8 | (bytes[3 * i + 2] as u32) << 16;
            fits = fits && c[i] < Q;
        }
        if fits { Ok(Fq16(c)) } else { Err(Abort::Malformed) }
    }

    /// Appends the coefficients, for a vector that a line is fitted through.
    pub fn to_values(&self, out: &mut Vec<u32>) {
        out.extend_from_slice(&self.0);
    }

    /// The element whose coefficients are the first 16 values, with zeros for missing ones.
    pub fn from_values(v: &[u32]) -> Fq16 {
        let mut c = [0; DEGREE];
        for i in 0..DEGREE {
            if i < v.len() {
                c[i] = v[i];
            }
        }
        Fq16(c)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::oracle::prf;

    /// x^e in K.
    fn power(x: &Fq16, e: u32) -> Fq16 {
        let (mut result, mut base, mut e) = (Fq16::ONE, *x, e);
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            base = base.mul(&base);
            e >>= 1;
        }
        result
    }

    /// x^(q^16 - 2), whose digits in base q are q - 2 and then fifteen times q - 1.
    pub(crate) fn inverse(x: &Fq16) -> Fq16 {
        let mut result = power(x, Q - 2);
        let mut conjugate = *x;
        for _ in 1..DEGREE {
            conjugate = power(&conjugate, Q);
            result = result.mul(&power(&conjugate, Q - 1));
        }
        result
    }

    fn elements(count: usize) -> Vec<Fq16> {
        let mut stream = prf(&[5; 32], b"test", &[]);
        let mut out = Vec::new();
        for _ in 0..count {
            out.push(Fq16::draw(&mut stream));
        }
        out
    }

    /// The product by the definition: all 31 coefficients, and then Z^(16 + k) = 10 Z^k.
    fn schoolbook(a: &Fq16, b: &Fq16) -> Fq16 {
        let mut long = [0u32; 2 * DEGREE];
        for i in 0..DEGREE {
            for j in 0..DEGREE {
                long[i + j] = add(long[i + j], mul(a.0[i], b.0[j]));
            }
        }
        let mut c = [0; DEGREE];
        for k in 0..DEGREE {
            c[k] = add(long[k], mul(10, long[DEGREE + k]));
        }
        Fq16(c)
    }

    #[test]
    fn the_rules_of_a_ring_hold() {
        let e = elements(30);
        for i in 0..10 {
            let (a, b, c) = (e[3 * i], e[3 * i + 1], e[3 * i + 2]);
            assert_eq!(a.mul(&b), schoolbook(&a, &b));
            assert_eq!(a.mul(&b), b.mul(&a));
            assert_eq!(a.mul(&b).mul(&c), a.mul(&b.mul(&c)));
            assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
            assert_eq!(a.add(&b).sub(&b), a);
            assert_eq!(a.add(&a.neg()), Fq16::ZERO);
            assert_eq!(a.mul(&Fq16::ONE), a);
            assert_eq!(a.scale(b.0[3]), a.mul(&Fq16::base(b.0[3])));
        }
        let top = Fq16([Q - 1; DEGREE]);
        assert_eq!(top.mul(&top), schoolbook(&top, &top));
    }

    #[test]
    fn z_to_the_sixteenth_is_ten_and_the_ring_is_a_field() {
        let mut z = Fq16::ZERO;
        z.0[1] = 1;
        assert_eq!(power(&z, 16), Fq16::base(10));
        assert_ne!(power(&z, 8), Fq16::base(10));
        // 10 is not a square mod q, and 4 is, which makes Z^16 - 4 split.
        assert_eq!(power(&Fq16::base(10), (Q - 1) / 2), Fq16::base(Q - 1));
        assert_eq!(power(&Fq16::base(4), (Q - 1) / 2), Fq16::ONE);
        assert_eq!(Q % 4, 1);
        let e = elements(4);
        for a in [e[0], e[1], e[2], e[3], z, z.add(&Fq16::ONE)] {
            assert_eq!(a.mul(&inverse(&a)), Fq16::ONE);
        }
    }

    #[test]
    fn elements_read_back_and_values_of_q_are_refused() {
        let e = elements(2);
        let mut bytes = Vec::new();
        e[0].put(&mut bytes);
        e[1].put(&mut bytes);
        assert_eq!(bytes.len(), 2 * Fq16::BYTES);
        let mut r = Reader::new(&bytes);
        assert_eq!((Fq16::read(&mut r), Fq16::read(&mut r)), (Ok(e[0]), Ok(e[1])));
        assert!(r.done());
        for at in [0, 7, 15] {
            let mut b = bytes[..Fq16::BYTES].to_vec();
            b[3 * at..3 * at + 3].copy_from_slice(&Q.to_le_bytes()[..3]);
            assert_eq!(Fq16::read(&mut Reader::new(&b)), Err(Abort::Malformed));
            b[3 * at..3 * at + 3].copy_from_slice(&(Q - 1).to_le_bytes()[..3]);
            assert!(Fq16::read(&mut Reader::new(&b)).is_ok());
        }
        for n in [0, 1, Fq16::BYTES - 1] {
            assert_eq!(Fq16::read(&mut Reader::new(&bytes[..n])), Err(Abort::Malformed));
        }
        let mut values = Vec::new();
        e[0].to_values(&mut values);
        assert_eq!(Fq16::from_values(&values), e[0]);
        assert_eq!(Fq16::from_values(&[7]), Fq16::base(7));
    }
}
