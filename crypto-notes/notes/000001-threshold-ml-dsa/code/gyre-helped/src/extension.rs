//! The fields F_{q^D} = F_q[Z]/(Z^D - a) of the check's coins (D = 16) and of the locks (D = 11), with a the
//! least value that makes the polynomial irreducible: a is no p-th power for each prime p that divides D.
use crate::field::{add, mul, sub};
use zeroize::DefaultIsZeroes;

/// An element a_0 + a_1 Z + ... + a_{D-1} Z^{D-1}.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ext<const D: usize>(pub [u32; D]);

impl<const D: usize> Default for Ext<D> {
    fn default() -> Self {
        Ext([0; D])
    }
}

impl<const D: usize> DefaultIsZeroes for Ext<D> {}

/// The coin field of the check. Its size, about 2^368, leaves room for a union over the sets of helpers that
/// adaptive corruption may leave honest.
pub type F16 = Ext<16>;
/// The field of the locks.
pub type F11 = Ext<11>;

/// a in Z^D = a.
pub const fn tail(d: usize) -> u32 {
    match d {
        6 => 7,
        8 => 5,
        11 => 2,
        12 => 7,
        16 => 5,
        _ => 0,
    }
}

impl<const D: usize> Ext<D> {
    /// Zero.
    pub const ZERO: Self = Ext([0; D]);

    /// The element of F_q.
    pub fn of(x: u32) -> Self {
        let mut out = [0; D];
        out[0] = x;
        Ext(out)
    }

    /// D values from place at.
    pub fn at(values: &[u32], at: usize) -> Self {
        let mut out = [0; D];
        for i in 0..D {
            out[i] = values[at + i];
        }
        Ext(out)
    }

    /// The sum.
    pub fn plus(self, b: Self) -> Self {
        let mut out = self.0;
        for i in 0..D {
            out[i] = add(out[i], b.0[i]);
        }
        Ext(out)
    }

    /// The difference.
    pub fn minus(self, b: Self) -> Self {
        let mut out = self.0;
        for i in 0..D {
            out[i] = sub(out[i], b.0[i]);
        }
        Ext(out)
    }

    /// The product with an element of F_q.
    pub fn scale(self, x: u32) -> Self {
        let mut out = self.0;
        for i in 0..D {
            out[i] = mul(out[i], x);
        }
        Ext(out)
    }

    /// The product.
    pub fn times(self, b: Self) -> Self {
        let mut wide = [0u64; 32];
        for i in 0..D {
            for j in 0..D {
                // Each sum holds at most D products below 2^46, so it stays below 2^52.
                wide[i + j] += self.0[i] as u64 * b.0[j] as u64;
            }
        }
        let mut out = [0; D];
        for i in 0..D {
            let high = crate::field::reduce(wide[i + D]);
            out[i] = add(crate::field::reduce(wide[i]), mul(high, tail(D)));
        }
        Ext(out)
    }

    /// self + a b.
    pub fn plus_product(self, a: Self, b: Self) -> Self {
        self.plus(a.times(b))
    }

    /// self + a x for x in F_q.
    pub fn plus_scaled(self, a: Self, x: u32) -> Self {
        let mut out = self.0;
        for i in 0..D {
            out[i] = add(out[i], mul(a.0[i], x));
        }
        Ext(out)
    }

    /// Whether the element lies in F_q.
    pub fn is_base(&self) -> bool {
        let mut base = true;
        for i in 1..D {
            if self.0[i] != 0 {
                base = false;
            }
        }
        base
    }

    /// Appends the D values.
    pub fn push_to(&self, out: &mut alloc::vec::Vec<u32>) {
        out.extend_from_slice(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Q, pow};

    fn frobenius<const D: usize>(a: Ext<D>) -> Ext<D> {
        let (mut r, mut b, mut e) = (Ext::<D>::of(1), a, Q);
        while e > 0 {
            if e % 2 == 1 {
                r = r.times(b);
            }
            b = b.times(b);
            e /= 2;
        }
        r
    }

    // Z^q = a^((q-1)/D) Z. The polynomial is irreducible exactly when this factor has order D, since the orbit
    // of Z under x -> x^q then has D members, and a control polynomial with a square tail must fail.
    fn order_of_frobenius(d: usize, a: u32) -> usize {
        let w = pow(a, (Q - 1) / d as u32);
        let (mut x, mut n) = (w, 1);
        while x != 1 {
            x = crate::field::mul(x, w);
            n += 1;
        }
        n
    }

    #[test]
    fn tails_give_fields() {
        for d in [6, 8, 11, 12, 16] {
            assert_eq!(order_of_frobenius(d, tail(d)), d);
        }
        assert_ne!(order_of_frobenius(8, 4), 8);
        let z = Ext::<8>([0, 1, 0, 0, 0, 0, 0, 0]);
        assert_eq!(frobenius(z).0[1], pow(5, (Q - 1) / 8));
    }

    #[test]
    fn products_agree_with_the_frobenius() {
        let x = Ext::<11>([3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5]);
        let y = Ext::<11>([2, 7, 1, 8, 2, 8, 1, 8, 2, 8, 4]);
        assert_eq!(frobenius(x.times(y)), frobenius(x).times(frobenius(y)));
        let mut z = x;
        for _ in 0..11 {
            z = frobenius(z);
        }
        assert_eq!(z, x);
        assert_eq!(x.times(Ext::of(1)), x);
        assert_eq!(x.plus(y).minus(y), x);
    }
}
