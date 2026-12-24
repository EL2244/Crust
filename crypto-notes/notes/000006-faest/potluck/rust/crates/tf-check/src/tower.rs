//! The tower GF(2) < GF(4) < GF(16) < GF(2^128).
//!
//! GF(16) has the basis `1, g, w, g w` with `g^2 = g + 1` and `w^2 = w + g`, so GF(2) and GF(4) are
//! its first one and two coordinates. A public element is the number with those four bits. A
//! *sliced* element has one [`Vector`] per coordinate, and so stands for 512 elements.

use crate::vector::Vector;
use std::array::from_fn;
use tf_core::Gf128;

/// A sliced element of GF(16).
pub type Sliced = [Vector; 4];

/// The element `g`.
pub const G: usize = 0b0010;
/// The element `w`.
pub const W: usize = 0b0100;

/// The product of two public elements.
pub const fn product(a: usize, b: usize) -> usize {
    const fn times_g(a: usize) -> usize {
        (a & 0b1010) ^ (a & 0b1010) >> 1 ^ (a & 0b0101) << 1
    }
    let times_w = times_g(a >> 2) | (a ^ a << 2) & 0b1100;
    ((b & 1) * a) ^ ((b >> 1 & 1) * times_g(a)) ^ ((b >> 2 & 1) * times_w) ^ ((b >> 3) * times_g(times_w))
}

/// A public element of GF(16) inside GF(2^128).
pub fn embed(element: usize) -> Gf128 {
    let w = Gf128::new(0x8b49_8493_3933_4e30_987a_355c_bf0c_842b);
    let g = (w * w) ^ w;
    let basis = [Gf128::ONE, g, w, g * w];
    (0..4).filter(|bit| element >> bit & 1 == 1).fold(Gf128::ZERO, |sum, bit| sum ^ basis[bit])
}

/// The sum of two sliced elements.
#[inline(always)]
pub fn add<const N: usize>(mut a: [Vector; N], b: [Vector; N]) -> [Vector; N] {
    for bit in 0..N {
        a[bit] ^= b[bit];
    }
    a
}

/// The F2-linear map that sends coordinate `i` to `images[i]`. Inlining turns it into plain XORs.
#[inline(always)]
pub fn linear<const I: usize, const O: usize>(images: [usize; I], input: [Vector; I]) -> [Vector; O] {
    let mut output = [Vector::ZERO; O];
    for i in 0..I {
        for bit in 0..O {
            if images[i] >> bit & 1 == 1 {
                output[bit] ^= input[i];
            }
        }
    }
    output
}

/// `C * a`.
#[inline(always)]
pub fn times<const C: usize>(a: Sliced) -> Sliced {
    linear(const { [C, product(C, 2), product(C, 4), product(C, 8)] }, a)
}

/// The coordinates of `a` from `first` on, continued with zeros.
#[inline(always)]
pub fn part<const I: usize, const O: usize>(a: [Vector; I], first: usize) -> [Vector; O] {
    from_fn(|bit| if first + bit < I { a[first + bit] } else { Vector::ZERO })
}

/// The product of a scalar in GF(2^`K`) with `N / K` elements of that field.
#[inline(always)]
pub fn mul<const K: usize, const N: usize>(scalar: [Vector; K], vector: [Vector; N]) -> [Vector; N] {
    let scalar = part(scalar, 0);
    let times_w = times::<W>(scalar);
    let multiples = [scalar, times::<G>(scalar), times_w, times::<G>(times_w)];
    let mut sum = [Vector::ZERO; N];
    for i in 0..N {
        for bit in 0..K {
            sum[i - i % K + bit] ^= multiples[i % K][bit] & vector[i];
        }
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sliced(element: usize) -> Sliced {
        from_fn(|bit| Vector::from_words([(element >> bit & 1) as u64; 8]))
    }

    fn plain(element: Sliced) -> usize {
        (0..4).map(|bit| (Vector::elements(&element)[4 * bit].to_u128() as usize) << bit).sum()
    }

    #[test]
    fn the_three_representations_agree() {
        for (a, b) in (0..256).map(|pair| (pair / 16, pair % 16)) {
            assert_eq!(embed(a) == embed(b), a == b);
            assert_eq!(embed(a) * embed(b), embed(product(a, b)));
            assert_eq!(plain(mul(sliced(a), sliced(b))), product(a, b));
        }
    }
}
