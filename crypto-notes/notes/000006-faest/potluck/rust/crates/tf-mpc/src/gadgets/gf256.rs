//! Inversion in the AES field, through the tower GF(256) over GF(16) over GF(4).
//!
//! Let `Y` generate a quadratic extension and have conjugate `Y + 1`. An element `a Y + b (Y + 1)`
//! has norm `n = a b + (a + b)^2 Y (Y + 1)` in the subfield and inverse `(b Y + a (Y + 1)) / n`.
//! Applying this twice ends in GF(4), where inversion is squaring and so linear. The four products
//! have 4, 2, 4 and 8 output bits, and zero maps to zero.

use crate::{Abb, Field, Product, Result, Shared};
use tf_core::BitMatrix;
use tf_core::sliced::{self, Wide};

/// The F2-linear map that sends the basis vector `$x` to `$image`, as one input mask per output bit.
macro_rules! linear_map {
    ($inputs:literal -> $outputs:literal, |$x:ident| $image:expr) => {{
        let mut masks = [0u16; $outputs];
        let mut entry = 0;
        while entry < $inputs * $outputs {
            let (input, output) = (entry / $outputs, entry % $outputs);
            let $x = 1u16 << input;
            masks[output] |= ($image >> output & 1) << input;
            entry += 1;
        }
        masks
    }};
}

/// A quadratic extension, for deriving the linear maps at compile time.
struct Extension {
    /// The modulus of the larger field.
    modulus: u16,
    /// The degree of the subfield.
    half: u32,
    /// The image of the subfield's `x`.
    embedded_x: u16,
    /// An element with conjugate `y + 1`.
    y: u16,
}

impl Extension {
    const fn new(modulus: u16) -> Self {
        let mut field = Self { modulus, half: modulus.ilog2() / 2, embedded_x: 2, y: 2 };
        // The subfield's modulus is x^half + x + 1.
        while field.power(field.embedded_x, field.half) != field.embedded_x ^ 1 {
            field.embedded_x += 1;
        }
        while field.power(field.y, 1 << field.half) != field.y ^ 1 {
            field.y += 1;
        }
        field
    }

    const fn mul(&self, mut a: u16, mut b: u16) -> u16 {
        let mut product = 0;
        while b != 0 {
            product ^= a * (b & 1);
            a = (a << 1) ^ (self.modulus * (a >> (2 * self.half - 1)));
            b >>= 1;
        }
        product
    }

    const fn power(&self, base: u16, exponent: u32) -> u16 {
        if exponent == 0 { 1 } else { self.mul(base, self.power(base, exponent - 1)) }
    }

    const fn embed(&self, small: u16) -> u16 {
        if small == 0 { 0 } else { (small & 1) ^ self.mul(self.embedded_x, self.embed(small >> 1)) }
    }

    /// `a Y + b (Y + 1)`, for `a` in the low half of `pair` and `b` in the high half.
    const fn join(&self, pair: u16) -> u16 {
        let (a, b) = (pair % (1 << self.half), pair >> self.half);
        self.mul(self.embed(a ^ b), self.y) ^ self.embed(b)
    }

    /// The conjugate of `join(pair)`.
    const fn join_conjugate(&self, pair: u16) -> u16 {
        self.power(self.join(pair), 1 << self.half)
    }

    /// Inverse of `join`.
    const fn split(&self, element: u16) -> u16 {
        let mut pair = 0;
        while self.join(pair) != element {
            pair += 1;
        }
        pair
    }

    /// The norm, from `a`, `b` and `a b` packed in that order.
    const fn norm(&self, triple: u16) -> u16 {
        let sum = self.embed((triple ^ (triple >> self.half)) % (1 << self.half));
        let linear_part = self.mul(self.power(sum, 2), self.mul(self.y, self.y ^ 1));
        (self.split(linear_part) >> self.half) ^ (triple >> (2 * self.half))
    }
}

const GF256: Extension = Extension::new(0x11b);
const GF16: Extension = Extension::new(0x13);

const SPLIT_256: [u16; 8] = linear_map!(8 -> 8, |x| GF256.split(x));
const SPLIT_NORM_256: [u16; 4] = linear_map!(12 -> 4, |x| GF16.split(GF256.norm(x)));
// Squaring in GF(4) adds the high bit to the low bit.
const INVERSE_NORM_16: [u16; 2] = linear_map!(6 -> 2, |x| GF16.norm(x) ^ (GF16.norm(x) >> 1));
const CONJUGATE_16: [u16; 4] = linear_map!(4 -> 4, |x| GF16.join_conjugate(x));
const CONJUGATE_256: [u16; 8] = linear_map!(8 -> 8, |x| GF256.join_conjugate(x));

/// Applies a linear map to `A` rows followed by `B` rows, which are absent if `B` is 0. Inlining
/// turns `masks` into straight-line XORs.
#[inline(always)]
fn apply<const A: usize, const B: usize, const O: usize>(masks: [u16; O], parts: &[&BitMatrix]) -> BitMatrix {
    let mut out = BitMatrix::zero(O, parts[0].lanes());
    for window in sliced::windows(out.stride()) {
        let first = window.load::<A>(parts[0]);
        let second = if B == 0 { [Wide::ZERO; B] } else { window.load(parts[1]) };
        let mut sums = [Wide::ZERO; O];
        for output in 0..O {
            for input in 0..A + B {
                if masks[output] >> input & 1 == 1 {
                    sums[output] = sums[output] ^ if input < A { first[input] } else { second[input - A] };
                }
            }
        }
        window.store(&mut out, sums);
    }
    out
}

fn product<A: Abb + ?Sized>(abb: &mut A, field: Field, scalar: &Shared, vector: &Shared) -> Result<Shared> {
    Ok(abb.mul(&[Product { field, scalar, vector }])?.remove(0))
}

/// The product of the two halves of `pair`.
fn product_of_halves<A: Abb + ?Sized>(abb: &mut A, field: Field, pair: &Shared) -> Result<Shared> {
    let k = field.degree();
    product(abb, field, &pair.select_rows(0..k), &pair.select_rows(k..2 * k))
}

/// Lane-wise inversion of the bytes whose bits are the 8 rows of `bytes`, in four rounds.
pub fn inverse<A: Abb + ?Sized>(abb: &mut A, bytes: &Shared) -> Result<Shared> {
    assert_eq!(bytes.rows(), 8);
    let outer = Shared::combine(&[bytes], |parts| apply::<8, 0, 8>(SPLIT_256, parts));
    let step = product_of_halves(abb, Field::Gf16, &outer)?;
    let inner = Shared::combine(&[&outer, &step], |parts| apply::<8, 4, 4>(SPLIT_NORM_256, parts));
    drop(step);
    let mut step = product_of_halves(abb, Field::Gf4, &inner)?;
    step = Shared::combine(&[&inner, &step], |parts| apply::<4, 2, 2>(INVERSE_NORM_16, parts));
    step = product(abb, Field::Gf4, &step, &inner)?;
    drop(inner);
    step = Shared::combine(&[&step], |parts| apply::<4, 0, 4>(CONJUGATE_16, parts));
    step = product(abb, Field::Gf16, &step, &outer)?;
    drop(outer);
    Ok(Shared::combine(&[&step], |parts| apply::<8, 0, 8>(CONJUGATE_256, parts)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clear::Clear;

    #[test]
    fn inverts_every_byte() {
        let lanes = 3 * 256 + 5;
        let mut abb = Clear::alone([0; 32]);
        let bytes = abb.constant(&BitMatrix::from_fn(8, lanes, |bit, lane| lane >> bit & 1 == 1));
        let inverses = inverse(&mut abb, &bytes).unwrap().planes()[0].transpose().to_bytes();
        for (lane, &inverse) in inverses.iter().enumerate() {
            match lane as u8 {
                0 => assert_eq!(inverse, 0),
                byte => assert_eq!(GF256.mul(byte.into(), inverse.into()), 1),
            }
        }
        let bits: u64 = abb.products.iter().map(|(&(field, m), n)| (field.degree() * m) as u64 * n).sum();
        assert_eq!(bits, 18 * lanes as u64);
    }
}
