//! Products in GF(2^128), each from 86 products in GF(16), in one round.
//!
//! The generator `x` of GF(2^128) has degree 32 over the subfield GF(16), so an element is a
//! polynomial over GF(16) with 32 coefficients and an unreduced product has 63. Such a product is
//! determined by its leading coefficient, its values at all 16 points and its remainders modulo 23
//! irreducible quadratics. A remainder takes three products by Karatsuba's method, so the total is
//! 1 + 16 + 3 * 23.

use crate::{Abb, Field, Product, Result, Shared};
use std::sync::LazyLock;
use tf_core::bits::{xor_bits, xor_into};
use tf_core::{BitMatrix, Gf128, Prg};

/// The number of GF(16) products in one GF(2^128) product.
pub const PRODUCTS: usize = 1 + 16 + 3 * QUADRATICS;

const QUADRATICS: usize = 23;
const COEFFICIENTS: usize = 32;

/// A root of x^4 + x + 1 in GF(2^128), which embeds [`Field::Gf16`].
const GF16_GENERATOR: Gf128 = Gf128::new(0xa2134422cd4054c9ff1099c31bbe8f22);

/// Maps an element to its factors of the small products; row `PRODUCTS * i + p` is bit `i` of factor `p`.
static ENCODE: LazyLock<BitMatrix> = LazyLock::new(encoding_matrix);
/// Maps the small products, in the same order, to the large one.
static DECODE: LazyLock<BitMatrix> = LazyLock::new(decoding_matrix);

/// Row-wise products in GF(2^128); both arguments have 128 lanes.
pub fn mul<A: Abb + ?Sized>(abb: &mut A, x: &Shared, y: &Shared) -> Result<Shared> {
    assert!(x.lanes() == 128 && y.lanes() == 128 && x.rows() == y.rows());
    let (scalar, vector) = (x.map(encode), y.map(encode));
    let products = abb.mul(&[Product { field: Field::Gf16, scalar: &scalar, vector: &vector }])?;
    Ok(products[0].map(|plane| split(plane).mix_rows(&DECODE).transpose()))
}

/// The factors of `n` elements as 4 rows, with factor `p` in lanes `n * p..n * (p + 1)`.
fn encode(elements: &BitMatrix) -> BitMatrix {
    elements.transpose().mix_rows(&ENCODE).reshape(4, PRODUCTS * elements.rows())
}

/// Rearranges the layout of [`encode`] into that of [`ENCODE`], with one lane per element.
fn split(joined: &BitMatrix) -> BitMatrix {
    joined.reshape(4 * PRODUCTS, joined.lanes() / PRODUCTS)
}

// Everything below builds the two public matrices, and need not be constant-time.

fn encoding_matrix() -> BitMatrix {
    let irreducible = |&[a, b]: &[u8; 2]| (0..16).all(|point| gf16_mul(point, point ^ a) != b);
    let quadratics: Vec<_> =
        (0..=255).map(|i| [i >> 4, i & 15]).filter(irreducible).take(QUADRATICS).collect();

    // The monomials c * x^degree, with c in a basis of GF(16), form a basis of GF(2^128).
    let (mut monomials, mut factors) = (Vec::new(), Vec::new());
    let mut constant = Gf128::ONE;
    for c in [1, 2, 4, 8] {
        let (mut monomial, mut values, mut remainders) = (constant, [c; 16], [[c, 0]; QUADRATICS]);
        for degree in 0..COEFFICIENTS {
            monomials.push(monomial);
            factors.push(if degree == COEFFICIENTS - 1 { c } else { 0 });
            factors.extend(values);
            factors.extend(remainders.iter().flat_map(|&[low, high]| [low, high, low ^ high]));

            monomial = monomial * Gf128::new(2);
            (0..).zip(&mut values).for_each(|(point, value)| *value = gf16_mul(*value, point));
            for ([low, high], &[a, b]) in remainders.iter_mut().zip(&quadratics) {
                // Multiply by x modulo x^2 + a * x + b.
                (*low, *high) = (gf16_mul(*high, b), *low ^ gf16_mul(*high, a));
            }
        }
        constant = constant * GF16_GENERATOR;
    }
    let bit = |row, lane| factors[PRODUCTS * row + lane % PRODUCTS] >> (lane / PRODUCTS) & 1 == 1;
    fit(&BitMatrix::from_elements(&monomials), &BitMatrix::from_fn(128, 4 * PRODUCTS, bit))
}

fn decoding_matrix() -> BitMatrix {
    // These fixed examples span all possible small products; a test checks every pair of basis elements.
    let examples = 4 * PRODUCTS + 16;
    let mut prg = Prg::new([0; 32]);
    let (x, y) = (prg.matrix(examples, 128), prg.matrix(examples, 128));
    fit(&split(&Field::Gf16.product(&encode(&x), &encode(&y))).transpose(), &plain_mul(&x, &y))
}

/// The matrix of a linear map that takes each row of `inputs` to the same row of `outputs`.
fn fit(inputs: &BitMatrix, outputs: &BitMatrix) -> BitMatrix {
    let mut system = BitMatrix::concat(&[inputs, outputs]);
    let mut pivots = Vec::new();
    for row in 0..system.rows() {
        let Some(lane) = (0..system.lanes()).find(|&lane| system.get(row, lane)) else { continue };
        assert!(lane < inputs.lanes(), "no linear map fits the examples");
        let pivot = system.row(row).to_vec();
        for other in 0..system.rows() {
            if other != row && system.get(other, lane) {
                xor_into(system.row_mut(other), &pivot);
            }
        }
        pivots.push((row, lane));
    }
    let mut columns = BitMatrix::zero(inputs.lanes(), outputs.lanes());
    for (row, lane) in pivots {
        xor_bits(columns.row_mut(lane), 0, system.row(row), inputs.lanes()..system.lanes());
    }
    columns.transpose()
}

/// The product of two public elements, modulo x^4 + x + 1.
fn gf16_mul(mut a: u8, b: u8) -> u8 {
    let mut product = 0;
    for bit in 0..4 {
        product ^= a * (b >> bit & 1);
        a = (a << 1) ^ (0x13 * (a >> 3));
    }
    product
}

fn plain_mul(x: &BitMatrix, y: &BitMatrix) -> BitMatrix {
    let products: Vec<_> = x.to_elements().into_iter().zip(y.to_elements()).map(|(x, y)| x * y).collect();
    BitMatrix::from_elements(&products)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clear::Clear;

    fn check(x: &BitMatrix, y: &BitMatrix) {
        let mut abb = Clear::alone([0; 32]);
        let product = abb.gf128_mul(&abb.constant(x), &abb.constant(y)).unwrap();
        assert_eq!(product.planes()[0], plain_mul(x, y));
        assert_eq!(abb.products[&(Field::Gf16, 1)], (PRODUCTS * x.rows()) as u64);
    }

    /// The circuit is bilinear, so this proves it right.
    #[test]
    fn every_pair_of_basis_elements() {
        let x = BitMatrix::from_fn(128 * 128, 128, |row, lane| lane == row / 128);
        let y = BitMatrix::from_fn(128 * 128, 128, |row, lane| lane == row % 128);
        check(&x, &y);
    }

    #[test]
    fn awkward_lengths() {
        let mut prg = Prg::new([1; 32]);
        for rows in [0, 1, 7, 63, 64, 65, 513] {
            check(&prg.matrix(rows, 128), &prg.matrix(rows, 128));
        }
    }
}
