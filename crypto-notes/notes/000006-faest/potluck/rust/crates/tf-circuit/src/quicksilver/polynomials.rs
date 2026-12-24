//! Secret polynomials over GF(2^128) whose leading coefficients lie in the subfield GF(256).
//!
//! These are QuickSilver's commitments to bytes: the leading coefficient is the committed value. A
//! product of degree `d` is interpolated from its leading coefficient and `d` values. Eight leading
//! coefficients are multiplied at once, so it costs `d + 1/8` field products.

use faest::params::DEGREE;
use faest::quicksilver::embed;
use std::ops::BitXor;
use std::sync::LazyLock;
use tf_core::bits::{bytes, bytes_mut};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Result, Shared};

/// The number of GF(256) factors packed into one field element.
const SLOTS: usize = 8;

/// Distinct evaluation points in GF(256).
static POINTS: LazyLock<[Gf128; SLOTS]> = LazyLock::new(|| std::array::from_fn(|i| embed(i as u8)));

/// A table of polynomials of one degree. Each coefficient holds one field element per 128 lanes.
#[derive(Clone)]
pub struct Polynomials {
    /// Lowest degree first.
    pub coefficients: Vec<Shared>,
}

impl Polynomials {
    /// Applies an F2-linear map to every coefficient.
    pub fn map(&self, linear: impl Fn(&BitMatrix) -> BitMatrix) -> Self {
        Self { coefficients: self.coefficients.iter().map(|c| c.map(&linear)).collect() }
    }

    /// The product with a public element of GF(256).
    pub fn scale(&self, factor: u8) -> Self {
        let factor = embed(factor);
        self.map(|plane| weighted_sum(&[factor], &[plane]))
    }

    fn degree(&self) -> usize {
        self.coefficients.len() - 1
    }

    fn leading(&self) -> &Shared {
        &self.coefficients[self.degree()]
    }

    fn evaluate(&self, point: Gf128) -> Shared {
        let powers: Vec<_> =
            std::iter::successors(Some(Gf128::ONE), |&p| Some(p * point)).take(self.degree() + 1).collect();
        Shared::combine(&Vec::from_iter(&self.coefficients), |planes| weighted_sum(&powers, planes))
    }
}

/// QuickSilver's sum, which lines up the leading coefficients. `rhs` may have the lower degree.
impl BitXor<&Polynomials> for Polynomials {
    type Output = Polynomials;
    fn bitxor(mut self, rhs: &Polynomials) -> Polynomials {
        assert!(rhs.degree() <= self.degree());
        self.coefficients.iter_mut().rev().zip(rhs.coefficients.iter().rev()).for_each(|(a, b)| *a ^= b);
        self
    }
}

/// The entry-wise product of each pair, in one round.
pub fn multiply<const N: usize>(
    abb: &mut dyn Abb,
    pairs: [[&Polynomials; 2]; N],
) -> Result<[Polynomials; N]> {
    let degree = |[a, b]: &[&Polynomials; 2]| a.degree() + b.degree();
    let entries = |table: &Shared| table.rows() * table.lanes() / 128;
    let as_column = |table: &Shared| table.reshape(entries(table), 128);

    // Each side is a list of values at the points, followed by the packed leading coefficients.
    let [left, right] = [0, 1].map(|side| {
        let mut factors = Vec::new();
        for pair in &pairs {
            factors
                .extend(POINTS[..degree(pair)].iter().map(|&point| as_column(&pair[side].evaluate(point))));
        }
        let leading: Vec<_> = pairs.iter().map(|pair| as_column(pair[side].leading())).collect();
        factors.push(Shared::stack(&Vec::from_iter(&leading)).map(pack));
        Shared::stack(&Vec::from_iter(&factors))
    });
    let values = abb.gf128_mul(&left, &right)?;
    let packed_from = pairs.iter().map(|pair| degree(pair) * entries(pair[0].leading())).sum();
    let leading = values.select_rows(packed_from..values.rows()).map(unpack);

    let (mut next_value, mut next_leading) = (0, 0);
    let product = |pair: &[&Polynomials; 2]| {
        let like = pair[0].leading();
        let take = |column: &Shared, next: &mut usize| {
            *next += entries(like);
            column.select_rows(*next - entries(like)..*next).reshape(like.rows(), like.lanes())
        };
        let mut known: Vec<_> = (0..degree(pair)).map(|_| take(&values, &mut next_value)).collect();
        known.push(take(&leading, &mut next_leading));
        interpolate(&known)
    };
    Ok(pairs.each_ref().map(product))
}

/// `target += weight * source`, on lists of field elements.
pub fn add_multiple(target: &mut [u64], weight: Gf128, source: &[u64]) {
    assert_eq!(target.len(), source.len());
    for (t, &s) in bytes_mut(target).as_chunks_mut().0.iter_mut().zip(bytes(source).as_chunks().0) {
        *t = (Gf128::from_bytes(*t) ^ (weight * Gf128::from_bytes(s))).to_bytes();
    }
}

/// The square of every entry of a table of field elements. Squaring is F2-linear.
pub fn squares(table: &BitMatrix) -> BitMatrix {
    let mut out = table.clone();
    for entry in bytes_mut(out.words_mut()).as_chunks_mut().0 {
        let element = Gf128::from_bytes(*entry);
        *entry = (element * element).to_bytes();
    }
    out
}

/// The sum of tables of field elements, with public weights.
fn weighted_sum(weights: &[Gf128], tables: &[&BitMatrix]) -> BitMatrix {
    let mut sum = BitMatrix::zero(tables[0].rows(), tables[0].lanes());
    for (&weight, table) in weights.iter().zip(tables) {
        match weight.to_u128() {
            0 => {}
            1 => sum ^= table,
            _ => add_multiple(sum.words_mut(), weight, table.words()),
        }
    }
    sum
}

/// The polynomials of degree `d`, given their values at the first `d` points and then their leading
/// coefficients.
fn interpolate(known: &[Shared]) -> Polynomials {
    /// Entry `[d][j]` holds the weights for coefficient `j`.
    static WEIGHTS: LazyLock<[Vec<Vec<Gf128>>; DEGREE + 1]> = LazyLock::new(|| {
        std::array::from_fn(|d| {
            let mut basis = lagrange_basis(&POINTS[..d]);
            basis.push(with_roots(&POINTS[..d]));
            (0..=d).map(|j| basis.iter().map(|b| b.get(j).copied().unwrap_or_default()).collect()).collect()
        })
    });
    let known = Vec::from_iter(known);
    let coefficient = |weights: &Vec<_>| Shared::combine(&known, |planes| weighted_sum(weights, planes));
    Polynomials { coefficients: WEIGHTS[known.len() - 1].iter().map(coefficient).collect() }
}

// The generator `x` of GF(2^128) has degree 16 over GF(256), so every element is `P(x)` for one
// polynomial `P` over GF(256) of degree below 16. Its slots are the values of `P` at the points.
// Packing chooses `P` of degree below 8, so in a product nothing wraps and the slots multiply.

const GENERATOR: Gf128 = Gf128::new(2);

/// Packs each group of [`SLOTS`] rows, all in GF(256), into one row.
fn pack(slots: &BitMatrix) -> BitMatrix {
    static WEIGHTS: LazyLock<Vec<Gf128>> = LazyLock::new(|| values_at(&lagrange_basis(&*POINTS), GENERATOR));
    let packed: Vec<_> = slots.to_elements().chunks(SLOTS).map(|group| dot(&WEIGHTS, group)).collect();
    BitMatrix::from_elements(&packed)
}

/// The slots of each row.
fn unpack(packed: &BitMatrix) -> BitMatrix {
    // The conjugates of `P(x)` over GF(256) are the values of `P` at the conjugates of `x`.
    fn conjugates(column: &BitMatrix) -> Vec<BitMatrix> {
        let power_256 = |column: &BitMatrix| Some((1..8).fold(squares(column), |power, _| squares(&power)));
        std::iter::successors(Some(column.clone()), power_256).take(16).collect()
    }
    static WEIGHTS: LazyLock<[Vec<Gf128>; SLOTS]> = LazyLock::new(|| {
        let known = conjugates(&BitMatrix::from_elements(&[GENERATOR]));
        let basis = lagrange_basis(&Vec::from_iter(known.iter().flat_map(BitMatrix::to_elements)));
        POINTS.map(|point| values_at(&basis, point))
    });
    let values = conjugates(packed);
    let slots = WEIGHTS.each_ref().map(|weights| weighted_sum(weights, &Vec::from_iter(&values)));
    BitMatrix::concat(&slots.each_ref()).reshape(SLOTS * packed.rows(), 128)
}

fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    a.iter().zip(b).fold(Gf128::ZERO, |sum, (&a, &b)| sum ^ (a * b))
}

// Public polynomials, as lists of coefficients with the lowest degree first.

fn with_roots<'a>(roots: impl IntoIterator<Item = &'a Gf128>) -> Vec<Gf128> {
    roots.into_iter().fold(vec![Gf128::ONE], |old, &root| {
        let mut new = [&[Gf128::ZERO], &old[..]].concat();
        new.iter_mut().zip(old).for_each(|(new, old)| *new ^= old * root);
        new
    })
}

/// Polynomial `i` is 1 at `points[i]` and 0 at the other points.
fn lagrange_basis(points: &[Gf128]) -> Vec<Vec<Gf128>> {
    let basis_polynomial = |&point: &Gf128| {
        let polynomial = with_roots(points.iter().filter(|&&other| other != point));
        let inverse = value_at(&polynomial, point).inverse();
        polynomial.into_iter().map(|coefficient| coefficient * inverse).collect()
    };
    points.iter().map(basis_polynomial).collect()
}

fn value_at(polynomial: &[Gf128], point: Gf128) -> Gf128 {
    polynomial.iter().rev().fold(Gf128::ZERO, |value, &coefficient| (value * point) ^ coefficient)
}

fn values_at(polynomials: &[Vec<Gf128>], point: Gf128) -> Vec<Gf128> {
    polynomials.iter().map(|polynomial| value_at(polynomial, point)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_core::Prg;
    use tf_mpc::clear::Clear;

    #[test]
    fn products_match_long_multiplication() {
        let (mut abb, mut prg) = (Clear::alone([0; 32]), Prg::new([1; 32]));
        for (d, e, rows) in [(1, 1, 1), (2, 1, 7), (2, 2, 8), (3, 4, 300)] {
            let [a, b] = [d, e].map(|degree| {
                let mut planes: Vec<_> = (0..degree).map(|_| prg.matrix(rows, 128)).collect();
                let leading: Vec<_> = (0..rows).map(|_| embed(prg.bytes::<1>()[0])).collect();
                planes.push(BitMatrix::from_elements(&leading));
                Polynomials { coefficients: planes.iter().map(|plane| abb.constant(plane)).collect() }
            });
            let [product] = multiply(&mut abb, [[&a, &b]]).unwrap();
            let plain =
                |p: &Polynomials| Vec::from_iter(p.coefficients.iter().map(|c| c.planes()[0].to_elements()));
            let mut expected = vec![vec![Gf128::ZERO; rows]; d + e + 1];
            for (i, a) in plain(&a).iter().enumerate() {
                for (j, b) in plain(&b).iter().enumerate() {
                    (0..rows).for_each(|row| expected[i + j][row] ^= a[row] * b[row]);
                }
            }
            assert_eq!(plain(&product), expected);
        }
    }
}
