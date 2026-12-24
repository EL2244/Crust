//! The quadratic equations on secret vectors, with one layer of products in GF(16).
//!
//! An element of the extension field is written in coordinates over GF(16). Its product with an
//! element of GF(16) is then one product for each coordinate.
//!
//! A vector has one entry for each of the 64 unknowns. Several vectors are listed as in
//! [`Vectors`]: the first entry of each, then the second of each, and so on, one entry to a lane.

use mqom::equations::{Equation, Vectors};
use mqom::field::{Field, embed, embed_all};
use mqom::{Params, VARIABLES};
use tf_core::BitMatrix;
use tf_mpc::{Abb, Product, Result, Shared};

/// A basis of either extension field over GF(16); the smaller field uses the first two elements.
const BASIS: [u16; 4] = [1, 2, 0x100, 0x200];

/// The element with the coordinates in the nibbles of `coordinates`.
fn join(field: Field, coordinates: u16) -> u16 {
    let term = |c: usize| field.mul(BASIS[c], embed((coordinates >> (4 * c)) as u8 & 15));
    (0..field.nibbles()).fold(0, |sum, c| sum ^ term(c))
}

/// The matrix of the inverse of [`join`], which acts on each byte on its own.
fn splitting(field: Field) -> BitMatrix {
    let split = |bit: usize| (0..256).find(|&pair| join(Field::Gf256, pair) == 1 << bit).expect("a basis");
    let columns: Vec<_> = (0..8).map(split).collect();
    BitMatrix::from_fn(field.bits(), field.bits(), |r, c| {
        r / 8 == c / 8 && columns[c % 8] >> (r % 8) & 1 == 1
    })
}

/// One lane for each element, and four rows for each coordinate.
fn coordinates(field: Field, elements: &[u16]) -> BitMatrix {
    let bits = BitMatrix::from_bytes(elements.len(), field.bits(), &field.serialize(elements));
    bits.transpose().mix_rows(&splitting(field))
}

/// One vector for each equation, on top of each other.
fn per_equation(field: Field, equations: &[Equation], vector: impl Fn(&Equation) -> Vec<u16>) -> BitMatrix {
    let parts: Vec<_> = equations.iter().map(|equation| coordinates(field, &vector(equation))).collect();
    BitMatrix::stack(&parts.iter().collect::<Vec<_>>())
}

/// Sums the entries of each vector in a result of [`per_equation`]. Returns the sums of the first
/// vector for all equations, then those of the second, and so on.
fn entry_sums(field: Field, products: &BitMatrix) -> Vec<u16> {
    let count = products.lanes() / VARIABLES;
    let mut sums = BitMatrix::zero(products.rows(), count);
    (0..VARIABLES).for_each(|i| sums.xor_lanes(0, products, i * count..(i + 1) * count));
    field.parse(&sums.transpose().to_bytes()).into_iter().map(|sum| join(field, sum)).collect()
}

/// The entries of the key, each repeated `count` times, as the four rows of a scalar.
fn key_scalar(key: &Shared, count: usize) -> Shared {
    key.reshape(VARIABLES, 4).select_rows((0..VARIABLES * count).map(|lane| lane / count)).transpose()
}

fn from_elements(field: Field, rows: usize, elements: &[u16]) -> BitMatrix {
    BitMatrix::from_bytes(rows, elements.len() * field.bits() / rows, &field.serialize(elements))
}

/// The values `x^T A x + b^T x` of all equations at the key, as one row of 256 bits.
pub fn values(abb: &mut dyn Abb, params: &Params, equations: &[Equation], key: &Shared) -> Result<Shared> {
    let field = params.field;
    let mut vector = key.map(|plane| {
        let vectors = Vectors::new(field, &embed_all(&plane.to_bytes()));
        per_equation(field, equations, |equation| vectors.times(equation))
    });
    abb.add_public(&mut vector, &per_equation(field, equations, |equation| equation.b().to_vec()));
    let product = Product { field: tf_mpc::Field::Gf16, scalar: &key_scalar(key, 1), vector: &vector };
    Ok(abb.mul(&[product])?[0].map(|plane| from_elements(field, 1, &entry_sums(field, plane))))
}

/// The two lower coefficients of `v^T A v + r b^T v` at `v = x0 + r x`: `x0^T A x0` and
/// `x^T (A + A^T) x0 + b^T x0`. `x0` has one row for each entry of the vectors. Each result has a
/// row of 256 bits for each vector.
pub fn coefficients(
    abb: &mut dyn Abb,
    params: &Params,
    equations: &[Equation],
    key: &Shared,
    x0: &Shared,
) -> Result<[Shared; 2]> {
    let (field, count) = (params.field, x0.rows() / VARIABLES);
    let (mut images, mut symmetric, mut linear) = (Vec::new(), Vec::new(), Vec::new());
    for plane in x0.planes() {
        let vectors = Vectors::new(field, &field.parse(&plane.to_bytes()));
        let image = per_equation(field, equations, |equation| vectors.times(equation));
        symmetric.push(per_equation(field, equations, |equation| vectors.times_transpose(equation)) ^ &image);
        images.push(image);
        let dots: Vec<_> = equations.iter().map(|equation| vectors.dot_b(equation)).collect();
        let by_vector: Vec<_> = (0..count).flat_map(|v| dots.iter().map(move |dot| dot[v])).collect();
        linear.push(from_elements(field, count, &by_vector));
    }
    let [images, symmetric, linear] = [images, symmetric, linear].map(Shared::from_planes);

    let split = x0.transpose().mix_rows(&splitting(field));
    let mut scalars: Vec<_> = (0..field.nibbles()).map(|c| split.select_rows(4 * c..4 * c + 4)).collect();
    scalars.push(key_scalar(key, count));
    let vector = |c| if c < field.nibbles() { &images } else { &symmetric };
    let product = |(c, scalar)| Product { field: tf_mpc::Field::Gf16, scalar, vector: vector(c) };
    let mut products = abb.mul(&scalars.iter().enumerate().map(product).collect::<Vec<_>>())?;

    let cross = products.pop().expect("the product with the key");
    let constant = Shared::combine(&products.iter().collect::<Vec<_>>(), |planes| {
        let mut sums = vec![0; count * equations.len()];
        for (plane, basis) in planes.iter().zip(BASIS) {
            field.add_products(&mut sums, &vec![basis; count * equations.len()], &entry_sums(field, plane));
        }
        from_elements(field, count, &sums)
    });
    Ok([constant, cross.map(|plane| from_elements(field, count, &entry_sums(field, plane))) ^ &linear])
}
