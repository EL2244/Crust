//! Interpolation, linear systems and changes of packed values, in either field.
use moulin_core::field::{Fq, Scalar};
use moulin_core::fips::{LEN_L, Matrix, inverse_ntt, ntt};
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::shamir::{lagrange, numbers};

/// The values at x of the polynomials of least degree through these rows of points.
pub fn through<F: Scalar>(points: &[u8], rows: &[impl AsRef<[F]>], x: i64) -> Vec<F> {
    let weights = lagrange(&numbers::<F>(points), F::small(x));
    let at = |k: usize| rows.iter().zip(&weights).fold(F::ZERO, |sum, (row, &w)| sum + w * row.as_ref()[k]);
    (0..rows[0].as_ref().len()).map(at).collect()
}

/// a + b.
pub fn plus<F: Scalar>(a: &[F], b: &[F]) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a + b).collect()
}

/// a - b.
pub fn minus<F: Scalar>(a: &[F], b: &[F]) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a - b).collect()
}

/// The centred value.
pub fn centred<F: Scalar>(x: F) -> i64 {
    x.value() as i64 - if x.value() > F::MODULUS / 2 { F::MODULUS as i64 } else { 0 }
}

/// Brings rows of coefficients, each with its right side last, to reduced echelon form. It gives the rank, and the one
/// solution if the rank is full and no row contradicts it.
pub fn solve<F: Scalar>(mut rows: Vec<Vec<F>>) -> (usize, Option<Vec<F>>) {
    let (unknowns, mut rank) = (rows[0].len() - 1, 0);
    for column in 0..unknowns {
        let Some(pivot) = (rank..rows.len()).find(|&i| rows[i][column] != F::ZERO) else { continue };
        rows.swap(rank, pivot);
        let inverse = rows[rank][column].inv();
        let scaled = Vec::from_iter(rows[rank].iter().map(|&x| x * inverse));
        for row in &mut rows {
            let factor = row[column];
            if factor != F::ZERO {
                row[column..].iter_mut().zip(&scaled[column..]).for_each(|(x, &y)| *x = *x - factor * y);
            }
        }
        rows[rank] = scaled;
        rank += 1;
    }
    let whole = rank == unknowns && rows[rank..].iter().all(|row| row[unknowns] == F::ZERO);
    (rank, whole.then(|| rows[..rank].iter().map(|row| row[unknowns]).collect()))
}

/// The count values that start at a byte.
pub fn values<F: Scalar>(bytes: &[u8], start: usize, count: usize) -> Vec<F> {
    read_values(&bytes[start..start + Vector::of::<F>(count).len()])
}

/// Writes values at a byte.
pub fn put<F: Scalar>(bytes: &mut [u8], start: usize, values: &[F]) {
    let packed = write_values(values);
    bytes[start..start + packed.len()].copy_from_slice(&packed);
}

/// Adds to some of the count values that start at a byte.
pub fn add<F: Scalar>(bytes: &mut [u8], start: usize, count: usize, by: &[(usize, F)]) {
    let mut x = values::<F>(bytes, start, count);
    by.iter().for_each(|&(i, e)| x[i] = x[i] + e);
    put(bytes, start, &x);
}

/// x from (A - B) x, slot by slot.
pub fn under_difference(a: &Matrix, b: &Matrix, difference: &[Fq]) -> Vec<Fq> {
    let (mut d, mut s1) = (difference.to_vec(), vec![Fq::ZERO; LEN_L]);
    d.chunks_mut(256).for_each(ntt);
    for i in 0..256 {
        let row = |j: usize| (0..5).map(move |c| a.entry(256 * j + i, c) - b.entry(256 * j + i, c));
        let rows = Vec::from_iter((0..6).map(|j| Vec::from_iter(row(j).chain([d[256 * j + i]]))));
        solve(rows).1.unwrap_or_default().into_iter().enumerate().for_each(|(c, x)| s1[256 * c + i] = x);
    }
    s1.chunks_mut(256).for_each(inverse_ntt);
    s1
}
