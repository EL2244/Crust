//! The public quadratic equations (Algorithm 2), and their action on many vectors at once.

use crate::field::Field;
use crate::hash::xof;
use crate::{Params, VARIABLES, blocks, tree};
use tf_core::Gf128;

/// One equation: a lower triangular matrix `A` and a vector `b` over the extension field.
pub struct Equation {
    /// The rows of `A` without their zeros, one after the other.
    triangle: Vec<u16>,
    b: Vec<u16>,
}

/// All equations of the key with this seed.
pub fn expand(params: &Params, seed: &[u8; 32]) -> Vec<Equation> {
    let width = params.field.bits() / 8;
    let triangle = VARIABLES * (VARIABLES + 1) / 2 * width;
    let mut counters = Vec::new();
    for i in 0..(triangle + VARIABLES * width) / 16 {
        counters.push(Gf128::new(i as u128));
    }
    let mut equations = Vec::with_capacity(params.equations());
    for i in 0..params.equations() {
        let key = Gf128::from_bytes(xof(0).absorb(seed).absorb(&(i as u16).to_le_bytes()).finish().bytes());
        let mut stream = Vec::with_capacity(16 * counters.len());
        blocks::append(&mut stream, &tree::encrypt(key, &counters));
        let (triangle, b) =
            (params.field.parse(&stream[..triangle]), params.field.parse(&stream[triangle..]));
        equations.push(Equation { triangle, b });
    }
    equations
}

impl Equation {
    /// The vector `b`.
    pub fn b(&self) -> &[u16] {
        &self.b
    }

    fn entry(&self, row: usize, column: usize) -> u16 {
        self.triangle[row * (row + 1) / 2 + column]
    }
}

/// Several vectors, prepared for multiplication by public matrices.
///
/// Arguments and results list the first coordinate of every vector, then the second, and so on.
/// The vectors may be secret: only public values select memory addresses.
pub struct Vectors {
    field: Field,
    count: usize,
    /// For each coordinate, each position of a nibble and each value of that nibble, the multiples.
    multiples: Vec<u16>,
}

impl Vectors {
    /// `coordinates` holds [`VARIABLES`] coordinates of each vector.
    pub fn new(field: Field, coordinates: &[u16]) -> Self {
        let count = coordinates.len() / VARIABLES;
        let mut multiples = Vec::with_capacity(VARIABLES * field.nibbles() * 16 * count);
        let mut table = vec![0; 16 * count];
        for index in 0..VARIABLES * field.nibbles() {
            let (coordinate, nibble) = (index / field.nibbles(), index % field.nibbles());
            tabulate(field, &mut table, &coordinates[coordinate * count..(coordinate + 1) * count], nibble);
            multiples.extend_from_slice(&table);
        }
        tf_core::ct::wipe(&mut table);
        Self { field, count, multiples }
    }

    /// Adds `factor` times one coordinate of every vector to `sum`.
    #[inline(always)]
    fn add(&self, sum: &mut [u16], factor: u16, coordinate: usize) {
        for nibble in 0..self.field.nibbles() {
            let value = usize::from(factor >> (4 * nibble) & 15);
            let at = ((coordinate * self.field.nibbles() + nibble) * 16 + value) * self.count;
            add(sum, &self.multiples[at..at + self.count]);
        }
    }

    /// Adds one coordinate of `A v` for every vector `v` to `sum`.
    #[inline(always)]
    fn add_row(&self, sum: &mut [u16], equation: &Equation, row: usize) {
        for column in 0..row + 1 {
            self.add(sum, equation.entry(row, column), column);
        }
    }

    /// Adds one coordinate of `A^T v` for every vector `v` to `sum`.
    #[inline(always)]
    fn add_column(&self, sum: &mut [u16], equation: &Equation, column: usize) {
        for row in column..VARIABLES {
            self.add(sum, equation.entry(row, column), row);
        }
    }

    /// `A v` for every vector `v`.
    pub fn times(&self, equation: &Equation) -> Vec<u16> {
        let mut out = vec![0; VARIABLES * self.count];
        for row in 0..VARIABLES {
            self.add_row(&mut out[row * self.count..(row + 1) * self.count], equation, row);
        }
        out
    }

    /// `A^T v` for every vector `v`.
    pub fn times_transpose(&self, equation: &Equation) -> Vec<u16> {
        let mut out = vec![0; VARIABLES * self.count];
        for column in 0..VARIABLES {
            self.add_column(&mut out[column * self.count..(column + 1) * self.count], equation, column);
        }
        out
    }

    /// The inner product of `b` with every vector.
    pub fn dot_b(&self, equation: &Equation) -> Vec<u16> {
        let mut out = vec![0; self.count];
        for i in 0..VARIABLES {
            self.add(&mut out, equation.b[i], i);
        }
        out
    }
}

/// Adds `terms[i]` to each `sum[i]`.
#[inline(always)]
pub(crate) fn add(sum: &mut [u16], terms: &[u16]) {
    assert!(sum.len() == terms.len());
    for i in 0..sum.len() {
        sum[i] ^= terms[i];
    }
}

/// Writes the multiples of `elements` by each of the 16 values of the nibble at this position.
fn tabulate(field: Field, table: &mut [u16], elements: &[u16], nibble: usize) {
    let count = elements.len();
    table.fill(0);
    for value in 1..16usize {
        let (done, rest) = table.split_at_mut(value * count);
        let low = value & (value - 1);
        if low == 0 {
            field.add_products(&mut rest[..count], &vec![(value as u16) << (4 * nibble); count], elements);
        } else {
            add(&mut rest[..count], &done[low * count..(low + 1) * count]);
            add(&mut rest[..count], &done[(value - low) * count..(value - low + 1) * count]);
        }
    }
}

impl Drop for Vectors {
    fn drop(&mut self) {
        tf_core::ct::wipe(&mut self.multiples);
    }
}

/// The inner products of corresponding vectors in `a` and `b`, which have the layout of [`Vectors`].
pub(crate) fn dots(field: Field, a: &[u16], b: &[u16]) -> Vec<u16> {
    let count = a.len() / VARIABLES;
    let mut products = vec![0; a.len()];
    field.add_products(&mut products, a, b);
    let mut sums = vec![0; count];
    for i in 0..VARIABLES {
        add(&mut sums, &products[i * count..(i + 1) * count]);
    }
    sums
}

/// Puts vectors in the layout of [`Vectors`].
pub fn interleave(vectors: &[[u16; VARIABLES]]) -> Vec<u16> {
    let count = vectors.len();
    let mut out = vec![0; VARIABLES * count];
    for i in 0..VARIABLES * count {
        out[i] = vectors[i % count][i / count];
    }
    out
}
