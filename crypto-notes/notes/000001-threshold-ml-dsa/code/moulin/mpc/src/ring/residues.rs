//! Vectors of values modulo Q1 or one of its factors.
use super::{Evals, I192, Modulus, PRIMES, Sums, product};
use crate::secret::Secret;

/// Values modulo a modulus, as one row of residues for each prime. A row is named by the number of its prime,
/// so a vector mod Q3 and one mod Q1 give the same row for prime 1.
#[derive(Clone)]
pub struct Residues {
    pub modulus: Modulus,
    pub len: usize,
    rows: Secret<Vec<u64>>,
}

impl Residues {
    pub fn zero(modulus: Modulus, len: usize) -> Self {
        Self { modulus, len, rows: Secret::new(vec![0; modulus.count() * len]) }
    }

    /// The vector with no value.
    pub fn empty() -> Self {
        Self::zero(Modulus::Q3, 0)
    }

    pub fn of(modulus: Modulus, values: &[i64]) -> Self {
        let mut out = Self::zero(modulus, values.len());
        out.add_integers(values);
        out
    }

    pub fn of_wide(modulus: Modulus, values: &[i128]) -> Self {
        let mut out = Self::zero(modulus, values.len());
        for g in modulus.first()..modulus.end() {
            let row = out.row_mut(g);
            for i in 0..values.len() {
                row[i] = PRIMES[g].of_wide(values[i]);
            }
        }
        out
    }

    /// The values that these bytes hold, once their length and ranges have passed.
    pub fn read(modulus: Modulus, len: usize, bytes: &[u8]) -> Self {
        let (mut out, forms, mut at) = (Self::zero(modulus, len), modulus.vectors(len), 0);
        for k in 0..forms.len() {
            let values = forms[k].read_words(&bytes[at..at + forms[k].len()]);
            out.row_mut(modulus.first() + k).copy_from_slice(&values[..len]);
            at += forms[k].len();
        }
        out
    }

    /// The bytes of values that leave the party, and are public from here on.
    pub fn write(&self) -> Vec<u8> {
        ct::open_slice(&self.rows);
        let forms = self.modulus.vectors(self.len);
        let mut out = Vec::with_capacity(crate::wire::len(&forms));
        for k in 0..forms.len() {
            forms[k].write_words(&mut out, self.row(self.modulus.first() + k));
        }
        out
    }

    /// Whether two public vectors are equal.
    pub fn same(&self, other: &Self) -> bool {
        self.modulus == other.modulus && self.rows[..] == other.rows[..]
    }

    /// The residues modulo prime number g.
    pub fn row(&self, g: usize) -> &[u64] {
        let at = g - self.modulus.first();
        &self.rows[self.len * at..self.len * (at + 1)]
    }

    pub fn row_mut(&mut self, g: usize) -> &mut [u64] {
        let at = g - self.modulus.first();
        &mut self.rows[self.len * at..self.len * (at + 1)]
    }

    /// The values from start on, modulo a factor of this vector's modulus.
    pub fn slice(&self, modulus: Modulus, start: usize, len: usize) -> Self {
        assert!(self.modulus.holds(modulus), "a slice keeps primes of the vector");
        let mut out = Self::zero(modulus, len);
        for g in modulus.first()..modulus.end() {
            out.row_mut(g).copy_from_slice(&self.row(g)[start..start + len]);
        }
        out
    }

    /// The residues modulo prime number g of the values from start on, as integers of least size.
    pub fn centred_row(&self, g: usize, start: usize, len: usize) -> Secret<Vec<i64>> {
        let (row, mut out) = (&self.row(g)[start..start + len], Secret::new(vec![0; len]));
        for i in 0..len {
            out[i] = PRIMES[g].centre(row[i]);
        }
        out
    }

    /// Value i in [0, modulus).
    pub fn lift(&self, i: usize) -> I192 {
        let mut residues = [0; 4];
        for at in 0..self.modulus.count() {
            residues[at] = self.rows[self.len * at + i];
        }
        self.modulus.value_of(residues)
    }

    /// Value i as the integer of least size.
    pub fn centred(&self, i: usize) -> I192 {
        self.modulus.centre(self.lift(i))
    }

    /// Multiplies each value by a public factor.
    pub fn scale(&mut self, factor: I192) {
        for g in self.modulus.first()..self.modulus.end() {
            let (prime, row) = (PRIMES[g], self.row_mut(g));
            let grown = prime.grow(prime.of_big(factor));
            for i in 0..row.len() {
                row[i] = prime.shrink(product(row[i] as i64, grown));
            }
        }
    }

    /// Adds a vector whose modulus is a multiple of this one's.
    pub fn add(&mut self, other: &Self) {
        assert!(self.len == other.len && other.modulus.holds(self.modulus), "the vectors match");
        for g in self.modulus.first()..self.modulus.end() {
            let (prime, from, row) = (PRIMES[g], other.row(g), self.row_mut(g));
            for i in 0..row.len() {
                row[i] = prime.add(row[i], from[i]);
            }
        }
    }

    pub fn sub(&mut self, other: &Self) {
        assert!(self.len == other.len && other.modulus.holds(self.modulus), "the vectors match");
        for g in self.modulus.first()..self.modulus.end() {
            let (prime, from, row) = (PRIMES[g], other.row(g), self.row_mut(g));
            for i in 0..row.len() {
                row[i] = prime.sub(row[i], from[i]);
            }
        }
    }

    pub fn add_integers(&mut self, values: &[i64]) {
        assert!(self.len == values.len(), "the vectors match");
        for g in self.modulus.first()..self.modulus.end() {
            let (prime, row) = (PRIMES[g], self.row_mut(g));
            for i in 0..row.len() {
                row[i] = prime.add(row[i], prime.of(values[i]));
            }
        }
    }

    /// The product of this matrix of elements, row by row, with a vector of elements whose coefficients are
    /// integers. One element times another is the case of one row and one column.
    pub fn times(&self, vector: &Factor) -> Self {
        let mut out = Self::zero(self.modulus, self.len / vector.columns);
        for g in self.modulus.first()..self.modulus.end() {
            let (prime, bits) = (PRIMES[g], PRIMES[g].bits - 1 + vector.bits);
            let mut sum = Sums::zero(vector.degree, bits, out.len);
            sum.add_product(
                &Evals::of(vector.degree, bits, &self.centred_row(g, 0, self.len)),
                &vector.evals,
            );
            sum.residues(prime, out.row_mut(g));
        }
        out
    }
}

/// A vector of elements with integer coefficients, transformed once for all the products that it enters.
pub struct Factor {
    evals: Evals,
    degree: usize,
    columns: usize,
    /// The sum of the sizes of all coefficients is at most 2^bits.
    bits: u32,
}

impl Factor {
    /// Elements of this degree whose coefficients have sizes of at most 2^bits.
    pub fn new(degree: usize, coefficients: &[i64], bits: u32) -> Self {
        let bits = bits + coefficients.len().next_power_of_two().ilog2();
        // The other factor is a residue of size below 2^49.
        let evals = Evals::of(degree, 49 + bits, coefficients);
        Self { evals, degree, columns: coefficients.len() / degree, bits }
    }
}
