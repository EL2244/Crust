//! Products over the integers. No prime of Q1 splits the ring fully, so a product is taken modulo enough
//! auxiliary primes to fix the integer result, which is then read modulo a prime of Q1 or as an integer.
use super::BASE;
use super::ntt::Ntt;
use super::prime::{Prime, power, product};
use crate::secret::Secret;

/// The auxiliary primes, each just below 2^61, with roots of order 2N.
#[allow(long_running_const_eval)]
pub static AUX: [Ntt; 3] = [
    Ntt::new(2_305_843_009_211_662_337, 2_046_744_674_361_858_571),
    Ntt::new(2_305_843_009_211_596_801, 144_043_840_689_699_904),
    Ntt::new(2_305_843_009_211_400_193, 1_099_332_825_839_878_591),
];

/// The count of auxiliary primes for results of size about 2^bits. Their product M passes 2^(bits + 2) (1 -
/// 2^-38), and results are exact up to the size 3M/8.
const fn primes_for(bits: u32) -> usize {
    let count = (bits as usize + 62) / 61;
    assert!(count <= 3, "three auxiliary primes hold the result");
    count
}

/// The whole product of two words.
#[inline(always)]
pub fn wide(a: u64, b: u64) -> u128 {
    (a as u128).wrapping_mul(b as u128)
}

/// Sixteen products of values below p stay below 2^65 p, which one reduction takes.
const LAZY: usize = 16;

/// Ring elements by their values at roots of unity, modulo the first auxiliary primes.
pub struct Evals {
    /// The count of coefficients of one element, and of all.
    degree: usize,
    len: usize,
    primes: usize,
    /// The values, prime by prime.
    values: Secret<Vec<u64>>,
}

impl Evals {
    /// Elements of this degree with these coefficients, of sizes below 2^61.9, for products of size about
    /// 2^bits.
    pub fn of(degree: usize, bits: u32, coefficients: &[i64]) -> Self {
        Self::in_rows(degree, degree, bits, coefficients)
    }

    /// The same, with each element read as its degree/128 parts in the base subring, each of which is
    /// transformed.
    pub fn of_parts(degree: usize, bits: u32, coefficients: &[i64]) -> Self {
        Self::in_rows(degree, BASE, bits, coefficients)
    }

    fn in_rows(degree: usize, rows: usize, bits: u32, coefficients: &[i64]) -> Self {
        let (len, primes) = (coefficients.len(), primes_for(bits));
        let mut values = Secret::new(vec![0; primes * len]);
        for e in 0..primes * (len / degree) {
            let (aux, start) = (&AUX[e / (len / degree)], degree * (e % (len / degree)));
            let (from, to) =
                (&coefficients[start..start + degree], &mut values[degree * e..degree * (e + 1)]);
            for i in 0..degree {
                to[i] = (from[i] as u64).wrapping_add(2 * aux.prime);
            }
            aux.forward(to, rows);
        }
        Self { degree, len, primes, values }
    }

    /// The values modulo auxiliary prime c.
    pub fn row(&self, c: usize) -> &[u64] {
        &self.values[self.len * c..self.len * (c + 1)]
    }

    /// The same elements times 2^64, which cancels the factor that one reduction of a product leaves.
    pub fn raised(mut self) -> Self {
        for c in 0..self.primes {
            let word = power(2, 64, AUX[c].prime);
            AUX[c].scale(&mut self.values[self.len * c..self.len * (c + 1)], word);
        }
        self
    }

    /// The product with raised elements, value by value.
    pub fn times(&self, raised: &Self) -> Self {
        assert!(raised.len == self.len && raised.primes >= self.primes, "the factors match");
        let mut values = Secret::new(vec![0; self.primes * self.len]);
        for c in 0..self.primes {
            let (x, y, out) = (self.row(c), raised.row(c), &mut values[self.len * c..self.len * (c + 1)]);
            for i in 0..out.len() {
                out[i] = AUX[c].reduce(wide(x[i], y[i]));
            }
        }
        Self { degree: self.degree, len: self.len, primes: self.primes, values }
    }
}

/// Sums of products of elements, by their values over 2^64, as Ntt::reduce leaves them.
pub struct Sums {
    degree: usize,
    len: usize,
    pub primes: usize,
    values: Secret<Vec<u64>>,
}

impl Sums {
    /// Elements that are 0, for sums of size about 2^bits.
    pub fn zero(degree: usize, bits: u32, len: usize) -> Self {
        let primes = primes_for(bits);
        Self { degree, len, primes, values: Secret::new(vec![0; primes * len]) }
    }

    /// The values modulo auxiliary prime c, which a caller keeps below that prime.
    pub fn row_mut(&mut self, c: usize) -> &mut [u64] {
        &mut self.values[self.len * c..self.len * (c + 1)]
    }

    /// Adds the product of a matrix of elements, row by row, with a vector of elements.
    pub fn add_product(&mut self, matrix: &Evals, vector: &Evals) {
        let (degree, width) = (self.degree, vector.len);
        assert!(
            matrix.len == self.len / degree * width,
            "the matrix has one row for each element of the sum"
        );
        assert!(
            matrix.primes >= self.primes && vector.primes >= self.primes,
            "the factors hold the sum's primes"
        );
        let mut open = Secret::new(vec![0u128; if width > degree { degree } else { 0 }]);
        for c in 0..self.primes {
            for r in 0..self.len / degree {
                let row = &matrix.row(c)[width * r..width * (r + 1)];
                let out = &mut self.values[self.len * c + degree * r..self.len * c + degree * (r + 1)];
                if width > degree {
                    add_row(&AUX[c], out, &mut open, row, vector.row(c));
                } else {
                    add_one(&AUX[c], out, row, vector.row(c));
                }
            }
        }
    }

    /// Adds, to element r of the base subring, the products of all parts of row r of a matrix with the same
    /// parts of a vector. Both come from of_parts with one degree.
    pub fn add_inner(&mut self, matrix: &Evals, vector: &Evals) {
        let (len, width) = (vector.len, vector.degree / BASE);
        assert!(
            self.degree == BASE && matrix.len == self.len / BASE * len,
            "the matrix has a row for each element"
        );
        assert!(matrix.degree == vector.degree, "the parts of the factors match");
        assert!(
            matrix.primes >= self.primes && vector.primes >= self.primes,
            "the factors hold the sum's primes"
        );
        for c in 0..self.primes {
            for r in 0..self.len / BASE {
                let (x, y) = (&matrix.row(c)[len * r..len * (r + 1)], vector.row(c));
                for run in 0..len / width {
                    let sum =
                        dot(&AUX[c], &x[width * run..width * (run + 1)], &y[width * run..width * (run + 1)]);
                    let at = self.len * c + BASE * r + run % BASE;
                    self.values[at] = AUX[c].add(self.values[at], sum);
                }
            }
        }
    }

    /// Transforms back. With M the product of the primes p_c, row c then holds y_c = x (M/p_c)^-1 mod p_c.
    fn back(&mut self) {
        for c in 0..self.primes {
            let p = AUX[c].prime;
            let whole = self.cofactor(c, p) as u128 * self.degree as u128 % p as u128;
            let scale = (power(whole as u64, p - 2, p) as u128 * power(2, 64, p) as u128 % p as u128) as u64;
            for e in 0..self.len / self.degree {
                let start = self.len * c + self.degree * e;
                let element = &mut self.values[start..start + self.degree];
                AUX[c].backward(element);
                AUX[c].scale(element, scale);
            }
        }
    }

    /// The product of the primes in use but number skip, mod m.
    fn cofactor(&self, skip: usize, m: u64) -> u64 {
        let mut product = 1;
        for c in 0..self.primes {
            if c != skip {
                product = (product as u128 * AUX[c].prime as u128 % m as u128) as u64;
            }
        }
        product
    }

    /// After back, the y_c of coefficient i, with 0 for unused primes, and the k with x = (sum of y_c M/p_c)
    /// - k M. Since |x| <= 3M/8, k is the sum of y_c/p_c rounded, and 124 fractional bits fix it.
    #[inline(always)]
    fn digits(&self, i: usize, reciprocals: &[u64; 3]) -> [u64; 4] {
        let (mut digits, mut sum) = ([0; 4], 1u128 << 123);
        for c in 0..self.primes {
            digits[c] = self.values[self.len * c + i];
            sum = sum.wrapping_add(wide(digits[c], reciprocals[c]));
        }
        digits[3] = (sum >> 124) as u64;
        digits
    }

    /// Writes the coefficients modulo a prime.
    pub fn residues(mut self, prime: Prime, out: &mut [u64]) {
        assert!(out.len() == self.len, "each coefficient has a place");
        self.back();
        let (mut factors, reciprocals) = ([0; 4], reciprocals());
        for c in 0..self.primes {
            factors[c] = prime.grow(self.cofactor(c, prime.value));
        }
        factors[3] = prime.grow(prime.sub(0, self.cofactor(3, prime.value)));
        for i in 0..self.len {
            out[i] = prime.shrink(weighed(&self.digits(i, &reciprocals), &factors));
        }
    }

    /// The coefficients as integers, for sums on two primes.
    pub fn integers(mut self) -> Secret<Vec<i128>> {
        assert!(self.primes == 2, "two words hold the product of the primes");
        self.back();
        let (first, second, reciprocals) = (AUX[0].prime, AUX[1].prime, reciprocals());
        let mut out = Secret::new(vec![0i128; self.len]);
        for i in 0..self.len {
            let digits = self.digits(i, &reciprocals);
            let sum = wide(digits[0], second).wrapping_add(wide(digits[1], first));
            out[i] = sum.wrapping_sub(wide(first, second).wrapping_mul(digits[3] as u128)) as i128;
        }
        out
    }

    /// The coefficients as integers in two's complement, for sums on one prime.
    pub fn words(mut self) -> Secret<Vec<u64>> {
        assert!(self.primes == 1, "one word holds the prime");
        self.back();
        let reciprocals = reciprocals();
        for i in 0..self.len {
            let digits = self.digits(i, &reciprocals);
            self.values[i] = digits[0].wrapping_sub(digits[3].wrapping_mul(AUX[0].prime));
        }
        self.values
    }
}

/// The sum of four digits times their factors.
#[inline(always)]
fn weighed(digits: &[u64; 4], factors: &[u64; 4]) -> i128 {
    let mut sum = 0i128;
    for c in 0..4 {
        sum = sum.wrapping_add(product(digits[c] as i64, factors[c]));
    }
    sum
}

/// floor(2^124/p_c) for each auxiliary prime.
fn reciprocals() -> [u64; 3] {
    let mut reciprocals = [0; 3];
    for c in 0..3 {
        reciprocals[c] = ((1u128 << 124) / AUX[c].prime as u128) as u64;
    }
    reciprocals
}

/// Adds the product of two elements.
fn add_one(aux: &Ntt, out: &mut [u64], x: &[u64], y: &[u64]) {
    let (x, y) = (&x[..out.len()], &y[..out.len()]);
    for i in 0..out.len() {
        out[i] = aux.add(out[i], aux.reduce(wide(x[i], y[i])));
    }
}

/// Adds the products of a row of elements with a vector of elements to one element, reducing after LAZY of
/// them.
fn add_row(aux: &Ntt, out: &mut [u64], open: &mut [u128], row: &[u64], vector: &[u64]) {
    let (degree, columns) = (out.len(), vector.len() / out.len());
    for j in 0..columns {
        let (x, y) = (&row[degree * j..degree * (j + 1)], &vector[degree * j..degree * (j + 1)]);
        for i in 0..degree {
            open[i] = open[i].wrapping_add(wide(x[i], y[i]));
        }
        if (j + 1) % LAZY == 0 || j + 1 == columns {
            for i in 0..degree {
                out[i] = aux.add(out[i], aux.reduce(open[i]));
                open[i] = 0;
            }
        }
    }
}

/// The inner product of two lists of values, over 2^64.
fn dot(aux: &Ntt, x: &[u64], y: &[u64]) -> u64 {
    let (mut sum, mut start) = (0, 0);
    while start < x.len() {
        let end = if x.len() - start > LAZY { start + LAZY } else { x.len() };
        let (a, b, mut open) = (&x[start..end], &y[start..end], 0u128);
        for i in 0..a.len() {
            open = open.wrapping_add(wide(a[i], b[i]));
        }
        sum = aux.add(sum, aux.reduce(open));
        start = end;
    }
    sum
}
