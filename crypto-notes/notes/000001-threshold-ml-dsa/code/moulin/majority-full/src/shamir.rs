//! Shamir shares at the indices of the parties, in both fields: Lagrange weights, the test Fit, and the
//! values G(j) by which OpenLong opens a long vector (section 2 of specs/moulin-majority.md). Parties and weights
//! are public. `Fit::read` neither branches nor selects on a comparison, and its rows must be ones that the
//! coordinator holds.
use crate::field::Scalar;
use crate::secret::Secret;

/// The indices of these parties as elements of a field.
pub fn numbers<F: Scalar>(parties: &[u8]) -> Vec<F> {
    let mut out = Vec::with_capacity(parties.len());
    for i in 0..parties.len() {
        out.push(F::small(parties[i] as i64));
    }
    out
}

/// The Lagrange weight at x of the point a among these distinct points.
fn weight<F: Scalar>(points: &[F], a: F, x: F) -> F {
    let (mut above, mut below) = (F::ONE, F::ONE);
    for k in 0..points.len() {
        let b = points[k];
        if b != a {
            above = above * (x - b);
            below = below * (a - b);
        }
    }
    above * below.inv()
}

/// The Lagrange weights at x for these distinct points.
pub fn lagrange<F: Scalar>(points: &[F], x: F) -> Vec<F> {
    let mut out = Vec::with_capacity(points.len());
    for k in 0..points.len() {
        out.push(weight(points, points[k], x));
    }
    out
}

/// The powers x^0 to x^(count - 1).
pub fn powers<F: Scalar>(x: F, count: usize) -> Vec<F> {
    let (mut out, mut power) = (Vec::with_capacity(count), F::ONE);
    for _ in 0..count {
        out.push(power);
        power = power * x;
    }
    out
}

/// The sum of the first values of a column under a list of weights. A list that is shorter than the column
/// weighs only the column's first values.
fn weigh<F: Scalar>(weights: &[F], column: &[F]) -> F {
    let count = if weights.len() < column.len() { weights.len() } else { column.len() };
    F::dot(&weights[..count], &column[..count])
}

/// For each column g of these rows, each row `length` values long, and each list r of weights, writes the sum
/// of the column's values under the list at `out[across * g + down * r]` if that place lies in `out`. A list
/// that is shorter than a column weighs its first rows.
pub fn mix<F: Scalar>(
    rows: &[F],
    length: usize,
    weights: &[Vec<F>],
    out: &mut [F],
    [across, down]: [usize; 2],
) {
    const BLOCK: usize = 64;
    let count = if length == 0 { 0 } else { rows.len() / length };
    let mut columns = Secret::new(vec![F::ZERO; BLOCK * count]);
    let mut first = 0;
    while first < length {
        let last = if length - first < BLOCK { length } else { first + BLOCK };
        gather(rows, length, first, last, &mut columns);
        for g in first..last {
            let column = &columns[count * (g - first)..count * (g - first + 1)];
            for r in 0..weights.len() {
                let at = across * g + down * r;
                if at < out.len() {
                    out[at] = weigh(&weights[r], column);
                }
            }
        }
        first = last;
    }
}

/// Lays the columns `first` to `last` of these rows one after another in `columns`.
fn gather<F: Scalar>(rows: &[F], length: usize, first: usize, last: usize, columns: &mut [F]) {
    let count = rows.len() / length;
    for i in 0..count {
        for g in first..last {
            columns[count * (g - first) + i] = rows[length * i + g];
        }
    }
}

/// The test Fit: lists of shares, one row for each party, lie on polynomials of degree at most f, column by
/// column. The first f + 1 rows fix each polynomial, and all other rows must meet it.
pub struct Fit<F> {
    parties: usize,
    /// The weights that give what a column opens, then those that give the value at each party past the first
    /// f + 1.
    weights: Vec<Vec<F>>,
    opens: usize,
}

impl<F: Scalar> Fit<F> {
    fn new(parties: &[u8], degree: usize, mut weights: Vec<Vec<F>>) -> Self {
        let (points, opens) = (numbers(parties), weights.len());
        let base = &points[..degree + 1];
        for k in degree + 1..points.len() {
            weights.push(lagrange(base, points[k]));
        }
        Self { parties: parties.len(), weights, opens }
    }

    /// A column opens the value at 0 of its polynomial.
    pub fn at_zero(parties: &[u8], degree: usize) -> Self {
        let mut weights = Vec::with_capacity(1);
        weights.push(lagrange(&numbers(&parties[..degree + 1]), F::ZERO));
        Self::new(parties, degree, weights)
    }

    /// A column opens the f + 1 coefficients of its polynomial, the constant first.
    pub fn coefficients(parties: &[u8], degree: usize) -> Self {
        let base: Vec<F> = numbers(&parties[..degree + 1]);
        let all = product(&base);
        let mut weights = Vec::with_capacity(degree + 1);
        for _ in 0..degree + 1 {
            weights.push(Vec::with_capacity(base.len()));
        }
        for k in 0..base.len() {
            let a = base[k];
            let (mut below, mut quotient) = (F::ONE, F::ZERO);
            for m in 0..base.len() {
                if base[m] != a {
                    below = below * (a - base[m]);
                }
            }
            let over = below.inv();
            // The quotient of the product by Y - a vanishes at the other points. Its coefficients come top
            // first.
            let mut c = degree + 1;
            while c > 0 {
                c -= 1;
                quotient = all[c + 1] + a * quotient;
                weights[c].push(quotient * over);
            }
        }
        Self::new(parties, degree, weights)
    }

    /// What the columns open, in order, and the first column that does not fit, if any.
    pub fn read(&self, rows: &[F]) -> (Vec<F>, Option<usize>) {
        let (length, base, all) =
            (rows.len() / self.parties, self.parties + self.opens - self.weights.len(), self.weights.len());
        assert_eq!(rows.len(), length * self.parties, "each party has one row, and all have one length");
        let mut mixed = Secret::new(vec![F::ZERO; length * all]);
        mix(&rows[..length * base], length, &self.weights, &mut mixed, [all, 1]);
        // first counts the columns before one differs, so that no branch or selection depends on the values.
        // A compiler may turn a selection into a load that the processor can skip.
        let (mut opened, mut first, mut differs) = (Vec::with_capacity(length * self.opens), 0usize, false);
        for g in 0..length {
            for r in 0..all {
                let x = mixed[all * g + r];
                if r < self.opens {
                    opened.push(x);
                } else {
                    differs |= x != rows[length * (base + r - self.opens) + g];
                }
            }
            first = first.wrapping_add(!differs as usize);
        }
        (opened, if opened!(first < length) { Some(first) } else { None })
    }

    /// What the columns open, if all fit.
    pub fn open(&self, rows: &[F]) -> Option<Vec<F>> {
        let (opened, misfit) = self.read(rows);
        if misfit.is_none() { Some(opened) } else { None }
    }
}

/// The product of Y - b over these points, the low coefficient first.
fn product<F: Scalar>(points: &[F]) -> Vec<F> {
    let mut all = Vec::with_capacity(points.len() + 1);
    all.push(F::ONE);
    for k in 0..points.len() {
        // Multiply by Y, then subtract b times the old polynomial.
        let top = all.len();
        all.push(all[top - 1]);
        let mut c = top - 1;
        while c > 0 {
            all[c] = all[c - 1] - points[k] * all[c];
            c -= 1;
        }
        all[0] = F::ZERO - points[k] * all[0];
    }
    all
}

/// The number of groups of f + 1 values that a vector of this length fills.
pub fn groups(count: usize, degree: usize) -> usize {
    let size = degree + 1;
    count / size + if count % size == 0 { 0 } else { 1 }
}

/// The values G(j) of OpenLong for a vector, one row for each party. The values of each group are the
/// coefficients of a polynomial G, the constant first, and a party's row holds G at its index. Zeros fill the
/// last group.
pub fn symbols<F: Scalar>(values: &[F], parties: &[u8], degree: usize) -> Secret<Vec<F>> {
    let (size, length) = (degree + 1, groups(values.len(), degree));
    let mut rows = Secret::new(Vec::with_capacity(parties.len() * length));
    for j in 0..parties.len() {
        let powers = powers(F::small(parties[j] as i64), size);
        for g in 0..length {
            let last = if values.len() - size * g < size { values.len() } else { size * g + size };
            rows.push(weigh(&values[size * g..last], &powers));
        }
    }
    rows
}
