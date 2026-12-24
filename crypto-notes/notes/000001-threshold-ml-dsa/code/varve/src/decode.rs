//! Decoding of public points. A result counts only if enough senders lie exactly on one polynomial in every
//! column, so the search for false senders bears on progress alone. Values are read through `open::Points`.
//! ```
//! let _ = varve::decode::agree;
//! ```
//! ```compile_fail
//! let _ = varve::decode::value_at;
//! ```
use crate::field::{P, add, combine, inverse, mul, sub, weights};
use crate::setup::place;

const BLOCK: usize = 4096;
/// The most senders through which a polynomial is read, since a longer sum can wrap.
pub(crate) const MOST: usize = 387;

fn points(xs: &[u16], which: &[usize]) -> Vec<u16> {
    let mut out = Vec::with_capacity(which.len());
    for i in 0..which.len() {
        out.push(xs[which[i]]);
    }
    out
}

/// A column from .. from + len in which an active sender lies off the polynomial through the first degree + 1.
fn misfit(
    degree: usize,
    xs: &[u16],
    rows: &[Vec<u16>],
    active: &[usize],
    from: usize,
    len: usize,
) -> Option<usize> {
    let base = &active[..degree + 1];
    let base_xs = points(xs, base);
    let mut found = None;
    for s in degree + 1..active.len() {
        if found.is_none() {
            let expected = combine(&weights(&base_xs, xs[active[s]]), rows, base, from, len);
            found = first_difference(&expected, &rows[active[s]][from..]);
        }
    }
    match found {
        Some(c) => Some(from + c),
        None => None,
    }
}

fn first_difference(a: &[u16], b: &[u16]) -> Option<usize> {
    for i in 0..a.len() {
        if a[i] != b[i] {
            return Some(i);
        }
    }
    None
}

/// The first row from the given one on with a nonzero entry in this column.
fn pivot(m: &[Vec<u16>], row: usize, column: usize) -> Option<usize> {
    for i in row..m.len() {
        if m[i][column] != 0 {
            return Some(i);
        }
    }
    None
}

/// Multiplies a row by a factor, from this column on.
fn scale(row: &mut [u16], factor: u16, column: usize) {
    for c in column..row.len() {
        row[c] = mul(row[c], factor);
    }
}

/// Subtracts a multiple of another row, from this column on.
fn subtract(row: &mut [u16], factor: u16, by: &[u16], column: usize) {
    for c in column..by.len() {
        row[c] = sub(row[c], mul(factor, by[c]));
    }
}

/// Clears a column in all rows but one, of which by is a copy and whose entry there is 1.
fn clear(m: &mut [Vec<u16>], row: usize, by: &[u16], column: usize) {
    for i in 0..m.len() {
        if i != row {
            let factor = m[i][column];
            subtract(&mut m[i], factor, by, column);
        }
    }
}

/// One solution of a linear system, given as rows of coefficients with the right side last. If the system has
/// none, the result is arbitrary.
fn solve(mut m: Vec<Vec<u16>>, unknowns: usize) -> Vec<u16> {
    let mut pivots = Vec::new();
    for column in 0..unknowns {
        let row = pivots.len();
        if let Some(found) = pivot(&m, row, column) {
            m.swap(row, found);
            let factor = inverse(m[row][column]);
            scale(&mut m[row], factor, column);
            let by = m[row].clone();
            clear(&mut m, row, &by, column);
            pivots.push(column);
        }
    }
    let mut solution = vec![0; unknowns];
    for row in 0..pivots.len() {
        solution[pivots[row]] = m[row][unknowns];
    }
    solution
}

/// The row of Q(x) - y E(x) = 0 for one sender, where E is monic of degree e and Q has degree + e + 1 coefficients.
fn equation(degree: usize, e: usize, x: u16, y: u16) -> Vec<u16> {
    let mut row = Vec::with_capacity(degree + 2 * e + 2);
    let mut power = 1;
    for _ in 0..degree + e + 1 {
        row.push(power);
        power = mul(power, x);
    }
    for k in 0..e {
        row.push(sub(0, mul(y, row[k])));
    }
    row.push(mul(y, row[e]));
    row
}

/// E(x), where the solution ends in the lower coefficients of E.
fn locator(degree: usize, e: usize, solution: &[u16], x: u16) -> u16 {
    let mut value = 1;
    for k in 0..e {
        value = add(mul(value, x), solution[degree + 2 * e - k]);
    }
    value
}

/// The first degree + 1 active senders at which the E of Berlekamp-Welch does not vanish in one column. They lie
/// on Q / E, and a monic E of degree e vanishes at e senders at most.
fn trusted(degree: usize, xs: &[u16], rows: &[Vec<u16>], active: &[usize], column: usize) -> Vec<usize> {
    let e = (active.len() - degree - 1) / 2;
    let mut system = Vec::with_capacity(active.len());
    for i in 0..active.len() {
        system.push(equation(degree, e, xs[active[i]], rows[active[i]][column]));
    }
    let solution = solve(system, degree + 2 * e + 1);
    let mut base = Vec::new();
    for i in 0..active.len() {
        if locator(degree, e, &solution, xs[active[i]]) != 0 && base.len() <= degree {
            base.push(active[i]);
        }
    }
    base
}

/// The active senders that lie on the polynomial that Berlekamp-Welch finds in one column, if some do not.
fn survivors(
    degree: usize,
    xs: &[u16],
    rows: &[Vec<u16>],
    active: &[usize],
    column: usize,
) -> Option<Vec<usize>> {
    let base = trusted(degree, xs, rows, active, column);
    let base_xs = points(xs, &base);
    let mut kept = Vec::new();
    for i in 0..active.len() {
        let expected = combine(&weights(&base_xs, xs[active[i]]), rows, &base, column, 1);
        if expected[0] == rows[active[i]][column] {
            kept.push(active[i]);
        }
    }
    if kept.len() < active.len() { Some(kept) } else { None }
}

/// Whether all values lie below P.
fn reduced(values: &[u16]) -> bool {
    let mut largest = 0;
    for i in 0..values.len() {
        largest = largest.max(values[i]);
    }
    (largest as u32) < P
}

/// Whether no point stands twice.
fn distinct(xs: &[u16]) -> bool {
    let mut all = true;
    for i in 0..xs.len() {
        all = all && place(&xs[..i], xs[i]).is_none();
    }
    all
}

/// Whether each row has len values or more, all below P.
fn full(rows: &[Vec<u16>], len: usize) -> bool {
    let mut all = true;
    for i in 0..rows.len() {
        all = all && rows[i].len() >= len && reduced(&rows[i]);
    }
    all
}

/// The places of at least need senders whose rows lie, in each of len columns, on one polynomial of at most this
/// degree. It gives None unless the degree is below need and 387, and xs holds distinct points, each with a row of len
/// values or more, all below P. So a caller drops rows of another form first.
pub fn agree(degree: usize, need: usize, xs: &[u16], rows: &[Vec<u16>], len: usize) -> Option<Vec<usize>> {
    if need <= degree || degree >= MOST || rows.len() != xs.len() {
        return None;
    }
    if !reduced(xs) || !distinct(xs) || !full(rows, len) {
        return None;
    }
    let mut active = crate::field::first(xs.len());
    let mut from = 0;
    while active.len() >= need && from < len {
        let n = if len - from < BLOCK { len - from } else { BLOCK };
        match misfit(degree, xs, rows, &active, from, n) {
            None => from += n,
            Some(column) => active = survivors(degree, xs, rows, &active, column)?,
        }
    }
    if active.len() >= need { Some(active) } else { None }
}

/// The values at one point of the polynomials through the first degree + 1 of the senders that agree.
pub(crate) fn value_at(
    degree: usize,
    xs: &[u16],
    rows: &[Vec<u16>],
    agreed: &[usize],
    len: usize,
    at: u16,
) -> Vec<u16> {
    let base = &agreed[..degree + 1];
    combine(&weights(&points(xs, base), at), rows, base, 0, len)
}

#[cfg(test)]
mod tests {
    /// The decoder ends since each call of survivors drops a sender or refuses.
    #[test]
    fn a_column_with_no_misfit_has_no_survivors() {
        let survivors = |last| {
            super::survivors(1, &[1, 2, 3, 4], &[vec![0], vec![0], vec![0], vec![last]], &[0, 1, 2, 3], 0)
        };
        assert_eq!((survivors(0), survivors(1)), (None, Some(vec![0, 1, 2])));
    }
}
