//! Robust decoding of shared vectors, for the coordinator. The rows are public, and the weights are secret.
use crate::share::{blend, every, inner, inverse, lagrange};
use mldsa::ring::{add, mul, sub};
use nilas::list::place_of;

/// The values at zero of the polynomials through the first count rows.
pub fn at_zero(points: &[u32], rows: &[Vec<u32>], count: usize) -> Vec<u32> {
    blend(rows, &lagrange(&points[..count], 0), 0, rows[0].len())
}

/// A weighted sum of a row of any length.
fn fold(row: &[u32], weights: &[u32]) -> u32 {
    let mut total = 0;
    let mut at = 0;
    while at < row.len() {
        let end = if row.len() - at > 1024 { at + 1024 } else { row.len() };
        total = add(total, inner(&row[at..end], &weights[at..end]));
        at = end;
    }
    total
}

fn evaluate(p: &[u32], x: u32) -> u32 {
    let mut y = 0;
    for k in 0..p.len() {
        y = add(mul(y, x), p[p.len() - 1 - k]);
    }
    y
}

/// The first row from place top on whose value in the column is not zero, or the number of rows.
fn pivot_row(rows: &[Vec<u32>], top: usize, column: usize) -> usize {
    let mut found = rows.len();
    for r in top..rows.len() {
        if found == rows.len() && rows[r][column] != 0 {
            found = r;
        }
    }
    found
}

fn scaled(row: &[u32], scale: u32) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.len());
    for k in 0..row.len() {
        out.push(mul(row[k], scale));
    }
    out
}

/// The row less the multiple of the pivot that clears the column.
fn cleared(row: &[u32], pivot: &[u32], column: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.len());
    for k in 0..row.len() {
        out.push(sub(row[k], mul(row[column], pivot[k])));
    }
    out
}

/// Moves row found to place top, scaled to one in the column, and clears the column in all other rows.
fn eliminate(rows: &mut [Vec<u32>], top: usize, found: usize, column: usize) {
    let pivot = scaled(&rows[found], inverse(rows[found][column]));
    rows[found] = rows[top].clone();
    for r in 0..rows.len() {
        rows[r] = cleared(&rows[r], &pivot, column);
    }
    rows[top] = pivot;
}

/// One solution of the linear system whose rows end in the right-hand side, with free unknowns set to zero.
fn solve(mut rows: Vec<Vec<u32>>, unknowns: usize) -> Vec<u32> {
    let mut pivots = Vec::new();
    for column in 0..unknowns {
        let found = pivot_row(&rows, pivots.len(), column);
        if found < rows.len() {
            eliminate(&mut rows, pivots.len(), found, column);
            pivots.push(column);
        }
    }
    let mut solution = vec![0; unknowns];
    for r in 0..pivots.len() {
        solution[pivots[r]] = rows[r][unknowns];
    }
    solution
}

/// The equation Q(x) = y E(x) in the coefficients of Q, of degree e + f, and of E, monic of degree e.
fn equation(x: u32, y: u32, f: usize, e: usize) -> Vec<u32> {
    let mut row = Vec::new();
    row.push(1);
    for k in 0..e + f {
        let power = mul(row[k], x);
        row.push(power);
    }
    for k in 0..e {
        let term = sub(0, mul(y, row[k]));
        row.push(term);
    }
    let last = mul(y, row[e]);
    row.push(last);
    row
}

/// Berlekamp and Welch: a polynomial E, monic of degree e, that vanishes wherever y leaves the polynomial of degree f
/// nearest to it, if at most e places do.
fn locator(x: &[u32], y: &[u32], f: usize, e: usize) -> Vec<u32> {
    let mut rows = Vec::new();
    for j in 0..x.len() {
        rows.push(equation(x[j], y[j], f, e));
    }
    let mut out = solve(rows, 2 * e + f + 1)[e + f + 1..].to_vec();
    out.push(1);
    out
}

/// The values at the first count of the listed places.
fn picked(values: &[u32], places: &[usize], count: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for k in 0..count {
        out.push(values[places[k]]);
    }
    out
}

/// The places that lie on the polynomial of degree f through the first f + 1 of the listed places.
fn on_curve(x: &[u32], y: &[u32], f: usize, through: &[usize]) -> Vec<usize> {
    let base = picked(x, through, f + 1);
    let values = picked(y, through, f + 1);
    let mut found = Vec::new();
    for j in 0..x.len() {
        if inner(&lagrange(&base, x[j]), &values) == y[j] {
            found.push(j);
        }
    }
    found
}

/// The places at which the polynomial p is not zero.
fn off_roots(p: &[u32], x: &[u32]) -> Vec<usize> {
    let mut places = Vec::new();
    for j in 0..x.len() {
        if evaluate(p, x[j]) != 0 {
            places.push(j);
        }
    }
    places
}

/// The places of at least 2f + 1 points on one polynomial of degree f, if there are as many.
fn agreeing(x: &[u32], y: &[u32], f: usize) -> Option<Vec<usize>> {
    if x.len() < 2 * f + 1 {
        return None;
    }
    let mut found = on_curve(x, y, f, &every(x.len()));
    if found.len() < 2 * f + 1 {
        found = on_curve(x, y, f, &off_roots(&locator(x, y, f, (x.len() - f - 1) / 2), x));
    }
    if found.len() > 2 * f { Some(found) } else { None }
}

/// The listed rows whose weighted sums agree.
fn sift(
    points: &[u32],
    rows: &[Vec<u32>],
    f: usize,
    weights: &[u32],
    listed: &[usize],
) -> Option<Vec<usize>> {
    let mut sums = Vec::new();
    for k in 0..listed.len() {
        sums.push(fold(&rows[listed[k]], weights));
    }
    let found = agreeing(&picked(points, listed, listed.len()), &sums, f)?;
    let mut kept = Vec::new();
    for k in 0..found.len() {
        kept.push(listed[found[k]]);
    }
    Some(kept)
}

/// The points at places that are not kept.
fn left_out(points: &[u32], kept: &[usize]) -> Vec<u8> {
    let mut marks = vec![false; points.len()];
    for k in 0..kept.len() {
        marks[kept[k]] = true;
    }
    let mut out = Vec::new();
    for j in 0..points.len() {
        if !marks[j] {
            out.push(points[j] as u8);
        }
    }
    out
}

/// The rows at the first count of the listed places.
fn picked_rows(rows: &[Vec<u32>], places: &[usize], count: usize) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    for k in 0..count {
        out.push(rows[places[k]].clone());
    }
    out
}

/// The shared vector, and the senders whose rows were false. weights holds two secret weights for each coordinate.
/// A false row passes both sums with chance 1/q^2, and the vector may then be false.
pub fn robust(points: &[u32], rows: &[Vec<u32>], f: usize, weights: &[u32]) -> Option<(Vec<u32>, Vec<u8>)> {
    let len = weights.len() / 2;
    let once = sift(points, rows, f, &weights[..len], &every(points.len()))?;
    let kept = sift(points, rows, f, &weights[len..], &once)?;
    let values = at_zero(&picked(points, &kept, f + 1), &picked_rows(rows, &kept, f + 1), f + 1);
    Some((values, left_out(points, &kept)))
}

/// The places of the senders that are not named.
fn unnamed(points: &[u32], named: &[u8]) -> Vec<usize> {
    let mut places = Vec::new();
    for j in 0..points.len() {
        if place_of(named, points[j] as u8).is_none() {
            places.push(j);
        }
    }
    places
}

/// Whether the row holds the values at x of the polynomials through the rows at the base.
fn on_base(base: &[u32], rows: &[Vec<u32>], x: u32, row: &[u32]) -> bool {
    *blend(rows, &lagrange(base, x), 0, row.len()) == *row
}

/// Whether 2f + 1 or more senders are not named, and their rows lie, place by place, on polynomials of degree f with
/// these values at zero. Beside at most f false rows the values are then true, whatever weights gave them.
pub fn exact(points: &[u32], rows: &[Vec<u32>], f: usize, named: &[u8], values: &[u32]) -> bool {
    let kept = unnamed(points, named);
    if kept.len() < 2 * f + 1 {
        return false;
    }
    let base = picked(points, &kept, f + 1);
    let first = picked_rows(rows, &kept, f + 1);
    let mut good = on_base(&base, &first, 0, values);
    for k in f + 1..kept.len() {
        let j = kept[k];
        if !on_base(&base, &first, points[j], &rows[j]) {
            good = false;
        }
    }
    good
}
