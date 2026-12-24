//! Products of ring elements inside the multiparty computation (specs/graupel-keygen.md section 4, step 4).
//!
//! The engine's prime P splits X^256 + 1 and the fifth roots of unity. So an element of the small ring R2, given by
//! its 60 components of 256 coefficients, becomes 256 slots, and one of the main ring R1 becomes 1,024 slots. Each
//! slot holds a polynomial of degree below 60 in Z modulo the 77th cyclotomic polynomial, where zeta_7 = Z^11 and
//! zeta_11 = Z^7. Two such polynomials multiply by their values at 119 powers of a root of unity of order 120: the
//! values multiply one by one, and the product of degree at most 118 comes back by interpolation and reduction.
//! All maps here are public and linear, so each party applies them to its shares alone; only the products need the
//! engine.
use moulin_core::field::{Fp, P};
use moulin_mpc::maps::Map;
use moulin_mpc::program::{Factor, Input, Program, Wires};

/// The coefficients of a component.
pub const ROW: usize = 256;
/// The components of R2.
pub const UNITS: usize = 60;
/// The points at which factors meet.
pub const POINTS: usize = 119;
/// The parts of R1 over R2, one for each root of unity of order 5 but 1.
pub const PARTS: usize = 4;

/// The powers 3^b for b below 6.
const THREES: [usize; 6] = [1, 3, 9, 27, 81, 243];

/// The exponent of Z for unit component 10 b + c, which multiplies zeta_7^(3^b) zeta_11^(2^c).
fn unit_exponent(j: usize) -> usize {
    (11 * THREES[j / 10] + 7 * (1usize << (j % 10))) % 77
}

/// The least generator of the multiplicative group mod P, whose order is 2^17 3 5 q.
const GENERATOR: i64 = 7;

/// A root of unity of order n, for n that divides P - 1.
fn root(n: u64) -> Fp {
    Fp::from_i64(GENERATOR).pow((P - 1) / n)
}

/// The coefficients of the 77th cyclotomic polynomial, lowest first: (Z^77 - 1)(Z - 1) / ((Z^7 - 1)(Z^11 - 1)).
#[rustfmt::skip]
const CYCLOTOMIC: [i64; UNITS + 1] = [
    1, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0,
    1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1,
    1, 0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1,
];

/// Takes c Z^at times the cyclotomic polynomial from x.
fn take_multiple(x: &mut [Fp], at: usize, c: Fp) {
    for f in 0..UNITS + 1 {
        x[at + f] = x[at + f] - c * Fp::from_i64(CYCLOTOMIC[f]);
    }
}

/// The coefficients of Z^e modulo the cyclotomic polynomial, in the power basis of degree below 60, for e below 119.
fn reduced_power(e: usize) -> Vec<Fp> {
    let mut x = vec![Fp::ZERO; POINTS];
    x[e] = Fp::ONE;
    for high_first in 0..POINTS - UNITS {
        let d = POINTS - 1 - high_first;
        let c = x[d];
        take_multiple(&mut x, d - UNITS, c);
    }
    x.truncate(UNITS);
    x
}

/// The matrix whose column j holds the reduced power of exponent j of the list.
fn reduced_powers(exponents: &[usize]) -> Vec<Vec<Fp>> {
    let mut out = vec![vec![Fp::ZERO; exponents.len()]; UNITS];
    for j in 0..exponents.len() {
        let column = reduced_power(exponents[j]);
        for d in 0..UNITS {
            out[d][j] = column[d];
        }
    }
    out
}

/// The first row from row col on whose entry in column col is not 0, or the count of rows.
fn pivot(a: &[Vec<Fp>], col: usize) -> usize {
    let mut r = col;
    while r < a.len() && a[r][col] == Fp::ZERO {
        r += 1;
    }
    r
}

fn scale_row(a: &mut [Vec<Fp>], r: usize, f: Fp) {
    for j in 0..a.len() {
        a[r][j] = a[r][j] * f;
    }
}

/// Takes f times row from from row r.
fn take_row(a: &mut [Vec<Fp>], r: usize, f: Fp, from: usize) {
    for j in 0..a.len() {
        a[r][j] = a[r][j] - f * a[from][j];
    }
}

/// Clears column col in all rows but its own.
fn clear(a: &mut [Vec<Fp>], b: &mut [Vec<Fp>], col: usize) {
    for r in 0..a.len() {
        let f = a[r][col];
        if r != col {
            take_row(a, r, f, col);
            take_row(b, r, f, col);
        }
    }
}

/// The inverse of an invertible square matrix over F_P, by Gauss-Jordan elimination.
fn inverse(mut a: Vec<Vec<Fp>>) -> Vec<Vec<Fp>> {
    let n = a.len();
    let mut b = vec![vec![Fp::ZERO; n]; n];
    for i in 0..n {
        b[i][i] = Fp::ONE;
    }
    for col in 0..n {
        let r = pivot(&a, col);
        assert!(r < n, "an invertible matrix");
        a.swap(col, r);
        b.swap(col, r);
        let f = a[col][col].inv();
        scale_row(&mut a, col, f);
        scale_row(&mut b, col, f);
        clear(&mut a, &mut b, col);
    }
    b
}

/// Row i of a times column j of b.
fn entry(a: &[Vec<Fp>], b: &[Vec<Fp>], i: usize, j: usize) -> Fp {
    let mut sum = Fp::ZERO;
    for l in 0..b.len() {
        sum = sum + a[i][l] * b[l][j];
    }
    sum
}

fn product(a: &[Vec<Fp>], b: &[Vec<Fp>]) -> Vec<Vec<Fp>> {
    let mut out = Vec::with_capacity(a.len());
    for i in 0..a.len() {
        let mut row = Vec::with_capacity(b[0].len());
        for j in 0..b[0].len() {
            row.push(entry(a, b, i, j));
        }
        out.push(row);
    }
    out
}

/// The powers z^d for d below degrees, at the points z = w^k.
fn vandermonde(w: Fp, degrees: usize) -> Vec<Vec<Fp>> {
    let mut out = Vec::with_capacity(POINTS);
    for k in 0..POINTS {
        let (z, mut row) = (w.pow(k as u64), Vec::with_capacity(degrees));
        for d in 0..degrees {
            row.push(z.pow(d as u64));
        }
        out.push(row);
    }
    out
}

/// The basis zeta_5^(2^a) at the roots zeta_5 = w^(2^r).
fn fifth_roots(w: Fp) -> Vec<Vec<Fp>> {
    let mut out = Vec::with_capacity(PARTS);
    for r in 0..PARTS {
        let mut row = Vec::with_capacity(PARTS);
        for a in 0..PARTS {
            row.push(w.pow((1u64 << (r + a)) % 5));
        }
        out.push(row);
    }
    out
}

/// The matrices of the maps.
pub struct Maps {
    /// From the unit components of a slot to its values at the points: 119 rows of 60.
    pub to_points: Vec<Vec<Fp>>,
    /// From the values of a product at the points back to its unit components: 60 rows of 119.
    pub from_points: Vec<Vec<Fp>>,
    /// From the four parts of R1 (in the basis zeta_5^(2^a)) to the values at the four roots.
    pub to_parts: Vec<Vec<Fp>>,
    /// And back.
    pub from_parts: Vec<Vec<Fp>>,
}

/// Forms the matrices.
pub fn maps() -> Maps {
    let (mut units, mut all) = (Vec::with_capacity(UNITS), Vec::with_capacity(POINTS));
    for j in 0..UNITS {
        units.push(unit_exponent(j));
    }
    for e in 0..POINTS {
        all.push(e);
    }
    // Column j of the first matrix is unit component j written in powers of Z.
    let (power, reduce, w) = (reduced_powers(&units), reduced_powers(&all), root(120));
    let to_points = product(&vandermonde(w, UNITS), &power);
    let from_points = product(&product(&inverse(power), &reduce), &inverse(vandermonde(w, POINTS)));
    let to_parts = fifth_roots(root(5));
    let from_parts = inverse(to_parts.clone());
    Maps { to_points, from_points, to_parts, from_parts }
}

/// The sum over j of factors[j] times inputs[j], lane by lane.
fn weighted(program: &mut Program, inputs: &[Wires], factors: &[Fp]) -> Wires {
    let mut lanes = Vec::with_capacity(inputs.len());
    for j in 0..inputs.len() {
        lanes.push(Input { wires: inputs[j], factor: Factor::number(factors[j]) });
    }
    program.lanes(&lanes)
}

/// The same for each row of a matrix.
fn each_weighted(program: &mut Program, inputs: &[Wires], matrix: &[Vec<Fp>]) -> Vec<Wires> {
    let mut out = Vec::with_capacity(matrix.len());
    for k in 0..matrix.len() {
        out.push(weighted(program, inputs, &matrix[k]));
    }
    out
}

/// The runs of a vector, each of this length.
pub fn runs(x: Wires, length: usize) -> Vec<Wires> {
    let mut out = Vec::with_capacity(x.len() / length);
    for k in 0..x.len() / length {
        out.push(x.slice(length * k, length * (k + 1)));
    }
    out
}

/// Run number j of each vector.
fn across(x: &[Wires], length: usize, j: usize) -> Vec<Wires> {
    let mut out = Vec::with_capacity(x.len());
    for r in 0..x.len() {
        out.push(x[r].slice(length * j, length * (j + 1)));
    }
    out
}

/// The values of an element of R2 (60 components of 256 coefficients) at the points: 119 vectors of 256 slots.
pub fn points_small(program: &mut Program, maps: &Maps, x: Wires) -> Vec<Wires> {
    let slots = program.map(x, Map::Ntt);
    each_weighted(program, &runs(slots, ROW), &maps.to_points)
}

/// An element of R2 from the values of its slots at the points.
pub fn from_points_small(program: &mut Program, maps: &Maps, values: &[Wires]) -> Wires {
    let units = each_weighted(program, values, &maps.from_points);
    let slots = program.concat(&units);
    program.map(slots, Map::InverseNtt)
}

/// The values of an element of R1 (240 components of 256 coefficients) at the points: 119 vectors of 1,024 slots,
/// part after part.
pub fn points_main(program: &mut Program, maps: &Maps, x: Wires) -> Vec<Wires> {
    let slots = program.map(x, Map::Ntt);
    let at_roots = each_weighted(program, &runs(slots, ROW * UNITS), &maps.to_parts);
    let mut units = Vec::with_capacity(UNITS);
    for j in 0..UNITS {
        units.push(program.concat(&across(&at_roots, ROW, j)));
    }
    each_weighted(program, &units, &maps.to_points)
}

/// An element of R1 from the values of its slots at the points.
pub fn from_points_main(program: &mut Program, maps: &Maps, values: &[Wires]) -> Wires {
    let units = each_weighted(program, values, &maps.from_points);
    let mut at_roots = Vec::with_capacity(PARTS);
    for r in 0..PARTS {
        at_roots.push(program.concat(&across(&units, ROW, r)));
    }
    let parts = each_weighted(program, &at_roots, &maps.from_parts);
    let slots = program.concat(&parts);
    program.map(slots, Map::InverseNtt)
}

#[cfg(test)]
mod tests;
