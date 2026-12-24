//! The polynomial IOP for linear and parallel polynomial constraints (LPPC) of SmallWood, with global constraints
//! that may also hold products of two entries in one column, as the aggregated constraints of its standalone
//! paper allow [ePrint 2025/1085, section 5.1].
//!
//! The witness is a matrix of rows of s entries. Row i is the polynomial P_i of degree s + lp - 1 that takes the
//! row's entries on the points Omega = {1, ..., s} and random values on lp more points. Two kinds of constraints:
//! - parallel: a polynomial f of the entries holds in every column: a digit in [-4, 4], a bit, or a * (1 - b) = 0;
//! - global: a sum over all entries of coefficients times entries, and of coefficients times products of two
//!   entries in one column, equals a target.
//!
//! For rho independent random combinations, the prover sends Q1 = M1 + (sum of gamma_j f_j(P)) / V_Omega, whose
//! division is exact only if every parallel constraint holds, and Q2 with Q2(X) X + c = M2 + G(X), where G sums the
//! weighted global constraints as polynomials, whose sum over Omega is the weighted sum of targets only if every
//! global constraint holds. The masks M1 and M2 are committed with the witness and hide both.

use crate::field::Fp;
use crate::poly::{Interp, dot, eval, from_roots, intt, ntt};
use zeroize::Zeroizing;

/// A constraint that holds in every column of its rows.
#[derive(Clone, Copy, Debug)]
pub enum Parallel {
    /// Every entry of the row is a balanced digit in base 9: x (x^2 - 1)(x^2 - 4)(x^2 - 9)(x^2 - 16) = 0.
    Digit(usize),
    /// Every entry of the row is 0 or 1.
    Bit(usize),
    /// For rows a and b, a (1 - b) = 0 in every column.
    Off(usize, usize),
}

/// One global constraint: the sum of lin coefficient times entry, plus quad coefficient times the product of two
/// entries in one column, equals target.
#[derive(Clone, Debug, Default)]
pub struct Global {
    /// (row, column, coefficient).
    pub lin: Vec<(usize, usize, Fp)>,
    /// (row a, row b, column, coefficient).
    pub quad: Vec<(usize, usize, usize, Fp)>,
    /// The right side.
    pub target: Fp,
}

/// For one repetition, the weight of each row per column, and of each pair of rows per column.
pub type Weights = (Vec<Vec<Fp>>, Vec<Vec<Fp>>);

/// A system of constraints on a witness of rows of s entries.
pub struct System {
    /// Entries in a row.
    pub s: usize,
    /// Rows.
    pub rows: usize,
    /// Parallel constraints.
    pub parallel: Vec<Parallel>,
    /// Global constraints.
    pub global: Vec<Global>,
    /// The pairs of rows that appear in products.
    pub pairs: Vec<(usize, usize)>,
}

/// The degree of a balanced digit's polynomial, the largest degree of a parallel constraint.
pub const DEGREE: usize = 9;

/// x (x^2 - 1)(x^2 - 4)(x^2 - 9)(x^2 - 16).
#[inline]
pub fn digit_poly(x: Fp) -> Fp {
    let x2 = x * x;
    x * (x2 - Fp::new(1)) * (x2 - Fp::new(4)) * (x2 - Fp::new(9)) * (x2 - Fp::new(16))
}

/// The first place of the pair (a, b) in the list, or the list's length.
fn place_of(pairs: &[(usize, usize)], a: usize, b: usize) -> usize {
    let mut i = 0;
    while i < pairs.len() && (pairs[i].0 != a || pairs[i].1 != b) {
        i += 1;
    }
    i
}

/// Appends the pairs of rows of these products that the list lacks.
fn add_pairs(pairs: &mut Vec<(usize, usize)>, quad: &[(usize, usize, usize, Fp)]) {
    for t in 0..quad.len() {
        let term = quad[t];
        if place_of(pairs, term.0, term.1) == pairs.len() {
            pairs.push((term.0, term.1));
        }
    }
}

/// Adds w times each linear term to the weight of its place.
fn add_lin(lin: &mut [Vec<Fp>], terms: &[(usize, usize, Fp)], w: Fp) {
    for t in 0..terms.len() {
        let term = terms[t];
        lin[term.0][term.1] += w * term.2;
    }
}

/// Adds w times each product's coefficient to the weight of its pair and column.
fn add_quad(quad: &mut [Vec<Fp>], pairs: &[(usize, usize)], terms: &[(usize, usize, usize, Fp)], w: Fp) {
    for t in 0..terms.len() {
        let term = terms[t];
        quad[place_of(pairs, term.0, term.1)][term.2] += w * term.3;
    }
}

impl System {
    /// A system, with its pairs of rows collected.
    pub fn new(s: usize, rows: usize, parallel: Vec<Parallel>, global: Vec<Global>) -> System {
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for j in 0..global.len() {
            add_pairs(&mut pairs, &global[j].quad);
        }
        System { s, rows, parallel, global, pairs }
    }

    /// The value of parallel constraint c on the values of the rows at one point.
    fn parallel_at(&self, c: Parallel, p: &[Fp]) -> Fp {
        match c {
            Parallel::Digit(r) => digit_poly(p[r]),
            Parallel::Bit(r) => p[r] * (p[r] - Fp::ONE),
            Parallel::Off(a, b) => p[a] * (Fp::ONE - p[b]),
        }
    }

    /// The combined weights of repetition k: for each row its coefficient per column, and for each pair its
    /// coefficient per column, from the challenges of the global constraints.
    pub fn weights(&self, gamma: &[Fp]) -> Weights {
        let m1 = self.parallel.len();
        let mut lin = vec![vec![Fp::ZERO; self.s]; self.rows];
        let mut quad = vec![vec![Fp::ZERO; self.s]; self.pairs.len()];
        for j in 0..self.global.len() {
            add_lin(&mut lin, &self.global[j].lin, gamma[m1 + j]);
            add_quad(&mut quad, &self.pairs, &self.global[j].quad, gamma[m1 + j]);
        }
        (lin, quad)
    }

    /// The weighted sum of targets of repetition k.
    pub fn target(&self, gamma: &[Fp]) -> Fp {
        let m1 = self.parallel.len();
        let mut t = Fp::ZERO;
        for j in 0..self.global.len() {
            t += gamma[m1 + j] * self.global[j].target;
        }
        t
    }

    /// The combination of the parallel constraints on the values of the rows at one point.
    fn parallel_sum(&self, gamma: &[Fp], p: &[Fp]) -> Fp {
        let mut f = Fp::ZERO;
        for j in 0..self.parallel.len() {
            f += gamma[j] * self.parallel_at(self.parallel[j], p);
        }
        f
    }

    /// The combination of the global constraints at one point, from their weights, the values lw there of the basis
    /// polynomials of Omega, and the values of the rows.
    fn global_sum(&self, lin: &[Vec<Fp>], quad: &[Vec<Fp>], lw: &[Fp], p: &[Fp]) -> Fp {
        let mut gl = Fp::ZERO;
        for r in 0..self.rows {
            gl += dot(&lin[r], lw, self.s) * p[r];
        }
        for i in 0..self.pairs.len() {
            let (a, b) = self.pairs[i];
            gl += dot(&quad[i], lw, self.s) * p[a] * p[b];
        }
        gl
    }

    /// Challenges in one repetition.
    pub fn challenges(&self) -> usize {
        self.parallel.len() + self.global.len()
    }

    /// Whether a witness meets every constraint, for tests: it branches on the witness and wipes no copy.
    pub fn holds(&self, w: &[Vec<Fp>]) -> Result<(), String> {
        for (i, &c) in self.parallel.iter().enumerate() {
            let mut col = vec![Fp::ZERO; self.rows];
            for k in 0..self.s {
                for r in 0..self.rows {
                    col[r] = w[r][k];
                }
                if self.parallel_at(c, &col) != Fp::ZERO {
                    return Err(format!("parallel constraint {i} ({c:?}) fails in column {k}"));
                }
            }
        }
        for (j, g) in self.global.iter().enumerate() {
            let mut acc = Fp::ZERO;
            for &(r, c, a) in &g.lin {
                acc += a * w[r][c];
            }
            for &(a, b, c, x) in &g.quad {
                acc += x * w[a][c] * w[b][c];
            }
            if acc != g.target {
                return Err(format!("global constraint {j} fails"));
            }
        }
        Ok(())
    }
}

/// The fixed sets and degrees of the IOP.
pub struct Frame {
    /// Entries in a row.
    pub s: usize,
    /// Points of evaluation.
    pub lp: usize,
    /// Interpolation on Omega = {1..s} and lp more points.
    pub rows: Interp,
    /// Interpolation on Omega.
    pub omega: Interp,
    /// The vanishing polynomial of Omega.
    pub vanish: Vec<Fp>,
    /// Degree of a witness polynomial.
    pub dw: usize,
    /// Degree of M1 and Q1.
    pub d1: usize,
    /// Degree of M2; Q2 has one less.
    pub dgl: usize,
}

impl Frame {
    /// The frame for rows of s entries and lp points of evaluation.
    pub fn new(s: usize, lp: usize) -> Frame {
        let rows = Interp::new(crate::poly::small_points(0, s + lp));
        let omega = Interp::new(crate::poly::small_points(0, s));
        let vanish = from_roots(&omega.points);
        let dw = s + lp - 1;
        Frame { s, lp, rows, omega, vanish, dw, d1: DEGREE * dw - s, dgl: 3 * s + 2 * lp - 3 }
    }

    /// The witness polynomial of a row: its entries on Omega and the given random values on the lp other points.
    pub fn row_poly(&self, entries: &[Fp], random: &[Fp]) -> Vec<Fp> {
        let mut v = Zeroizing::new(Vec::with_capacity(entries.len() + random.len()));
        v.extend_from_slice(entries);
        v.extend_from_slice(random);
        self.rows.coeffs(&v)
    }

    /// The polynomial that takes the given entries on Omega and zero on the other lp points.
    pub fn row_poly_public(&self, entries: &[Fp]) -> Vec<Fp> {
        let mut v = entries.to_vec();
        v.resize(self.s + self.lp, Fp::ZERO);
        self.rows.coeffs(&v)
    }
}

/// The values of a polynomial on the subgroup of this size that w generates.
fn on_domain(p: &[Fp], size: usize, w: Fp) -> Vec<Fp> {
    let mut a = vec![Fp::ZERO; size];
    a[..p.len()].copy_from_slice(p);
    ntt(&mut a, w);
    a
}

/// The same for the polynomial that takes each row of weights on Omega.
fn spread(fr: &Frame, rows: &[Vec<Fp>], size: usize, w: Fp) -> Vec<Vec<Fp>> {
    let mut out = Vec::with_capacity(rows.len());
    for r in 0..rows.len() {
        out.push(on_domain(&fr.omega.coeffs(&rows[r]), size, w));
    }
    out
}

/// The sum of entry x of each row times the value at the row's place.
fn across(rows: &[Vec<Fp>], x: usize, values: &[Fp]) -> Fp {
    let mut acc = Fp::ZERO;
    for r in 0..values.len() {
        acc += rows[r][x] * values[r];
    }
    acc
}

/// Adds the mask m, which is zero past its end.
fn add_mask(q: &mut [Fp], m: &[Fp]) {
    for i in 0..q.len() {
        q[i] += if i < m.len() { m[i] } else { Fp::ZERO };
    }
}

impl System {
    /// Reads the rows at point x of the domain, with the parallel constraints and the products of pairs there.
    fn read(&self, evals: &[Vec<Fp>], x: usize, point: &mut [Fp], par: &mut [Fp], prods: &mut [Fp]) {
        for r in 0..self.rows {
            point[r] = evals[r][x];
        }
        for j in 0..self.parallel.len() {
            par[j] = self.parallel_at(self.parallel[j], point);
        }
        for i in 0..self.pairs.len() {
            let (a, b) = self.pairs[i];
            prods[i] = point[a] * point[b];
        }
    }
}

/// Q1 and Q2 of one repetition, from its two sums on the domain and its masks.
fn quotients(fr: &Frame, f: &mut [Fp], gl: &mut [Fp], w: Fp, m1: &[Fp], m2: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
    intt(f, w);
    intt(gl, w);
    let (mut q1, rest) = crate::poly::div_rem(&f[..DEGREE * fr.dw + 1], &fr.vanish);
    drop(Zeroizing::new(rest));
    q1.resize(fr.d1 + 1, Fp::ZERO);
    add_mask(&mut q1, m1);
    let mut r2 = Zeroizing::new(gl[..fr.dgl + 1].to_vec());
    add_mask(&mut r2, m2);
    (q1, r2[1..].to_vec())
}

/// The prover's messages: rho polynomials Q1 of d1 + 1 coefficients, then rho polynomials Q2 of dgl coefficients.
pub fn prove(
    sys: &System,
    fr: &Frame,
    polys: &[Vec<Fp>],
    m1: &[Vec<Fp>],
    m2: &[Vec<Fp>],
    gamma: &[Vec<Fp>],
) -> (Vec<Vec<Fp>>, Vec<Vec<Fp>>) {
    let size = (DEGREE * fr.dw).max(fr.dgl).saturating_add(1).next_power_of_two();
    let w = Fp::root_of_unity(size);
    let mut evals = Zeroizing::new(Vec::with_capacity(polys.len()));
    for r in 0..polys.len() {
        evals.push(on_domain(&polys[r], size, w));
    }
    // The weights of every repetition on the domain, then one pass over the domain for all repetitions.
    let reps = gamma.len();
    let mut lin_e = Vec::with_capacity(reps);
    let mut quad_e = Vec::with_capacity(reps);
    for k in 0..reps {
        let (lin, quad) = sys.weights(&gamma[k]);
        lin_e.push(spread(fr, &lin, size, w));
        quad_e.push(spread(fr, &quad, size, w));
    }
    let mut fs = Zeroizing::new(vec![vec![Fp::ZERO; size]; reps]);
    let mut gls = Zeroizing::new(vec![vec![Fp::ZERO; size]; reps]);
    let mut point = Zeroizing::new(vec![Fp::ZERO; sys.rows]);
    let mut par = Zeroizing::new(vec![Fp::ZERO; sys.parallel.len()]);
    let mut prods = Zeroizing::new(vec![Fp::ZERO; sys.pairs.len()]);
    for x in 0..size {
        sys.read(&evals, x, &mut point, &mut par, &mut prods);
        for k in 0..reps {
            fs[k][x] = dot(&gamma[k], &par, par.len());
            gls[k][x] = across(&lin_e[k], x, &point) + across(&quad_e[k], x, &prods);
        }
    }
    let mut q1s = Vec::with_capacity(reps);
    let mut q2s = Vec::with_capacity(reps);
    for k in 0..reps {
        let (q1, q2) = quotients(fr, &mut fs[k], &mut gls[k], w, &m1[k], &m2[k]);
        q1s.push(q1);
        q2s.push(q2);
    }
    (q1s, q2s)
}

/// The verifier's check at one point e: the values there of all witness rows, of M1 and of M2 for each repetition.
pub struct AtPoint {
    /// The point.
    pub e: Fp,
    /// The witness rows' values.
    pub rows: Vec<Fp>,
    /// M1 for each repetition.
    pub m1: Vec<Fp>,
    /// M2 for each repetition.
    pub m2: Vec<Fp>,
}

/// The constant term that Q2 leaves out, from the weighted sum of the targets.
fn constant(fr: &Frame, target: Fp, q2: &[Fp]) -> Fp {
    let mut sum = Fp::ZERO;
    for h in 0..fr.s {
        let w = fr.omega.points[h];
        sum += eval(q2, w) * w;
    }
    (target - sum) * Fp::new(fr.s as u64).inverse()
}

/// Checks the two relations of repetition k at every point.
fn repetition(sys: &System, fr: &Frame, g: &[Fp], q1: &[Fp], q2: &[Fp], at: &[AtPoint], k: usize) -> bool {
    let c = constant(fr, sys.target(g), q2);
    let (lin, quad) = sys.weights(g);
    let mut ok = true;
    for i in 0..at.len() {
        let e = at[i].e;
        let f = sys.parallel_sum(g, &at[i].rows);
        ok &= eval(&fr.vanish, e) * (eval(q1, e) - at[i].m1[k]) == f;
        let gl = sys.global_sum(&lin, &quad, &fr.omega.weights(e), &at[i].rows);
        ok &= eval(q2, e) * e + c == at[i].m2[k] + gl;
    }
    ok
}

/// Checks the two relations of every repetition at every point.
pub fn check(
    sys: &System,
    fr: &Frame,
    gamma: &[Vec<Fp>],
    q1: &[Vec<Fp>],
    q2: &[Vec<Fp>],
    at: &[AtPoint],
) -> bool {
    let mut ok = true;
    for k in 0..gamma.len() {
        ok &= repetition(sys, fr, &gamma[k], &q1[k], &q2[k], at, k);
    }
    ok
}
