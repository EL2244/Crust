//! The coordinator's decoding of an inconsistent list after the commit point (Algorithm 11 in section 9 of
//! specs/moulin-majority.md). A polynomial of degree at most f that meets enough shares of unidentified parties is
//! the true one, so each party whose share is off it is a cheater.
//!
//! All shares here are public to the coordinator, so the code may branch on them.
use crate::field::{Fp, Fq, Scalar};

/// A party's index in the committee, from 1. It is also the party's evaluation point in both fields.
pub type Party = u8;

/// The shares of one value, one for each party of an inconsistent list, in the order of its parties.
#[derive(Clone, PartialEq, Eq)]
pub enum Column {
    /// Shares modulo P.
    P(Vec<Fp>),
    /// Shares modulo q.
    Q(Vec<Fq>),
}

/// The shares that the coordinator held when its Fit test failed after the commit point.
#[derive(Clone, PartialEq, Eq)]
pub struct Misfit {
    /// The parties of the batch's set, in increasing order.
    pub parties: Vec<Party>,
    /// The degree that honest shares fit: f of the committee.
    pub degree: usize,
    /// The shares of each value that fails Fit, in the order in which the round holds the values.
    pub values: Vec<Column>,
}

/// The result of decoding an inconsistent list.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Verdict {
    /// The parties that it identifies as cheaters, in the order in which it identified them.
    pub cheaters: Vec<Party>,
    /// Whether the shares of unidentified parties still fail Fit where it stopped, with no polynomial by
    /// which to identify a cheater.
    pub misfits: bool,
    /// In a narrow set where it identified nobody, the parties off the polynomial that decodes all shares of
    /// the value at which it stopped. A suspect is not identified as a cheater.
    pub suspects: Vec<Party>,
}

/// The coefficients, from the constant up, of the polynomial of degree at most `degree` that differs from at
/// most `errors` of the points `(xs[i], ys[i])`, if there is one (the Berlekamp-Welch decoder). The xs must
/// be distinct. It gives none if there are fewer than `degree + 1 + 2 * errors` points, since the polynomial
/// need not then be unique.
pub fn decode<F: Scalar>(xs: &[F], ys: &[F], degree: usize, errors: usize) -> Option<Vec<F>> {
    let n = xs.len();
    if ys.len() != n || n < degree + 1 + 2 * errors {
        return None;
    }
    // Find E, monic of degree errors, and Q, of degree at most errors + degree, with Q(x) = y E(x) at each
    // point. The unknowns are E's lower coefficients, then Q's. If the true polynomial A differs at most at
    // errors points, E = the product over those points of (X - x) times any monic factor gives Q = A E, and
    // each solution has Q / E = A.
    let (e, q) = (errors, errors + degree + 1);
    let mut rows = Vec::new();
    for i in 0..n {
        rows.push(row(xs[i], ys[i], e, q));
    }
    let solution = solve(rows, e + q)?;
    let mut locator = solution[..e].to_vec();
    locator.push(F::ONE);
    let a = divide(&solution[e..], &locator)?;
    if n - meets(&a, xs, ys) <= errors { Some(a) } else { None }
}

/// The decoder's equation at the point (x, y): the coefficients of the `e` unknowns of E and the `q` unknowns
/// of Q, then the constant. It needs `q` greater than `e`.
fn row<F: Scalar>(x: F, y: F, e: usize, q: usize) -> Vec<F> {
    let (mut powers, mut power) = (Vec::new(), F::ONE);
    for _ in 0..q {
        powers.push(power);
        power = power * x;
    }
    let mut row = Vec::new();
    for k in 0..e {
        row.push(-(y * powers[k]));
    }
    row.extend_from_slice(&powers);
    row.push(y * powers[e]);
    row
}

/// The number of the points `(xs[i], ys[i])` that the polynomial meets.
fn meets<F: Scalar>(a: &[F], xs: &[F], ys: &[F]) -> usize {
    let mut count = 0;
    for i in 0..xs.len() {
        if evaluate(a, xs[i]) == ys[i] {
            count += 1;
        }
    }
    count
}

/// Decodes an inconsistent list (Algorithm 11). `identified` lists the parties of the committee that the
/// coordinator has already identified as cheaters, and `pairs` the disjoint dispute pairs that Choose kept in
/// Match.
///
/// It takes the first value whose shares at unidentified parties fail Fit. Let Aside be the pairs whose two
/// ends are unidentified and Y the unidentified parties outside them. If the decoder finds a polynomial that
/// meets 2f + 1 - |Id| - |Aside| shares of Y, each unidentified party off it is identified, and the search
/// starts again. If it stops in a `narrow` set with nobody identified, the verdict also lists suspects.
///
/// A list whose columns do not hold one share for each party gives nothing, since the coordinator forms it
/// and would be at fault.
pub fn identify(misfit: &Misfit, identified: &[Party], pairs: &[(Party, Party)], narrow: bool) -> Verdict {
    let (parties, f) = (&misfit.parties, misfit.degree);
    let mut verdict = Verdict { cheaters: Vec::new(), misfits: false, suspects: Vec::new() };
    if !formed(misfit) {
        return verdict;
    }
    let mut cheaters = identified.to_vec();
    loop {
        let places = unidentified(parties, &cheaters);
        let Some(k) = first_misfit(misfit, &places) else { return verdict };
        let value = &misfit.values[k];
        // Each pair of Aside holds a cheater, so at most f - |Id| - |Aside| corrupt parties are unidentified
        // and outside Aside. A polynomial that meets f + 1 more shares of Y than that meets f + 1 honest
        // shares, so it is the true one.
        let x = live(pairs, &cheaters);
        let y = unpaired(parties, &places, &x);
        let need = (2 * f + 1).saturating_sub(cheaters.len() + x.len());
        let off = unlisted(&value.off(parties, &y, f, need), &cheaters);
        if off.is_empty() {
            verdict.misfits = true;
            if narrow && verdict.cheaters.is_empty() {
                verdict.suspects = value.off(parties, &unidentified(parties, &[]), f, 0);
            }
            return verdict;
        }
        cheaters.extend_from_slice(&off);
        verdict.cheaters.extend_from_slice(&off);
    }
}

/// Whether the parties rise strictly from 1 up and each value has one share for each party.
fn formed(misfit: &Misfit) -> bool {
    let mut last = 0;
    for i in 0..misfit.parties.len() {
        if misfit.parties[i] <= last {
            return false;
        }
        last = misfit.parties[i];
    }
    whole(&misfit.values, misfit.parties.len())
}

/// Whether each value has `count` shares.
fn whole(values: &[Column], count: usize) -> bool {
    for k in 0..values.len() {
        if values[k].len() != count {
            return false;
        }
    }
    true
}

/// Whether the list holds the party.
pub(crate) fn lists(list: &[Party], s: Party) -> bool {
    for k in 0..list.len() {
        if list[k] == s {
            return true;
        }
    }
    false
}

/// The parties that the list does not hold, in their order.
pub(crate) fn unlisted(parties: &[Party], list: &[Party]) -> Vec<Party> {
    let mut kept = Vec::new();
    for i in 0..parties.len() {
        if !lists(list, parties[i]) {
            kept.push(parties[i]);
        }
    }
    kept
}

/// The places of the parties that are not identified.
fn unidentified(parties: &[Party], cheaters: &[Party]) -> Vec<usize> {
    let mut places = Vec::new();
    for i in 0..parties.len() {
        if !lists(cheaters, parties[i]) {
            places.push(i);
        }
    }
    places
}

/// The pairs whose two ends are not identified.
fn live(pairs: &[(Party, Party)], cheaters: &[Party]) -> Vec<(Party, Party)> {
    let mut kept = Vec::new();
    for k in 0..pairs.len() {
        if !lists(cheaters, pairs[k].0) && !lists(cheaters, pairs[k].1) {
            kept.push(pairs[k]);
        }
    }
    kept
}

/// Whether a pair holds the party.
fn paired(pairs: &[(Party, Party)], s: Party) -> bool {
    for k in 0..pairs.len() {
        if pairs[k].0 == s || pairs[k].1 == s {
            return true;
        }
    }
    false
}

/// The places whose parties lie in no pair.
fn unpaired(parties: &[Party], places: &[usize], pairs: &[(Party, Party)]) -> Vec<usize> {
    let mut kept = Vec::new();
    for k in 0..places.len() {
        if !paired(pairs, parties[places[k]]) {
            kept.push(places[k]);
        }
    }
    kept
}

impl Column {
    fn len(&self) -> usize {
        match self {
            Column::P(v) => v.len(),
            Column::Q(v) => v.len(),
        }
    }

    /// Runs the decoder on the shares at `places`, at radius (count - f - 1) / 2. If its polynomial meets
    /// `need` of these shares, this gives each party of the list whose share is off it, and else no party.
    fn off(&self, parties: &[Party], places: &[usize], f: usize, need: usize) -> Vec<Party> {
        match self {
            Column::P(v) => off_at(parties, v, places, f, need),
            Column::Q(v) => off_at(parties, v, places, f, need),
        }
    }
}

/// The number of the first value whose shares at the places fail Fit.
fn first_misfit(misfit: &Misfit, places: &[usize]) -> Option<usize> {
    // One table of weights serves every value of a field, so it is made once for each field.
    let p = Fit::<Fp>::new(&points_at(&misfit.parties, places), misfit.degree);
    let q = Fit::<Fq>::new(&points_at(&misfit.parties, places), misfit.degree);
    for k in 0..misfit.values.len() {
        let holds = match &misfit.values[k] {
            Column::P(v) => p.holds_at(v, places),
            Column::Q(v) => q.holds_at(v, places),
        };
        if !holds {
            return Some(k);
        }
    }
    None
}

fn off_at<F: Scalar>(parties: &[Party], points: &[F], places: &[usize], f: usize, need: usize) -> Vec<Party> {
    let mut off = Vec::new();
    if places.len() <= f {
        return off;
    }
    let (xs, ys) = (points_at(parties, places), values_at(points, places));
    let Some(a) = decode(&xs, &ys, f, (places.len() - f - 1) / 2) else { return off };
    if meets(&a, &xs, &ys) < need {
        return off;
    }
    for i in 0..parties.len() {
        if evaluate(&a, point(parties[i])) != points[i] {
            off.push(parties[i]);
        }
    }
    off
}

/// The evaluation points in a field of the parties at the places.
fn points_at<F: Scalar>(parties: &[Party], places: &[usize]) -> Vec<F> {
    let mut xs = Vec::new();
    for k in 0..places.len() {
        xs.push(point(parties[places[k]]));
    }
    xs
}

/// The values at the places.
fn values_at<F: Scalar>(values: &[F], places: &[usize]) -> Vec<F> {
    let mut ys = Vec::new();
    for k in 0..places.len() {
        ys.push(values[places[k]]);
    }
    ys
}

/// A party's evaluation point in a field.
fn point<F: Scalar>(party: Party) -> F {
    F::small(party as i64)
}

/// The Fit test on fixed points: the first `degree + 1` points fix the polynomial, and each other share must
/// equal its value there, which is a weighted sum of the first shares with weights that depend on the points
/// alone.
struct Fit<F> {
    base: usize,
    weights: Vec<Vec<F>>,
}

impl<F: Scalar> Fit<F> {
    fn new(xs: &[F], degree: usize) -> Self {
        let base = xs.len().min(degree + 1);
        let b = &xs[..base];
        // Lagrange's weights at x: the product of (x - b_k) over k other than i, over that of (b_i - b_k).
        let mut inverse = Vec::new();
        for i in 0..base {
            inverse.push(product(b, i, b[i]).inv());
        }
        let mut weights = Vec::new();
        for j in base..xs.len() {
            weights.push(weights_at(b, &inverse, xs[j]));
        }
        Self { base, weights }
    }

    /// Whether the shares at the places, in the order of the points that made the table, fit.
    fn holds_at(&self, ys: &[F], places: &[usize]) -> bool {
        for j in 0..self.weights.len() {
            if weighed(&self.weights[j], ys, places) != ys[places[self.base + j]] {
                return false;
            }
        }
        true
    }
}

/// The product of (x - b_k) over k other than i.
fn product<F: Scalar>(b: &[F], i: usize, x: F) -> F {
    let mut p = F::ONE;
    for k in 0..b.len() {
        if k != i {
            p = p * (x - b[k]);
        }
    }
    p
}

/// The Lagrange weights at x of the points b.
fn weights_at<F: Scalar>(b: &[F], inverse: &[F], x: F) -> Vec<F> {
    let mut weights = Vec::new();
    for i in 0..b.len() {
        weights.push(product(b, i, x) * inverse[i]);
    }
    weights
}

/// The sum of the values at the first places under the weights.
fn weighed<F: Scalar>(weights: &[F], ys: &[F], places: &[usize]) -> F {
    let mut sum = F::ZERO;
    for i in 0..weights.len() {
        sum = sum + weights[i] * ys[places[i]];
    }
    sum
}

/// A solution of the linear system whose rows hold the coefficients and then the constant, with free unknowns
/// set to zero, or none if the rows disagree.
fn solve<F: Scalar>(mut rows: Vec<Vec<F>>, unknowns: usize) -> Option<Vec<F>> {
    let mut pivots = Vec::new();
    for c in 0..unknowns {
        let r = pivots.len();
        let p = lead(&rows, r, c);
        if p < rows.len() {
            rows.swap(r, p);
            rows = eliminated(&rows, r, c);
            pivots.push(c);
        }
    }
    if lead(&rows, pivots.len(), unknowns) < rows.len() {
        return None;
    }
    let mut x = vec![F::ZERO; unknowns];
    for r in 0..pivots.len() {
        x[pivots[r]] = rows[r][unknowns];
    }
    Some(x)
}

/// The first row from r on whose entry in column c is not zero, or the count of rows.
fn lead<F: Scalar>(rows: &[Vec<F>], r: usize, c: usize) -> usize {
    for i in r..rows.len() {
        if rows[i][c] != F::ZERO {
            return i;
        }
    }
    rows.len()
}

/// The rows with row r scaled to 1 in column c, and the others less the multiples of it that make them 0
/// there.
fn eliminated<F: Scalar>(rows: &[Vec<F>], r: usize, c: usize) -> Vec<Vec<F>> {
    let pivot = scaled(&rows[r], rows[r][c].inv());
    let mut cleared = Vec::new();
    for i in 0..rows.len() {
        cleared.push(if i == r { pivot.clone() } else { less(&rows[i], rows[i][c], &pivot) });
    }
    cleared
}

/// The row times m.
fn scaled<F: Scalar>(row: &[F], m: F) -> Vec<F> {
    let mut times = Vec::new();
    for k in 0..row.len() {
        times.push(row[k] * m);
    }
    times
}

/// The row less m times the pivot.
fn less<F: Scalar>(row: &[F], m: F, pivot: &[F]) -> Vec<F> {
    let mut rest = Vec::new();
    for k in 0..row.len() {
        rest.push(row[k] - m * pivot[k]);
    }
    rest
}

/// The quotient of a by the monic polynomial m, or none if the remainder is not zero.
fn divide<F: Scalar>(a: &[F], m: &[F]) -> Option<Vec<F>> {
    let d = m.len() - 1;
    if a.len() <= d {
        return if zero(a) { Some(Vec::new()) } else { None };
    }
    let mut rest = a.to_vec();
    let mut quotient = vec![F::ZERO; a.len() - d];
    let mut i = quotient.len();
    while i > 0 {
        i -= 1;
        let c = rest[i + d];
        quotient[i] = c;
        take(&mut rest, i, c, m);
    }
    if zero(&rest[..d]) { Some(quotient) } else { None }
}

/// Subtracts c X^i times m from the polynomial.
fn take<F: Scalar>(rest: &mut [F], i: usize, c: F, m: &[F]) {
    for k in 0..m.len() {
        rest[i + k] = rest[i + k] - c * m[k];
    }
}

fn zero<F: Scalar>(a: &[F]) -> bool {
    for k in 0..a.len() {
        if a[k] != F::ZERO {
            return false;
        }
    }
    true
}

/// The value of the polynomial with these coefficients at x.
fn evaluate<F: Scalar>(a: &[F], x: F) -> F {
    let (mut v, mut k) = (F::ZERO, a.len());
    while k > 0 {
        k -= 1;
        v = v * x + a[k];
    }
    v
}
