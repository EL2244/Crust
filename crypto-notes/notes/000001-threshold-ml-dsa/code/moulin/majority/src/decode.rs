//! Identification after the commit point. The coordinator decodes the points that it holds. A polynomial of degree at
//! most f that meets enough points of parties not yet named is the true one, so each party off it has cheated. All
//! points here are public to the coordinator, so the code may branch on them.
use moulin_core::field::{Fp, Fq, Scalar};

/// A party's index in its committee, from 1. It is also the party's point in both fields.
pub type Index = u8;

/// The points of one value, one for each party of a misfit, in the order of its parties.
#[derive(Clone, PartialEq, Eq)]
pub enum Column {
    /// Points mod P.
    P(Vec<Fp>),
    /// Points mod q.
    Q(Vec<Fq>),
}

/// The points that the coordinator held when they fit no polynomial of degree f.
#[derive(Clone, PartialEq, Eq)]
pub struct Misfit {
    /// The parties of the batch's set, in increasing order.
    pub parties: Vec<Index>,
    /// The degree f that honest points fit.
    pub degree: usize,
    /// The points of each value, in the order of the round's vector.
    pub values: Vec<Column>,
}

/// What decoding gives on a misfit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Verdict {
    /// The parties that it names, in the order in which it named them.
    pub names: Vec<Index>,
    /// Whether the points of unnamed parties still misfit where it stopped, with no polynomial to name by.
    pub misfits: bool,
    /// In a narrow set where it named nobody, the parties off the polynomial that decodes all points of the value at
    /// which it stopped. A suspect is not named.
    pub suspects: Vec<Index>,
}

/// The coefficients, from the constant up, of the polynomial of degree at most degree that differs from at most
/// errors of the points (xs[i], ys[i]), if there is one (Berlekamp and Welch's decoder). The xs must differ from each
/// other. It gives none if there are fewer points than degree + 1 plus twice errors, since the polynomial need not be unique.
pub fn decode<F: Scalar>(xs: &[F], ys: &[F], degree: usize, errors: usize) -> Option<Vec<F>> {
    let n = xs.len();
    if ys.len() != n || n < degree + 1 + 2 * errors {
        return None;
    }
    // Find E, monic of degree errors, and Q, of degree at most errors + degree, with Q(x) = y E(x) at each point. The
    // unknowns are E's lower coefficients, then Q's. If the true polynomial A differs at most at errors points, E = the
    // product over those points of (X - x) times any monic factor gives Q = A E, and each solution has Q / E = A.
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

/// The decoder's equation at the point (x, y): the coefficients of e unknowns of E and q of Q, for q above e, and then
/// the constant.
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

/// The number of the points (xs[i], ys[i]) that the polynomial meets.
fn meets<F: Scalar>(a: &[F], xs: &[F], ys: &[F]) -> usize {
    let mut count = 0;
    for i in 0..xs.len() {
        if evaluate(a, xs[i]) == ys[i] {
            count += 1;
        }
    }
    count
}

/// The verdict on a misfit. named lists the a cheaters known so far, and pairs the disjoint disputes that the selector
/// kept at its pick. Take the first value whose points at unnamed parties misfit. Let X be the x disputes with two
/// unnamed ends, and Y the unnamed parties outside them. If the decoder finds a polynomial that meets 2f + 1 - a - x
/// points of Y, each unnamed party off it is named, and the search starts again. A misfit whose columns do not hold one
/// point for each party gives nothing.
pub fn judge(misfit: &Misfit, named: &[Index], pairs: &[(Index, Index)], narrow: bool) -> Verdict {
    let (parties, f) = (&misfit.parties, misfit.degree);
    let mut verdict = Verdict { names: Vec::new(), misfits: false, suspects: Vec::new() };
    if !formed(misfit) {
        return verdict;
    }
    let mut names = named.to_vec();
    loop {
        let places = unnamed(parties, &names);
        let Some(k) = first_misfit(misfit, &places) else { return verdict };
        let value = &misfit.values[k];
        // Each pair of X holds a cheater, so at most f - a - x cheaters are unnamed and outside X. A polynomial that meets
        // f + 1 more points of Y than that meets f + 1 honest points, so it is the true one.
        let x = live(pairs, &names);
        let y = unpaired(parties, &places, &x);
        let need = (2 * f + 1).saturating_sub(names.len() + x.len());
        let off = unlisted(&value.off(parties, &y, f, need), &names);
        if off.is_empty() {
            verdict.misfits = true;
            if narrow && verdict.names.is_empty() {
                verdict.suspects = value.off(parties, &unnamed(parties, &[]), f, 0);
            }
            return verdict;
        }
        names.extend_from_slice(&off);
        verdict.names.extend_from_slice(&off);
    }
}

/// Whether the parties rise from 1 up and each value has one point for each party.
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

/// Whether each value has so many points.
fn whole(values: &[Column], count: usize) -> bool {
    for k in 0..values.len() {
        if values[k].len() != count {
            return false;
        }
    }
    true
}

/// Whether the list holds the party.
pub(crate) fn lists(list: &[Index], s: Index) -> bool {
    for k in 0..list.len() {
        if list[k] == s {
            return true;
        }
    }
    false
}

/// The parties that the list does not hold, in their order.
pub(crate) fn unlisted(parties: &[Index], list: &[Index]) -> Vec<Index> {
    let mut kept = Vec::new();
    for i in 0..parties.len() {
        if !lists(list, parties[i]) {
            kept.push(parties[i]);
        }
    }
    kept
}

/// The places of the parties that are not named.
fn unnamed(parties: &[Index], names: &[Index]) -> Vec<usize> {
    let mut places = Vec::new();
    for i in 0..parties.len() {
        if !lists(names, parties[i]) {
            places.push(i);
        }
    }
    places
}

/// The pairs whose two ends are not named.
fn live(pairs: &[(Index, Index)], names: &[Index]) -> Vec<(Index, Index)> {
    let mut kept = Vec::new();
    for k in 0..pairs.len() {
        if !lists(names, pairs[k].0) && !lists(names, pairs[k].1) {
            kept.push(pairs[k]);
        }
    }
    kept
}

/// Whether a pair holds the party.
fn paired(pairs: &[(Index, Index)], s: Index) -> bool {
    for k in 0..pairs.len() {
        if pairs[k].0 == s || pairs[k].1 == s {
            return true;
        }
    }
    false
}

/// The places whose parties lie in no pair.
fn unpaired(parties: &[Index], places: &[usize], pairs: &[(Index, Index)]) -> Vec<usize> {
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

    /// The decoder on the points at places, at radius (count - f - 1) / 2. If its polynomial meets need of these
    /// points, this gives each party of the misfit whose point is off it, and else no party.
    fn off(&self, parties: &[Index], places: &[usize], f: usize, need: usize) -> Vec<Index> {
        match self {
            Column::P(v) => off_at(parties, v, places, f, need),
            Column::Q(v) => off_at(parties, v, places, f, need),
        }
    }
}

/// The number of the first value whose points at the places misfit.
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

fn off_at<F: Scalar>(parties: &[Index], points: &[F], places: &[usize], f: usize, need: usize) -> Vec<Index> {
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

/// The points in a field of the parties at the places.
fn points_at<F: Scalar>(parties: &[Index], places: &[usize]) -> Vec<F> {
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

/// A party's point in a field.
fn point<F: Scalar>(party: Index) -> F {
    F::small(party as i64)
}

/// The test of fit on fixed points: the first degree + 1 points fix the polynomial, and each other point must equal
/// its value there, which is a sum of the first points' values under weights that depend on the points alone.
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

    /// Whether the points at the places, in the order of the xs that made the table, fit.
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

/// The weights at x of the points b.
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

/// A solution of the linear system whose rows hold the coefficients and then the constant, with free unknowns set to
/// zero, or none if the rows disagree.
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

/// The rows with row r scaled to 1 in column c, and the others less the multiples of it that make them 0 there.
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

/// Takes c X^i times m from the polynomial.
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
