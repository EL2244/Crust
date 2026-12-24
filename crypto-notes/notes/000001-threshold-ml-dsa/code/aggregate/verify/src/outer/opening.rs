//! The opening (outer proof, section 7.3).

use crate::Check;
use crate::Error;
use crate::check;
use crate::field::kmul;
use crate::outer::embed::dot;
use crate::outer::embed::eq_table;
use crate::outer::embed::inverse;
use crate::outer::params::Level;
use crate::outer::params::SAMPLES;
use crate::outer::points::omega;
use crate::outer::rounds::Digest;
use crate::outer::rounds::Rounds;
use crate::subfield::Fe;
use crate::subfield::S2;
use crate::subfield::Wide2;
use alloc::vec::Vec;

/// The draws of a level's folds, in the order drawn. The first pair folds the highest bit.
struct Fold {
    r: Vec<S2>,
    beta: Vec<S2>,
}
impl Fold {
    /// Fold(x, row). Elements past the row's end are zero.
    fn of(&self, point: u64, mut row: Vec<S2>) -> S2 {
        row.resize(1 << self.r.len(), S2::ZERO);
        let mut half = row.len();
        for i in 0..self.r.len() {
            let (r, beta) = (self.r[i], self.beta[i]);
            half /= 2;
            halve(&mut row, half, S2::ONE + r, r + beta.mul_k(point))
        }
        row[0]
    }
    /// The weight of a row's first element.
    fn first_weight(&self) -> S2 {
        let mut s = S2::ONE;
        for i in 0..self.r.len() {
            s = s * (S2::ONE + self.r[i])
        }
        s
    }
}
/// One fold of a row into its first half.
#[inline(always)]
fn halve(row: &mut [S2], half: usize, keep: S2, take: S2) {
    for j in 0..half {
        let mut s = Wide2::zero();
        s.add_mul(keep, row[j]);
        s.add_mul(take, row[j + half]);
        row[j] = s.reduce()
    }
}

/// cm(x >> b) for b <= n.
fn row_factors(x: u64, n: usize) -> Vec<u64> {
    let (mut p, mut out) = (omega(x), Vec::with_capacity(n + 1));
    for _ in 0..n + 1 {
        out.push(p);
        p ^= kmul(p, p)
    }
    out
}
/// The bits that the indices below len take.
fn index_bits(len: usize) -> usize {
    let mut bits = 0;
    while 1 << bits < len {
        bits += 1
    }
    bits
}
/// Entry i is the product of p_b over the set bits b of i.
fn tensor(p: &[u64], bits: usize) -> Vec<u64> {
    let mut t = Vec::with_capacity(1 << bits);
    t.push(1);
    for b in 0..bits.min(p.len()) {
        for i in 0..t.len() {
            t.push(kmul(t[i], p[b]))
        }
    }
    t
}
/// Enc(a)(x), from the factors of x.
fn encoded(a: &[S2], factors: &[u64]) -> S2 {
    let low = index_bits(a.len()).min(4);
    let blocks = a.len().div_ceil(1 << low);
    let (near, far) = (tensor(factors, low), tensor(&factors[low..], index_bits(blocks)));
    let mut s = Wide2::zero();
    for q in 0..blocks.min(far.len()) {
        let from = q << low;
        let block = &a[from..a.len().min(from + (1 << low))];
        s.add_mul_k(crate::outer::embed::dot_k(block, &near), far[q])
    }
    s.reduce()
}
/// Over(x), from the factors of x.
fn over(o: &[S2], factors: &[u64]) -> S2 {
    encoded(o, factors).mul_k(factors[factors.len() - 1])
}
fn push_elements(out: &mut Vec<S2>, row: &[u64]) {
    for j in 0..row.len() / 2 {
        out.push(S2([row[2 * j], row[2 * j + 1]]))
    }
}
/// The elements of a row: one word each at level 0, else two.
fn row_elements(row: &[u64], first_level: bool) -> Vec<S2> {
    let mut out = Vec::with_capacity(row.len());
    if first_level {
        for j in 0..row.len() {
            out.push(S2([row[j], 0]))
        }
    } else {
        push_elements(&mut out, row)
    }
    out
}

/// The points (z, y) of one fold's samples.
pub(crate) struct Points([[S2; 2]; SAMPLES]);
impl Points {
    /// Points.
    pub(crate) fn draw(tr: &mut Rounds) -> Result<Self, Error> {
        let p = pairs(&tr.chals(2 * SAMPLES));
        check(differ(&p), Check::EqualPoints)?;
        Ok(Self(p))
    }
}
fn differ(p: &[[S2; 2]; SAMPLES]) -> bool {
    let mut all = true;
    for s in 1..SAMPLES {
        for j in 0..s {
            all &= p[j][0] != p[s][0]
        }
    }
    all
}
fn pairs(b: &[S2]) -> [[S2; 2]; SAMPLES] {
    let mut p = [[S2::ZERO; 2]; SAMPLES];
    for s in 0..SAMPLES {
        p[s] = [b[2 * s], b[2 * s + 1]]
    }
    p
}
/// The values of the two halves at each point.
pub(crate) type Halves = [[S2; 2]; SAMPLES];
pub(crate) fn halves(tr: &mut Rounds) -> Result<Halves, Error> {
    Ok(pairs(&tr.read_n(2 * SAMPLES)?))
}
/// A sample in the claim: column t has the weight g y^t at z.
struct Merged {
    g: S2,
    z: S2,
    y: S2,
}
/// The points that served a fold, with the values V_s.
struct Served {
    points: Points,
    values: [S2; SAMPLES],
}
/// y^(2^c).
fn squared(mut y: S2, c: usize) -> S2 {
    for _ in 0..c {
        y = y.sq()
    }
    y
}
/// s_b(z) for b <= n.
fn factors(z: S2, n: usize) -> Vec<S2> {
    let (mut s, mut out) = (z, Vec::with_capacity(n + 1));
    for _ in 0..n + 1 {
        out.push(s);
        s = s.sq() + s
    }
    out
}
/// Over at a sample's point.
fn over_at(o: &[S2], s: &[S2]) -> S2 {
    let bits = index_bits(o.len());
    let mut basis = Vec::with_capacity(1 << bits);
    basis.push(s[s.len() - 1]);
    for b in 0..bits.min(s.len()) {
        for i in 0..basis.len() {
            basis.push(basis[i] * s[b])
        }
    }
    dot(o, &basis)
}

/// What a level adds to the final weight.
struct Batched {
    n: usize,
    samples: Vec<(S2, Vec<S2>)>,
    queries: Vec<(S2, Vec<u64>)>,
}
impl Batched {
    fn weight(&self, p: &[S2]) -> S2 {
        let (p, mut sum) = (&p[..self.n], S2::ZERO);
        for i in 0..self.samples.len() {
            sum += sample_weight(self.samples[i].0, &self.samples[i].1, p)
        }
        for i in 0..self.queries.len() {
            sum += query_weight(self.queries[i].0, &self.queries[i].1, p)
        }
        sum
    }
}
/// g times the product of 1 + p_b + p_b s_b.
fn sample_weight(g: S2, s: &[S2], p: &[S2]) -> S2 {
    let mut w = g;
    for b in 0..p.len() {
        w = w * (S2::ONE + p[b] + p[b] * s[b])
    }
    w
}
/// The same for factors in K.
fn query_weight(g: S2, x: &[u64], p: &[S2]) -> S2 {
    let mut w = g;
    for b in 0..p.len() {
        w = w * (S2::ONE + p[b] + p[b].mul_k(x[b]))
    }
    w
}

/// What the opening carries from round to round.
struct State {
    claim: S2,
    /// All challenges r, in the order drawn.
    drawn: Vec<S2>,
    merged: Vec<Merged>,
    batched: Vec<Batched>,
    /// The points for the coming fold.
    ahead: Points,
    sent: Halves,
    served: Served,
}
impl State {
    /// A fold after its draws, with c folds of the level left.
    fn fold(&mut self, c: usize, [c0, c2, e0, e1]: [S2; 4], r: S2, beta: S2) {
        self.claim = c0 + r * (self.claim + c2 + r * c2) + beta * (e0 + r * (e0 + e1));
        for i in 0..self.merged.len() {
            self.merged[i].g = self.merged[i].g * (S2::ONE + r + r * squared(self.merged[i].y, c))
        }
        for s in 0..SAMPLES {
            let (z, [b1, b2]) = (self.ahead.0[s][0], self.sent[s]);
            self.served.values[s] = (S2::ONE + r) * b1 + (r + beta * z) * b2
        }
        self.served.points = Points(self.ahead.0);
        self.drawn.push(r)
    }
    /// Adds the served values to the claim, each under its coin.
    fn merge(&mut self, coins: &[S2]) {
        self.claim += dot(coins, &self.served.values);
        for s in 0..SAMPLES {
            let [z, y] = self.served.points.0[s];
            self.merged.push(Merged { g: coins[s], z, y })
        }
    }
    /// The second half of step 4. It gives the samples with their factors.
    fn close(&mut self, n: usize, o: &[S2]) -> Vec<(S2, Vec<S2>)> {
        let mut samples = Vec::with_capacity(self.merged.len());
        for i in 0..self.merged.len() {
            let (g, s) = (self.merged[i].g, factors(self.merged[i].z, n));
            self.claim += g * over_at(o, &s);
            samples.push((g, s))
        }
        self.merged = Vec::new();
        samples
    }
}

/// One pass of step 1.
fn fold_round(tr: &mut Rounds, c: usize, st: &mut State) -> Result<(S2, S2), Error> {
    let message = tr.read()?;
    tr.pow(4)?;
    let (r, beta) = (tr.chal(), tr.chal());
    check(r != S2::ONE, Check::FoldOne)?;
    st.fold(c, message, r, beta);
    if c > 0 {
        st.ahead = Points::draw(tr)?;
        st.sent = halves(tr)?;
        tr.pow(1)?;
        st.merge(&tr.chals(SAMPLES))
    }
    Ok((r, beta))
}
fn folds(tr: &mut Rounds, k: usize, st: &mut State) -> Result<Fold, Error> {
    let (mut fold, mut c) = (Fold { r: Vec::new(), beta: Vec::new() }, k);
    while c > 0 {
        c -= 1;
        let (r, beta) = fold_round(tr, c, st)?;
        fold.r.push(r);
        fold.beta.push(beta)
    }
    Ok(fold)
}

fn drawn_words(tr: &mut Rounds, n: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(tr.word())
    }
    out
}
/// The rows x_h.
fn query_rows(index: &[u64], t: usize, depth: usize) -> Vec<u64> {
    let mut xs = Vec::with_capacity(t);
    for q in 0..t {
        xs.push(index[q % index.len()] >> (32 * (q / index.len())) & ((1 << depth) - 1))
    }
    xs
}
/// The least of xs from "floor" on, or u64::MAX.
fn least_from(xs: &[u64], floor: u64) -> u64 {
    let mut least = u64::MAX;
    for q in 0..xs.len() {
        if floor <= xs[q] && xs[q] < least {
            least = xs[q]
        }
    }
    least
}
/// The distinct rows, rising.
fn distinct_rows(xs: &[u64]) -> Vec<u64> {
    let (mut out, mut next) = (Vec::with_capacity(xs.len()), least_from(xs, 0));
    while next < u64::MAX {
        out.push(next);
        next = least_from(xs, next + 1)
    }
    out
}
/// The count of leading entries below x.
fn place(rising: &[u64], x: u64) -> usize {
    let mut j = 0;
    while j < rising.len() && rising[j] < x {
        j += 1
    }
    j
}
struct Queries {
    xs: Vec<u64>,
    distinct: Vec<u64>,
    coins: Vec<S2>,
    samples: Vec<(S2, Vec<S2>)>,
}
/// Steps 3 and 4.
fn queries(tr: &mut Rounds, lv: &Level, coins: usize, o: &[S2], st: &mut State) -> Result<Queries, Error> {
    tr.nonce(lv.gq)?;
    let index = drawn_words(tr, lv.t.div_ceil(2));
    if lv.k == 0 {
        return Err(Error::Encoding);
    }
    st.merge(&tr.chals(SAMPLES));
    let coins = tr.chals(coins);
    let samples = st.close(lv.n, o);
    let xs = query_rows(&index, lv.t, lv.depth);
    let distinct = distinct_rows(&xs);
    Ok(Queries { xs, distinct, coins, samples })
}

/// Steps 2 to 6 of a level before the last. It gives the next root.
fn inner_level(
    tr: &mut Rounds,
    i: usize,
    lv: &Level,
    root: &Digest,
    fold: &Fold,
    st: &mut State,
) -> Result<Digest, Error> {
    let next = tr.digest()?;
    let o = tr.read_n(lv.k)?;
    st.ahead = Points::draw(tr)?;
    st.sent = halves(tr)?;
    let q = queries(tr, lv, lv.t, &o, st)?;
    let rows = tr.hint(q.distinct.len() * lv.words)?;
    tr.climb((i, lv.depth), &q.distinct, (rows, lv.words), root)?;
    let (values, queries) = query_values(i == 0, lv, fold, &o, &q, rows);
    st.claim += dot(&q.coins, &values);
    st.batched.push(Batched { n: lv.n, samples: q.samples, queries });
    Ok(next)
}
/// The value of each query, and its coin with the row's factors.
fn query_values(
    first_level: bool,
    lv: &Level,
    fold: &Fold,
    o: &[S2],
    q: &Queries,
    rows: &[u64],
) -> (Vec<S2>, Vec<(S2, Vec<u64>)>) {
    let (mut values, mut queries) = (Vec::with_capacity(q.xs.len()), Vec::with_capacity(q.xs.len()));
    for h in 0..q.xs.len() {
        let (at, from) = (row_factors(q.xs[h], lv.n), place(&q.distinct, q.xs[h]) * lv.words);
        let row = row_elements(&rows[from..from + lv.words], first_level);
        values.push(fold.of(at[0], row) + over(o, &at));
        queries.push((q.coins[h], at))
    }
    (values, queries)
}
/// Steps 2 to 5 of the last level. It gives the last table.
fn last_level(
    tr: &mut Rounds,
    i: usize,
    lv: &Level,
    root: &Digest,
    fold: &Fold,
    st: &mut State,
) -> Result<Vec<S2>, Error> {
    let table = tr.list(1 << lv.n)?;
    let o = tr.read_n(lv.k)?;
    let q = queries(tr, lv, 0, &o, st)?;
    let rows = last_rows(tr, lv, fold, &table, &o, &q.distinct)?;
    tr.climb((i, lv.depth), &q.distinct, (&rows, lv.words), root)?;
    st.batched.push(Batched { n: lv.n, samples: q.samples, queries: Vec::new() });
    Ok(table)
}
/// The rows of the last level, each with its first element restored.
fn last_rows(
    tr: &mut Rounds,
    lv: &Level,
    fold: &Fold,
    table: &[S2],
    o: &[S2],
    xs: &[u64],
) -> Result<Vec<u64>, Error> {
    let scale = inverse(fold.first_weight());
    let mut rows = Vec::with_capacity(xs.len() * lv.words);
    for j in 0..xs.len() {
        let (rest, at) = (tr.hint(lv.words - 2)?, row_factors(xs[j], lv.n));
        rows.extend_from_slice(&(first_term(fold, table, o, &at, rest) * scale).0);
        rows.extend_from_slice(rest)
    }
    Ok(rows)
}
/// The term of the first element that makes a row fold to the codeword.
fn first_term(fold: &Fold, table: &[S2], o: &[S2], at: &[u64], rest: &[u64]) -> S2 {
    let mut row = Vec::with_capacity(1 + rest.len() / 2);
    row.push(S2::ZERO);
    push_elements(&mut row, rest);
    encoded(table, at) + over(o, at) + fold.of(at[0], row)
}
fn levels_in_turn(
    tr: &mut Rounds,
    levels: &[Level],
    mut root: Digest,
    st: &mut State,
) -> Result<Vec<S2>, Error> {
    let mut table = Vec::new();
    for i in 0..levels.len() {
        let fold = folds(tr, levels[i].k, st)?;
        if i + 1 == levels.len() {
            table = last_level(tr, i, &levels[i], &root, &fold, st)?
        } else {
            root = inner_level(tr, i, &levels[i], &root, &fold, st)?
        }
    }
    Ok(table)
}
fn final_rounds(tr: &mut Rounds, n: usize, st: &mut State) -> Result<(), Error> {
    for _ in 0..n {
        let [c0, c2] = tr.read()?;
        tr.pow(2)?;
        let r = tr.chal();
        st.claim = c0 + r * (st.claim + c2 + r * c2);
        st.drawn.push(r)
    }
    Ok(())
}

/// An opening whose last test waits for w0 at the final point.
pub(crate) struct Opened {
    pub(crate) point: Vec<S2>,
    claim: S2,
    batched: Vec<Batched>,
    table: Vec<S2>,
    n: usize,
}
/// All rounds of the opening.
pub(crate) fn rounds(
    tr: &mut Rounds,
    levels: &[Level],
    root: Digest,
    claim: S2,
    (ahead, sent): (Points, Halves),
) -> Result<Opened, Error> {
    let served = Served { points: Points(ahead.0), values: [S2::ZERO; SAMPLES] };
    let mut st =
        State { claim, drawn: Vec::new(), merged: Vec::new(), batched: Vec::new(), ahead, sent, served };
    let table = levels_in_turn(tr, levels, root, &mut st)?;
    let n = if levels.is_empty() { 0 } else { levels[levels.len() - 1].n };
    final_rounds(tr, n, &mut st)?;
    st.drawn.reverse();
    Ok(Opened { point: st.drawn, claim: st.claim, batched: st.batched, table, n })
}
impl Opened {
    /// The last test.
    pub(crate) fn close(&self, om0: S2) -> Result<(), Error> {
        let mut weight = om0;
        for i in 0..self.batched.len() {
            weight += self.batched[i].weight(&self.point)
        }
        let found = weight * dot(&eq_table(&self.point[..self.n]), &self.table);
        check(found == self.claim, Check::OpeningFinal)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_points_are_found() {
        let mut p = [[S2::ZERO; 2]; SAMPLES];
        (0..SAMPLES).for_each(|s| p[s][0] = S2([s as u64, 1]));
        assert!(differ(&p));
        for (a, b) in (0..SAMPLES).flat_map(|a| (0..a).map(move |b| (a, b))) {
            let mut q = p;
            q[a][0] = q[b][0];
            assert!(!differ(&q))
        }
    }

    #[test]
    fn queries_are_opened_once_and_in_order() {
        let xs = query_rows(&[5 << 32 | 9, 9 << 32 | 37, 3], 5, 5);
        assert_eq!(xs, [9, 5, 3, 5, 9]);
        let distinct = distinct_rows(&xs);
        assert_eq!(distinct, [3, 5, 9]);
        assert_eq!([3, 5, 9].map(|x| place(&distinct, x)), [0, 1, 2])
    }
}
