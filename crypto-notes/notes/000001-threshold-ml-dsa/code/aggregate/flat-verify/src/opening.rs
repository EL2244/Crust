//! The opening of moraine-flat.md, section 6: it opens the slot oracle (C1), and C2 in the registered form.
//!
//! The Group step brings each commitment's claims to one point and switches them to one claim over E. C2 joins
//! C1 under one more variable. Each boundary then commits the next level or sends the last table, queries the
//! commitments before it and binds variables. The final check is step 4 of Open.
use crate::Check;
use crate::Refusal;
use crate::Res;
use crate::claims::Claim;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_eval;
use crate::e::eq_table;
use crate::e::mle;
use crate::joined;
use crate::need;
use crate::oracle::Start;
#[cfg(not(feature = "gf192"))]
use crate::pins::Form;
use crate::pins::Layout;
use crate::pins::Level;
use crate::pins::Pin;
use crate::pins::RegisteredPin;
use crate::pins::Schedule;
use crate::rounds::plain;
use crate::run::Runner;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use crate::transcript::Reader;
use crate::tree;
use aggregate_hash::frame::C1;
use aggregate_hash::frame::C2;
use aggregate_hash::frame::LEVEL_0;
use alloc::vec;
use alloc::vec::Vec;

// The sums of the ring switch and of the queries: term by term, or eight terms at a time.
#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(not(feature = "vector"))]
use plain as sums;
#[cfg(feature = "vector")]
mod quick;
#[cfg(feature = "vector")]
use quick as sums;

/// Lists, rising, the columns that the tree holds when `slots` slots are in use; all other columns are zero.
pub fn columns(layout: &Layout, slots: usize) -> Vec<usize> {
    let (blocks, mut out) = (layout.word_blocks, Vec::new());
    for c in 0..blocks * slots.div_ceil(1 << layout.row_slot_bits) {
        out.push(c % blocks + ((c / blocks) << layout.column_word_bits))
    }
    out
}
/// Gives the count of drawn words that name `queries` positions, two positions a word.
pub const fn index_words(queries: usize) -> usize {
    queries.div_ceil(2)
}
/// Gives the positions of a boundary's sets, each set given by its count of queries and its depth.
///
/// The queries are counted on across the sets, so a set's first query continues the count of the set before it.
pub fn positions_of_sets(words: &[u64], sets: &[(usize, usize)]) -> Vec<Vec<u32>> {
    let (mut before, mut out) = (0, Vec::new());
    for i in 0..sets.len() {
        out.push(positions_from(words, before, sets[i].0, sets[i].1));
        before += sets[i].0
    }
    out
}
/// Gives the positions of `queries` queries in a tree of `2^depth` rows, with `depth` from 1 to 32.
///
/// Query q reads half `floor(q / W)` of word `q mod W`, for W drawn words, and keeps its low `depth` bits.
/// There are at most 2 W queries.
pub fn positions(words: &[u64], queries: usize, depth: usize) -> Vec<u32> {
    positions_from(words, 0, queries, depth)
}
/// The positions of the queries from number `first` on.
fn positions_from(words: &[u64], first: usize, queries: usize, depth: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for q in first..first + queries {
        let half = if q < words.len() { words[q] } else { words[q - words.len()] >> 32 };
        out.push((half % (1 << depth)) as u32)
    }
    out
}
/// The least position from `floor` on, or 2^32 if there is none.
fn least_from(positions: &[u32], floor: u64) -> u64 {
    let mut least = 1 << 32;
    for i in 0..positions.len() {
        let x = positions[i] as u64;
        if floor <= x && x < least {
            least = x
        }
    }
    least
}
/// The positions without repeats, rising, which is the order of the rows in a proof.
pub fn distinct(positions: &[u32]) -> Vec<u32> {
    let (mut out, mut next) = (Vec::new(), least_from(positions, 0));
    while next < 1 << 32 {
        out.push(next as u32);
        next = least_from(positions, next + 1)
    }
    out
}
/// The count of entries below x in a rising list, which is the place of x if the list holds it.
pub(crate) fn place(rising: &[u32], x: u32) -> usize {
    let mut j = 0;
    while j < rising.len() && rising[j] < x {
        j += 1
    }
    j
}

/// Runs `Rounds(n)` on the variables from `low` on. The rounds bind the highest variable first.
fn bind_at(tr: &mut Reader, point: &mut [E], low: usize, n: usize, claim: &mut E) -> Res<()> {
    for j in 0..n {
        let y = plain(tr, claim)?;
        point[low + n - 1 - j] = y
    }
    Ok(())
}
/// Runs `Rounds(n)` on a table of n variables; entry k of the result is variable k's challenge.
fn bind(tr: &mut Reader, n: usize, claim: &mut E) -> Res<Vec<E>> {
    let mut point = vec![E::ZERO; n];
    bind_at(tr, &mut point, 0, n, claim)?;
    Ok(point)
}
/// Returns the sum of `u^t x_t` over the entries t.
fn rising(u: E, x: &[E]) -> E {
    let mut sum = E::ZERO;
    for j in 0..x.len() {
        sum = sum * u + x[x.len() - 1 - j]
    }
    sum
}
/// Returns the sum of `u^(n - 1 - t) x_t` over the n entries t.
fn falling(u: E, x: &[E]) -> E {
    let mut sum = E::ZERO;
    for t in 0..x.len() {
        sum = sum * u + x[t]
    }
    sum
}

/// The row point and the column point of a claim.
type Split = (Vec<E>, Vec<E>);
/// Splits the points of each claim, and refuses a claim of another shape.
fn splits(layout: &Layout, claims: &[Claim]) -> Res<Vec<Split>> {
    let mut out = Vec::new();
    for t in 0..claims.len() {
        match claims[t].split(layout) {
            Some(split) => out.push(split),
            None => return Err(Refusal(Check::ClaimShape)),
        }
    }
    Ok(out)
}
fn values(claims: &[Claim]) -> Vec<E> {
    let mut out = Vec::new();
    for t in 0..claims.len() {
        out.push(claims[t].value)
    }
    out
}
/// The weight of each claim at a point on rows, columns and bits.
fn weights_at(claims: &[Claim], splits: &[Split], row: &[E], column: &[E], bit: &[E]) -> Vec<E> {
    let mut out = Vec::new();
    for t in 0..claims.len() {
        let place = eq_eval(&splits[t].0, row) * eq_eval(&splits[t].1, column);
        out.push(place * mle(&claims[t].bits.table(), bit))
    }
    out
}
/// Reads the 64 slices at the point of one claim.
fn single(tr: &mut Reader, claim: &Claim, split: &Split) -> Res<(Vec<E>, Vec<E>)> {
    let slices = tr.read_list(64)?;
    need(dot(&claim.bits.table(), &slices) == claim.value, Check::RingSwitch)?;
    Ok((joined(&split.0, &split.1), slices))
}
/// Brings claims that u batches to one point, with the bits lowest and the rows on top, and reads the slices there.
fn aligned(
    tr: &mut Reader,
    layout: &Layout,
    claims: &[Claim],
    splits: &[Split],
    u: E,
) -> Res<(Vec<E>, Vec<E>)> {
    let (mut h, top) = (rising(u, &values(claims)), 6 + layout.log_columns());
    let point = bind(tr, top + layout.log_rows(), &mut h)?;
    let slices = tr.read_list(64)?;
    let (bit, column, row) = (&point[..6], &point[6..top], &point[top..]);
    let weight = rising(u, &weights_at(claims, splits, row, column, bit));
    need(weight * mle(&slices, bit) == h, Check::Alignment)?;
    Ok((joined(row, column), slices))
}
/// Runs steps 1 and 2 of Group. Returns the point over rows and columns, and the 64 slices.
fn slices(tr: &mut Reader, layout: &Layout, claims: &[Claim]) -> Res<(Vec<E>, Vec<E>)> {
    let splits = splits(layout, claims)?;
    let u = tr.draw_e();
    if claims.len() == 1 {
        single(tr, &claims[0], &splits[0])
    } else {
        aligned(tr, layout, claims, &splits, u)
    }
}

/// A commitment that the next boundary queries: tree 1, tree 2 or a level's tree.
struct Commitment {
    tree: u8,
    root: Digest,
    /// The count of variables of the table that the rows fold to.
    size: usize,
    log_inv_rate: usize,
    queries: usize,
    /// The count of words in a row, and the weights that fold a row to one value.
    width: usize,
    weights: Vec<E>,
}
impl Commitment {
    /// Returns the log of the count of rows in the tree.
    fn depth(&self) -> usize {
        self.size + self.log_inv_rate
    }
}
/// C1 or C2 after the ring switch and the column rounds of Group.
struct Group {
    /// The point of the slices, over rows then columns.
    rho: Vec<E>,
    /// The point `cp` that the column rounds of step 4 bound.
    column: Vec<E>,
    /// The challenges of the ring switch. Challenge j serves the steps `32 j + 1` to `32 j + 32`.
    switch: [E; 2],
    claim: E,
}
impl Group {
    /// Runs steps 1 to 4 of Group on the claims.
    fn read(tr: &mut Reader, layout: &Layout, claims: &[Claim]) -> Res<Self> {
        let (rho, slices) = slices(tr, layout, claims)?;
        let first = tr.draw_e();
        let switch = [first, tr.draw_e()];
        let mut claim = sums::switch_claim(&switch, &slices);
        let column = bind(tr, layout.log_columns(), &mut claim)?;
        Ok(Self { rho, column, switch, claim })
    }
    /// Returns `eq(cp, k)` for each listed column k, in the order of the words in a row of the tree.
    fn weights(&self, layout: &Layout, slots: usize) -> Vec<E> {
        let (all, listed, mut out) = (eq_table(&self.column), columns(layout, slots), Vec::new());
        for i in 0..listed.len() {
            out.push(all[listed[i]])
        }
        out
    }
    /// The group's commitment, whose code has the given rate and queries.
    fn commitment(
        &self,
        tree: u8,
        root: &Digest,
        layout: &Layout,
        slots: usize,
        code: [usize; 2],
    ) -> Commitment {
        let (weights, size) = (self.weights(layout, slots), layout.log_rows());
        let width = weights.len();
        Commitment { tree, root: *root, size, log_inv_rate: code[0], queries: code[1], width, weights }
    }
    /// Returns the ring switch's weight `RS` at the point of all variables.
    fn weight(&self, point: &[E]) -> E {
        let rows = &point[..self.rho.len() - self.column.len()];
        sums::switch_weight(&self.switch, &self.rho, &joined(rows, &self.column))
    }
}

/// The element of E whose words start at `at`.
fn element(words: &[u64], at: usize) -> E {
    let mut limbs = [0; E::WORDS];
    for l in 0..E::WORDS {
        limbs[l] = words[at + l]
    }
    E(limbs)
}
/// The n elements of E whose words start at `at`.
fn elements(words: &[u64], at: usize, n: usize) -> Vec<E> {
    let mut out = Vec::new();
    for j in 0..n {
        out.push(element(words, at + E::WORDS * j))
    }
    out
}
/// Folds each of `count` rows of elements by the weights.
fn fold_elements(rows: &[u64], count: usize, weights: &[E]) -> Vec<E> {
    let (n, mut out) = (weights.len(), Vec::new());
    for i in 0..count {
        out.push(dot(&elements(rows, E::WORDS * n * i, n), weights))
    }
    out
}
/// The queries of one boundary on one commitment, with the rows and siblings that the proof gives for them.
struct Set {
    to: Commitment,
    queries: Vec<u32>,
    /// The distinct positions, rising; repeated positions share one row.
    distinct: Vec<u32>,
    rows: Vec<u64>,
    siblings: Vec<u64>,
    /// The boundary's challenge `gq`, and its power at this set's last query.
    gamma: E,
    last_power: E,
}
impl Set {
    /// Takes the rows and then the siblings by Hint.
    fn read(tr: &mut Reader, to: Commitment, queries: Vec<u32>, gamma: E, last_power: E) -> Res<Self> {
        let distinct = distinct(&queries);
        let rows = tr.hints(distinct.len() * to.width)?.to_vec();
        let siblings = tr.hints(tree::siblings(to.depth(), &distinct) * DIGEST)?.to_vec();
        Ok(Self { to, queries, distinct, rows, siblings, gamma, last_power })
    }
    /// The folded row of each query.
    fn picked(&self, folded: &[E]) -> Vec<E> {
        let mut out = Vec::new();
        for q in 0..self.queries.len() {
            out.push(folded[place(&self.distinct, self.queries[q])])
        }
        out
    }
    /// Returns what the set adds to the claim: `gq^(t + 1 - q) y_q` summed over its queries.
    ///
    /// A row of tree 1 or tree 2 holds words of K, and a row of a level holds elements of E.
    fn value(&self) -> E {
        let folded = if self.to.tree < LEVEL_0 {
            sums::fold_words(&self.rows, self.distinct.len(), &self.to.weights)
        } else {
            fold_elements(&self.rows, self.distinct.len(), &self.to.weights)
        };
        falling(self.gamma, &self.picked(&folded)) * self.last_power
    }
    /// Returns what the set adds to the weight over its own variables, at the point of all variables.
    ///
    /// Query q contributes `gq^(t + 1 - q) prod_(b<a) (1 + p_b + p_b cm(x_q >> b))`.
    fn weight(&self, point: &[E]) -> E {
        falling(self.gamma, &sums::row_weights(&self.queries, &point[..self.to.size])) * self.last_power
    }
    /// Tells whether the rows and siblings lead to the commitment's root.
    fn opens(&self, start: &Start) -> bool {
        let to = &self.to;
        match tree::root(start, to.tree, to.depth(), &self.distinct, &self.rows, to.width, &self.siblings) {
            Some(root) => root == to.root,
            None => false,
        }
    }
}

/// A level's outside point `zd`, with its boundary's challenge and the count of variables before its fold.
struct Outside {
    gamma: E,
    z: E,
    size: usize,
}
impl Outside {
    /// Returns `gq prod_(b<size) (1 + p_b + p_b zd^(2^(size - 1 - b)))`.
    fn weight(&self, point: &[E]) -> E {
        let (mut product, mut z) = (self.gamma, self.z);
        for j in 0..self.size {
            let p = point[self.size - 1 - j];
            product *= p.plus_one() + p * z;
            z = z.sq()
        }
        product
    }
}
/// What the boundaries have read so far.
struct Opened {
    claim: E,
    /// The count of variables of the running table.
    size: usize,
    /// The challenges of all variables, of which those from `size` on are bound.
    point: Vec<E>,
    sets: Vec<Set>,
    outside: Vec<Outside>,
}
fn drawn_words(tr: &mut Reader, n: usize) -> Vec<u64> {
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(tr.draw())
    }
    out
}
impl Opened {
    fn new(claim: E, size: usize) -> Self {
        Self { claim, size, point: vec![E::ZERO; size], sets: Vec::new(), outside: Vec::new() }
    }
    /// Reads a set whose queries start at number `first` of the boundary, and adds its rows to the claim.
    fn add(
        &mut self,
        tr: &mut Reader,
        to: Commitment,
        words: &[u64],
        first: usize,
        powers: [E; 2],
    ) -> Res<()> {
        let queries = positions_from(words, first, to.queries, to.depth());
        let set = Set::read(tr, to, queries, powers[0], powers[1])?;
        self.claim += set.value();
        self.sets.push(set);
        Ok(())
    }
    /// Grinds, draws the positions and `gq`, and reads the sets. Query q of t takes the power t + 1 - q.
    fn query(&mut self, tr: &mut Reader, bits: u32, first: Commitment, second: Option<Commitment>) -> Res<E> {
        tr.grind(bits)?;
        let (t, more) = match &second {
            Some(c) => (first.queries, c.queries),
            None => (first.queries, 0),
        };
        let words = drawn_words(tr, index_words(t + more));
        let gamma = tr.draw_e();
        let square = gamma.sq();
        self.add(tr, first, &words, 0, [gamma, square * gamma.pow(more as u64)])?;
        if let Some(c) = second {
            self.add(tr, c, &words, t, [gamma, square])?
        }
        Ok(gamma)
    }
    /// Boundary l before the last. It returns the commitment of level l, a row of which lists `listed` elements.
    fn level(
        &mut self,
        tr: &mut Reader,
        (l, v, bits): (usize, Level, u32),
        first: Commitment,
        second: Option<Commitment>,
        listed: usize,
    ) -> Res<Commitment> {
        let root = tr.read_root()?;
        let z = tr.draw_e();
        let value = tr.read_e()?;
        let gamma = self.query(tr, bits, first, second)?;
        self.claim += gamma * value;
        self.outside.push(Outside { gamma, z, size: self.size });
        let size = self.size - v.fold;
        self.size = size;
        bind_at(tr, &mut self.point, size, v.fold, &mut self.claim)?;
        let mut weights = eq_table(&self.point[size..size + v.fold]);
        weights.truncate(listed);
        let (tree, width) = (LEVEL_0 + l as u8, E::WORDS * weights.len());
        Ok(Commitment { tree, root, size, log_inv_rate: v.log_inv_rate, queries: v.queries, width, weights })
    }
    /// The boundaries from number `from` on, before the last.
    fn levels(
        &mut self,
        tr: &mut Reader,
        s: &Schedule,
        from: usize,
        mut next: Commitment,
    ) -> Res<Commitment> {
        for l in from..s.levels.len {
            let v = s.levels.items[l];
            next = self.level(tr, (l, v, s.grinding.items[l]), next, None, 1 << v.fold)?
        }
        Ok(next)
    }
    /// The last boundary, which reads the running table and binds all its variables.
    fn last(&mut self, tr: &mut Reader, s: &Schedule, next: Commitment) -> Res<Vec<E>> {
        let table = tr.read_list(1 << self.size)?;
        self.query(tr, s.grinding.items[s.levels.len], next, None)?;
        bind_at(tr, &mut self.point, 0, self.size, &mut self.claim)?;
        Ok(table)
    }
    /// The first jobs check a set's tree and give its weight; the first sets are those on trees 1 and 2. The last
    /// jobs give the ring switches' weights. `factors` holds b_1, b_2 and be b_2.
    fn job(&self, start: &Start, groups: &[Group], factors: &[E; 3], i: usize) -> (bool, E) {
        if i < self.sets.len() {
            let factor = if i < groups.len() { factors[i] } else { E::ONE };
            (self.sets[i].opens(start), factor * self.sets[i].weight(&self.point))
        } else {
            let g = i - self.sets.len();
            (true, factors[2 * g] * groups[g].weight(&self.point))
        }
    }
    fn outside_weight(&self) -> E {
        let mut sum = E::ZERO;
        for i in 0..self.outside.len() {
            sum += self.outside[i].weight(&self.point)
        }
        sum
    }
    /// Step 4 of Open, and the tests of all trees. There are one or two groups.
    fn close(
        &self,
        start: &Start,
        groups: &[Group],
        factors: &[E; 3],
        last: &[E],
        run: &impl Runner,
    ) -> Res<()> {
        let count = self.sets.len() + groups.len();
        let jobs = spread!(run, count, |i| self.job(start, groups, factors, i));
        need(jobs.len() == count && all_open(&jobs), Check::Root)?;
        let weight = weight_of(&jobs) + self.outside_weight();
        let at = mle(last, &self.point[..self.size]);
        // A zero b_1 would drop tree 1's terms. A zero challenge and a zero G~(p) are refused too.
        need(factors[0] != E::ZERO, Check::BlockChallenge)?;
        need(none_zero(&self.point) && at != E::ZERO && weight * at == self.claim, Check::LastEvaluation)
    }
}
fn all_open(jobs: &[(bool, E)]) -> bool {
    let mut all = true;
    for i in 0..jobs.len() {
        all &= jobs[i].0
    }
    all
}
fn weight_of(jobs: &[(bool, E)]) -> E {
    let mut sum = E::ZERO;
    for i in 0..jobs.len() {
        sum += jobs[i].1
    }
    sum
}
fn none_zero(point: &[E]) -> bool {
    let mut all = true;
    for i in 0..point.len() {
        all &= point[i] != E::ZERO
    }
    all
}
/// Returns `b_1` and `b_2`, which place tree 1's terms and C2's terms in the joined table.
///
/// Variable `m0` picks the block. C2's part lies where it is one and variables `m1` to `m0 - 1` are zero.
fn blocks(point: &[E], c1_size: usize, c2_size: usize) -> [E; 2] {
    let mut second = point[c1_size];
    for b in c2_size..c1_size {
        second *= point[b].plus_one()
    }
    [point[c1_size].plus_one(), second]
}
/// Runs Group on the slot oracle, with `slots` slots in use.
fn slot_oracle(
    tr: &mut Reader,
    pin: &Pin,
    slots: usize,
    root: &Digest,
    claims: &[Claim],
) -> Res<(Group, Commitment)> {
    need(slots >= 1 && slots <= 1 << pin.n, Check::ClassShape)?;
    let layout = pin.layout();
    let group = Group::read(tr, &layout, claims)?;
    let c1 = group.commitment(C1, root, &layout, slots, [pin.opening.log_inv_rate, pin.opening.queries]);
    Ok((group, c1))
}

/// Runs the opening of the slot oracle alone, for the whole and half forms, with `slots` slots in use.
///
/// The whole form brings one claim. The half form brings two: the sample, then link 0.
#[cfg(not(feature = "gf192"))]
pub fn verify(
    tr: &mut Reader,
    pin: &Pin,
    slots: usize,
    root: &Digest,
    claims: &[Claim],
    run: &impl Runner,
) -> Res<()> {
    let expected = if pin.form == Form::Whole { 1 } else { 2 };
    need(claims.len() == expected, Check::ClassShape)?;
    let start = tr.tree_start();
    let (group, c1) = slot_oracle(tr, pin, slots, root, claims)?;
    let mut opened = Opened::new(group.claim, c1.size);
    let next = opened.levels(tr, &pin.opening, 0, c1)?;
    let last = opened.last(tr, &pin.opening, next)?;
    opened.close(&start, &[group], &[E::ONE; 3], &last, run)
}
/// Runs Open on the slot oracle and on C2, each with its root and its claims. C2 joins at boundary 0.
pub(crate) fn verify_joined(
    tr: &mut Reader,
    pin: &RegisteredPin,
    slots: usize,
    roots: &[Digest; 2],
    first: &[Claim],
    second: &[Claim],
    run: &impl Runner,
) -> Res<()> {
    let (s, start) = (&pin.base.opening, tr.tree_start());
    let (group, c1) = slot_oracle(tr, &pin.base, slots, &roots[0], first)?;
    let (layout, code) = (pin.fold_layout(), [pin.folds.log_inv_rate, pin.folds.queries]);
    let folds = Group::read(tr, &layout, second)?;
    let c2 = folds.commitment(C2, &roots[1], &layout, 1 << layout.slot_bits, code);
    let (join, c1_size, c2_size) = (tr.draw_e(), c1.size, c2.size);
    let mut opened = Opened::new(group.claim + join * folds.claim, c1_size + 1);
    // A row of level 0 lists only the elements that the joined table can fill.
    let (step, listed) = ((0, s.levels.items[0], s.grinding.items[0]), pin.first_level_elements());
    let next = opened.level(tr, step, c1, Some(c2), listed)?;
    let next = opened.levels(tr, s, 1, next)?;
    let last = opened.last(tr, s, next)?;
    let [b1, b2] = blocks(&opened.point, c1_size, c2_size);
    opened.close(&start, &[group, folds], &[b1, b2, b2 * join], &last, run)
}

#[cfg(test)]
mod ends;
#[cfg(all(test, feature = "vector"))]
mod tests;
