//! Shares and rests from the draws of a party, by two programs that give the same integers. The first adds each draw
//! to each set that is asked for. The second serves all sets of the listed sizes at once, by sums over subsets.
use crate::Abort;
#[cfg(not(lean))]
use crate::Job;
#[cfg(not(lean))]
use crate::STACK;
use crate::Workers;
use crate::class::Class;
use crate::class::WEIGHT;
use crate::draws::Room;
use crate::draws::Source;
use crate::params;
use crate::part_count;
use crate::points;
use crate::room;
use crate::sets;
use crate::space;
use glaze::key;
use glaze::ring::Int;
use mldsa::ring;
use zeroize::Zeroizing;

#[cfg(feature = "joined")]
pub(crate) mod wide;

/// Draws that a worker makes at a time.
const BATCH: usize = 16;
/// Coefficients that one pass over subsets takes.
const SIDE: usize = 16;
/// The values of one set in a pass, modulo 2^64.
type Line = [u64; SIDE];
/// A vector of integer polynomials.
pub type Long = Zeroizing<Vec<Int>>;

/// Runs work on each item, and gives all results or the first refusal. A job that is not run counts as refused.
#[cfg(not(lean))]
fn each<T: Send, R: Send, W: Workers + ?Sized>(
    workers: &W,
    items: Vec<T>,
    work: &(dyn Fn(T) -> Result<R, Abort> + Sync),
) -> Result<Vec<R>, Abort> {
    let mut out: Vec<Result<R, Abort>> = items.iter().map(|_| Err(Abort::Refused)).collect();
    let mut jobs: Vec<Job> = Vec::with_capacity(out.len());
    for (item, slot) in items.into_iter().zip(out.iter_mut()) {
        jobs.push(Box::new(move || one(work, item, slot)));
    }
    workers.run(jobs);
    out.into_iter().collect()
}

#[cfg(not(lean))]
fn one<T, R>(work: &dyn Fn(T) -> R, item: T, slot: &mut R) {
    ct::wiped!(STACK, { *slot = work(item) })
}

/// `each!(workers, items, |x| value)` gives the value for each item, or the first refusal. The value is one call.
#[cfg(not(lean))]
macro_rules! each {
    ($workers:expr, $items:expr, |$x:ident| $value:expr) => {
        each($workers, $items, &|$x| $value)
    };
}

/// The translation to Lean reads the jobs in turn.
#[cfg(lean)]
macro_rules! each {
    ($workers:expr, $items:expr, |$x:ident| $value:expr) => {{
        let (mut items, mut all, mut refused) = ($items, Vec::new(), None);
        for at in 0..items.len() {
            let $x = core::mem::take(&mut items[at]);
            refused = noted($value, &mut all, refused);
        }
        match refused {
            None => Ok(all),
            Some(first) => Err(first),
        }
    }};
}

/// Keeps a value, and gives the first refusal so far.
#[cfg(lean)]
fn noted<R>(value: Result<R, Abort>, all: &mut Vec<R>, refused: Option<Abort>) -> Option<Abort> {
    match value {
        Ok(value) => {
            all.push(value);
            refused
        }
        Err(now) => Some(refused.unwrap_or(now)),
    }
}

/// The numbers of the parts into which the workers cut the work.
fn numbers(parts: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(parts);
    for w in 0..parts {
        out.push(w);
    }
    out
}

/// The number of parts in which shares and rests are formed: at most one for each eight pieces, rounded up.
fn pass_count(class: &Class, named: usize) -> usize {
    let most = sets::choose(class.n() - 1, class.m() - 1).div_ceil(8);
    part_count(if named > most { most } else { named })
}

/// Part w of count items that are cut into parts.
fn part(count: usize, w: usize, parts: usize) -> (usize, usize) {
    (count * w / parts, count * (w + 1) / parts)
}

/// The rest times D, from Y.
fn rounded(y: u64) -> i64 {
    ((1u64 << (WEIGHT - 1)).wrapping_sub(y) as i64 >> WEIGHT).wrapping_neg()
}

/// Adds the pieces of a batch that party i deals to p, and all of them under their weights to f, modulo q. The vector
/// p stands first.
fn carry(source: &Source, factors: &[u32], others: &[u32], drawn: &[gauss::Poly], to: &mut [Int]) {
    let (polys, i) = (source.class.polys(), source.i);
    for x in 0..others.len() {
        let holders = sets::with(i, others[x]);
        let (dealt, weight) =
            (sets::dealer(source.class.n(), holders) == i, points::weight(factors, holders));
        let piece = &drawn[polys * x..polys * (x + 1)];
        add_times(&mut to[..polys], dealt as i64, piece);
        add_times(&mut to[polys..], weight as i64, piece);
    }
    settle(&mut to[polys..]);
}

/// Adds a multiple of short polynomials, modulo 2^64.
fn add_times(to: &mut [Int], by: i64, from: &[gauss::Poly]) {
    for j in 0..to.len() {
        for c in 0..256 {
            to[j][c] = to[j][c].wrapping_add((from[j][c] as i64).wrapping_mul(by));
        }
    }
}

/// Reduces modulo q.
fn settle(x: &mut [Int]) {
    for j in 0..x.len() {
        for c in 0..256 {
            x[j][c] = ring::reduce_signed(x[j][c]) as i64;
        }
    }
}

/// For each other party, the sum modulo 2^32 of the draws of all sets that hold it, and last the noise of the party alone.
pub type Common = Zeroizing<Vec<gauss::Poly>>;

/// Adds each draw of a batch to the sum of each of its other members.
fn tally(polys: usize, batch: &[u32], drawn: &[gauss::Poly], to: &mut [gauss::Poly]) {
    let alone = 1 << (to.len() / polys - 1);
    for x in 0..batch.len() {
        let mut left = if batch[x] == 0 { alone } else { batch[x] };
        while left != 0 {
            let at = left.trailing_zeros() as usize * polys;
            add_short(&mut to[at..at + polys], &drawn[polys * x..polys * (x + 1)]);
            left &= left - 1;
        }
    }
}

fn add_short(to: &mut [gauss::Poly], from: &[gauss::Poly]) {
    for j in 0..to.len() {
        for c in 0..256 {
            to[j][c] = to[j][c].wrapping_add(from[j][c]);
        }
    }
}

fn add_long(to: &mut [Int], from: &[Int]) {
    for j in 0..to.len() {
        for c in 0..256 {
            to[j][c] = to[j][c].wrapping_add(from[j][c]);
        }
    }
}

/// The sums over all draws that both programs form.
pub struct Totals {
    /// The vectors p and f.
    pub carried: Long,
    /// The common sums.
    pub common: Common,
}

impl Totals {
    fn new(class: &Class) -> Result<Totals, Abort> {
        let carried = room(2 * class.polys(), [0i64; 256])?;
        Ok(Totals { carried, common: room(class.n() * class.polys(), [0i32; 256])? })
    }

    fn add(&mut self, other: &Totals) {
        add_long(&mut self.carried, &other.carried);
        add_short(&mut self.common, &other.common);
    }
}

/// What all workers read: the sets of each level, the factors of the weights and the count of parts.
struct Plan {
    levels: Vec<Vec<u32>>,
    factors: Vec<u32>,
    parts: usize,
}

impl Plan {
    fn new(source: &Source, parts: usize) -> Plan {
        let mut levels = Vec::with_capacity(source.class.m());
        for a in 0..source.class.m() {
            levels.push(sets::subsets(source.class.n() - 1, a));
        }
        Plan { levels, factors: points::factors(source.class.n(), source.i), parts }
    }

    /// The sets of level a that fall to part w.
    fn sets(&self, a: usize, w: usize) -> &[u32] {
        let (from, to) = part(self.levels[a].len(), w, self.parts);
        &self.levels[a][from..to]
    }

    /// The number of all sets that fall to part w.
    fn count(&self, w: usize) -> usize {
        let mut count = 0;
        for a in 0..self.levels.len() {
            count += self.sets(a, w).len();
        }
        count
    }

    /// The place at which the sets of each part begin, if the parts stand in turn, and the number of all sets.
    fn starts(&self) -> (Vec<usize>, usize) {
        let (mut out, mut next) = (Vec::with_capacity(self.parts), 0);
        for w in 0..self.parts {
            out.push(next);
            next += self.count(w);
        }
        (out, next)
    }
}

/// The memory of a worker: a batch of draws and the sums over its draws.
struct Worker {
    batch: Zeroizing<Vec<gauss::Poly>>,
    scratch: Room,
    totals: Totals,
}

impl Worker {
    fn new(source: &Source) -> Result<Worker, Abort> {
        let (batch, scratch) = (room(BATCH * source.class.polys(), [0i32; 256])?, source.scratch()?);
        Ok(Worker { batch, scratch, totals: Totals::new(&source.class)? })
    }

    /// Makes the draws of a batch of level a.
    fn make(&mut self, source: &Source, seeds: &[u8], a: usize, batch: &[u32]) -> Result<(), Abort> {
        if source.draw(seeds, a, batch, &mut self.scratch, &mut self.batch) {
            Ok(())
        } else {
            Err(Abort::Own)
        }
    }

    /// Adds the batch to the sums over all draws, and to the common sums last.
    fn count(&mut self, source: &Source, factors: &[u32], a: usize, batch: &[u32]) {
        if a + 1 == source.class.m() {
            carry(source, factors, batch, &self.batch, &mut self.totals.carried);
        }
        #[cfg(test)]
        tests::slip_piece(source, a, batch, &mut self.batch, 9);
        tally(source.class.polys(), batch, &self.batch, &mut self.totals.common);
        #[cfg(test)]
        tests::slip_piece(source, a, batch, &mut self.batch, 0);
    }

    /// Makes the draws of a batch of level a, and adds them to the sums.
    fn draw(
        &mut self,
        source: &Source,
        seeds: &[u8],
        factors: &[u32],
        a: usize,
        batch: &[u32],
    ) -> Result<(), Abort> {
        self.make(source, seeds, a, batch)?;
        self.count(source, factors, a, batch);
        Ok(())
    }
}

/// What the first program gives.
pub struct Direct {
    /// For each set the share and then the rest, both times D.
    sums: Long,
    polys: usize,
    /// The sums over all draws.
    pub totals: Totals,
}

impl Direct {
    /// The share in the set at this place.
    pub fn share(&self, x: usize) -> &[Int] {
        &self.sums[2 * x * self.polys..(2 * x + 1) * self.polys]
    }

    /// The rest in the set at this place.
    pub fn rest(&self, x: usize) -> &[Int] {
        &self.sums[(2 * x + 1) * self.polys..(2 * x + 2) * self.polys]
    }
}

/// The sets that are asked for: the idle parties of each, and the place of its size with the weights of each size.
struct Asked {
    idle: Vec<u32>,
    sized: Vec<usize>,
    tables: Vec<Vec<Vec<i64>>>,
}

impl Asked {
    fn new(source: &Source, asked: &[u32]) -> Result<Asked, Abort> {
        let (class, n) = (&source.class, source.class.n() - 1);
        let (mut idle, sized) = (space(asked.len())?, places(&class.sizes, asked)?);
        for x in 0..asked.len() {
            idle.push(sets::without(source.i, !asked[x]) & ((1 << n) - 1));
        }
        let mut tables = Vec::with_capacity(class.sizes.len());
        for x in 0..class.sizes.len() {
            tables.push(class.table(class.sizes[x]));
        }
        Ok(Asked { idle, sized, tables })
    }
}

/// The place of the size of each set.
fn places(sizes: &[usize], asked: &[u32]) -> Result<Vec<usize>, Abort> {
    let mut out = space(asked.len())?;
    for x in 0..asked.len() {
        out.push(place(sizes, sets::size(asked[x]))?);
    }
    Ok(out)
}

/// The place of a listed size.
fn place(sizes: &[usize], size: usize) -> Result<usize, Abort> {
    for x in 0..sizes.len() {
        if sizes[x] == size {
            return Ok(x);
        }
    }
    Err(Abort::Refused)
}

/// The shares and rests that a party keeps. The pass takes each set twice, on sums of its own, so that a passing fault
/// in one of them shows as a difference.
pub fn direct<W: Workers + ?Sized>(
    source: &Source,
    seeds: &[u8],
    asked: &[u32],
    workers: &W,
) -> Result<Direct, Abort> {
    let mut twice = space(2 * asked.len())?;
    twice.extend_from_slice(asked);
    twice.extend_from_slice(asked);
    let (sums, totals) = summed(source, seeds, &twice, workers)?;
    let half = sums.len() / 2;
    // Rounding drops the low bits of Y, so the halves are compared before it too.
    if !equal(&sums[..half], &sums[half..]) {
        return Err(Abort::Own);
    }
    let mut made = ended(source, twice.len(), sums, totals);
    if !equal(&made.sums[..half], &made.sums[half..]) {
        return Err(Abort::Own);
    }
    made.sums.truncate(half);
    Ok(made)
}

/// Whether two vectors of one length are equal, with no early exit. The answer is opened.
fn equal(a: &[Int], b: &[Int]) -> bool {
    let mut d = 0;
    for j in 0..a.len() {
        for c in 0..256 {
            d |= a[j][c] ^ b[j][c];
        }
    }
    ct::open(core::hint::black_box(d) == 0)
}

/// One pass over all draws, for these signer sets, each of a listed size and with the party.
pub fn once<W: Workers + ?Sized>(
    source: &Source,
    seeds: &[u8],
    asked: &[u32],
    workers: &W,
) -> Result<Direct, Abort> {
    let (sums, totals) = summed(source, seeds, asked, workers)?;
    Ok(ended(source, asked.len(), sums, totals))
}

/// The share and Y of each set, with the sums over all draws.
fn summed<W: Workers + ?Sized>(
    source: &Source,
    seeds: &[u8],
    asked: &[u32],
    workers: &W,
) -> Result<(Long, Totals), Abort> {
    let plan = Plan::new(source, pass_count(&source.class, workers.count()));
    let sets = Asked::new(source, asked)?;
    let parts = each!(workers, numbers(plan.parts), |w| direct_part(source, seeds, &plan, &sets, w))?;
    #[cfg(test)]
    let parts = tests::slipped(&source.class, parts);
    joined(parts)
}

/// The shares and rests of this many sets, from their sums.
fn ended(source: &Source, count: usize, mut sums: Long, mut totals: Totals) -> Direct {
    let polys = source.class.polys();
    for x in 0..count {
        round(&mut sums[(2 * x + 1) * polys..(2 * x + 2) * polys]);
        #[cfg(feature = "joined")]
        if source.class.list.joined().is_some() {
            crate::joined::centre(&mut sums[2 * x * polys..(2 * x + 1) * polys]);
        }
        #[cfg(test)]
        if x == 0 {
            sums[0][0] += source.class.slips(4) as i64;
            sums[polys][0] += source.class.slips(8) as i64;
        }
    }
    #[cfg(test)]
    if count > 0 {
        sums[2 * count * polys - 1][255] += source.class.slips(7) as i64;
    }
    settle(&mut totals.carried[polys..]);
    Direct { sums, polys, totals }
}

/// The job of worker w: for each set the sums of its draws in the share and in Y.
fn direct_part(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    asked: &Asked,
    w: usize,
) -> Result<(Long, Totals), Abort> {
    let (class, count) = (&source.class, asked.idle.len());
    let (m, polys) = (class.m(), class.polys());
    let mut out = room(2 * count * polys, [0i64; 256])?;
    let (mut sums, mut worker) = (room(count * m * polys, [0i32; 256])?, Worker::new(source)?);
    #[cfg(feature = "joined")]
    if class.list.grid() > 0 {
        wide::direct_part(source, seeds, plan, asked, w, &mut worker, &mut sums, &mut out)?;
        return Ok((out, worker.totals));
    }
    for a in 0..m {
        gathered(source, seeds, plan, &asked.idle, a, w, &mut worker, &mut sums)?;
        for x in 0..count {
            let own = &mut sums[x * m * polys..(x + 1) * m * polys];
            fold(
                class,
                a,
                &asked.tables[asked.sized[x]][a],
                own,
                &mut out[2 * x * polys..2 * (x + 1) * polys],
            );
        }
    }
    Ok((out, worker.totals))
}

/// The draws of level a that fall to worker w, gathered for each set. The common sums read a batch last, so that agree
/// and drawn cover the values that were gathered.
fn gathered(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    idle: &[u32],
    a: usize,
    w: usize,
    worker: &mut Worker,
    sums: &mut [gauss::Poly],
) -> Result<(), Abort> {
    let sets = plan.sets(a, w);
    for at in 0..sets.len().div_ceil(BATCH) {
        let batch = &sets[BATCH * at..sets.len().min(BATCH * (at + 1))];
        worker.make(source, seeds, a, batch)?;
        gather(&source.class, idle, batch, &worker.batch, sums);
        worker.count(source, &plan.factors, a, batch);
    }
    Ok(())
}

/// The sums over all workers.
fn joined(mut parts: Vec<(Long, Totals)>) -> Result<(Long, Totals), Abort> {
    let mut sum = parts.pop().ok_or(Abort::Refused)?;
    for w in 0..parts.len() {
        add_long(&mut sum.0, &parts[w].0);
        sum.1.add(&parts[w].1);
    }
    Ok(sum)
}

/// Turns Y into the rest.
fn round(x: &mut [Int]) {
    for j in 0..x.len() {
        for c in 0..256 {
            x[j][c] = rounded(x[j][c] as u64);
        }
    }
}

/// Adds each draw to the sum of its count of idle holders, by set. Off the grid a level's sum fits 32 bits.
fn gather(class: &Class, idle: &[u32], batch: &[u32], drawn: &[gauss::Poly], sums: &mut [gauss::Poly]) {
    let polys = class.polys();
    #[cfg(test)]
    if !idle.is_empty() {
        sums[0][0] += class.slips(6);
    }
    for s in 0..idle.len() {
        for x in 0..batch.len() {
            let at = (s * class.m() + sets::size(batch[x] & idle[s])) * polys;
            add_short(&mut sums[at..at + polys], &drawn[polys * x..polys * (x + 1)]);
        }
    }
}

/// Moves the sums of level a into the share and into Y of one set.
fn fold(class: &Class, a: usize, weights: &[i64], sums: &mut [gauss::Poly], out: &mut [Int]) {
    let (polys, last) = (class.polys(), a + 1 == class.m());
    #[cfg(test)]
    if last {
        sums[0][0] += class.slips(1);
    }
    for idle in 0..weights.len() {
        let split = if last { class.scale() / (class.m() - idle) as i64 } else { 0 };
        add_times(&mut out[..polys], split, &sums[idle * polys..(idle + 1) * polys]);
        add_times(&mut out[polys..], weights[idle], &sums[idle * polys..(idle + 1) * polys]);
        for j in idle * polys..(idle + 1) * polys {
            sums[j] = [0; 256];
        }
    }
}

/// Whether a rest passes the key check at each listed row of this size.
pub fn passes(class: &Class, size: usize, rest: &[Int]) -> bool {
    #[cfg(test)]
    let by = if class.stretch == 0 { 1000 } else { class.stretch };
    #[cfg(test)]
    let rest = &rest.iter().map(|p| p.map(|x| x * by / 1000)).collect::<Vec<_>>()[..];
    #[cfg(feature = "joined")]
    if class.list.grid() > 0 {
        return crate::joined::passes(class, size, rest);
    }
    let rest = key::Rest { x: rest.to_vec(), scale: class.scale() };
    let mut good = true;
    for x in 0..class.rows.len() {
        if class.rows[x].signers == size {
            good = good && fits(&class.rows[x], &rest);
            #[cfg(feature = "joined")]
            {
                good = good && !crate::joined::thin(&class.rows[x], &rest);
            }
        }
    }
    good
}

fn fits(row: &params::Row, rest: &key::Rest) -> bool {
    key::design(row, &params::derive(row), rest).is_ok()
}

/// The key check on the rests of the first program.
pub fn check<W: Workers + ?Sized>(
    class: &Class,
    asked: &[u32],
    made: &Direct,
    workers: &W,
) -> Result<(), Abort> {
    let parts = part_count(workers.count());
    each!(workers, numbers(parts), |w| check_part(class, asked, made, part(asked.len(), w, parts)))?;
    Ok(())
}

fn check_part(class: &Class, asked: &[u32], made: &Direct, ends: (usize, usize)) -> Result<(), Abort> {
    for x in ends.0..ends.1 {
        if !passes(class, sets::size(asked[x]), made.rest(x)) {
            return Err(Abort::Own);
        }
    }
    Ok(())
}

fn add(to: &mut Line, from: &Line) {
    for c in 0..SIDE {
        to[c] = to[c].wrapping_add(from[c]);
    }
}

/// The terms t_c for which the sum of C(j, c) t_c over c is the weight at j.
fn terms(weights: &[i64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(weights.len());
    for j in 0..weights.len() {
        out.push(weights[j] as u64);
    }
    for c in 1..out.len() {
        for down in 0..out.len() - c {
            let j = out.len() - 1 - down;
            out[j] = out[j].wrapping_sub(out[j - 1]);
        }
    }
    out
}

fn clear(table: &mut [Line]) {
    for x in 0..table.len() {
        table[x] = [0; SIDE];
    }
}

/// Some coefficients of all draws, by worker and then by level. Each fits 16 bits.
type Shorts = Zeroizing<Vec<Short>>;
type Short = [i16; SIDE];
/// The lines of a table.
type Lines = Zeroizing<Vec<Line>>;

/// The memory of a pass: a table for the draws of a level, and one for each listed size.
struct Memory {
    level: Lines,
    sums: Vec<Lines>,
}

/// The lines of a table among r parties, for each a below m.
fn counts(r: usize, m: usize) -> Vec<usize> {
    let (mut out, mut sum) = (Vec::with_capacity(m), 0);
    for a in 0..m {
        sum += sets::choose(r, a);
        out.push(sum);
    }
    out
}

/// The line of a set in the table for a among n parties.
fn line(lines: &[Vec<usize>], n: usize, set: u32, a: usize) -> u32 {
    let (mut out, mut left) = (0, a);
    for p in 0..n {
        if set >> p & 1 == 1 {
            out += lines[n - p - 1][left];
            left -= 1;
        }
    }
    out as u32
}

fn lines_of(lines: &[Vec<usize>], n: usize, sets: &[u32], a: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(sets.len());
    for x in 0..sets.len() {
        out.push(line(lines, n, sets[x], a));
    }
    out
}

/// The terms of each level, for one size.
fn terms_of(class: &Class, size: usize) -> Vec<Vec<u64>> {
    let (table, mut out) = (class.table(size), Vec::with_capacity(class.m()));
    for a in 0..table.len() {
        out.push(terms(&table[a]));
    }
    out
}

/// Writes draws to their lines.
fn put(at: &[u32], drawn: &[Short], table: &mut [Line]) {
    for x in 0..at.len() {
        for c in 0..SIDE {
            table[at[x] as usize][c] = drawn[x][c] as u64;
        }
    }
}

/// The second program. A table has a line for each set of at most a among r parties: first the sets without the first
/// party, then those with it, each part in the same order for the parties after it.
struct Tables {
    n: usize,
    /// The lines of a table, by r and a.
    lines: Vec<Vec<usize>>,
    /// For each level a, the line of each set of a parties in the table for a.
    at: Vec<Vec<u32>>,
    /// For each listed size, the count of idle parties and the terms by level.
    terms: Vec<(usize, Vec<Vec<u64>>)>,
}

impl Tables {
    fn new(class: &Class, levels: &[Vec<u32>]) -> Tables {
        let n = class.n() - 1;
        let mut lines = Vec::with_capacity(n + 1);
        for r in 0..n + 1 {
            lines.push(counts(r, class.m()));
        }
        let (mut at, mut terms) = (Vec::with_capacity(levels.len()), Vec::with_capacity(class.sizes.len()));
        for a in 0..levels.len() {
            at.push(lines_of(&lines, n, &levels[a], a));
        }
        for x in 0..class.sizes.len() {
            terms.push((class.n() - class.sizes[x], terms_of(class, class.sizes[x])));
        }
        Tables { n, lines, at, terms }
    }

    /// Adds the lines of equal sets, between a table for a and a table for a - 1 among r parties.
    fn pair(&self, more: &mut [Line], fewer: &mut [Line], r: usize, a: usize, to_more: bool) {
        if a > r || a == 1 {
            for x in 0..fewer.len() {
                if to_more {
                    add(&mut more[x], &fewer[x]);
                } else {
                    add(&mut fewer[x], &more[x]);
                }
            }
        } else {
            let (more_without, more_with) = more.split_at_mut(self.lines[r - 1][a]);
            let (fewer_without, fewer_with) = fewer.split_at_mut(self.lines[r - 1][a - 1]);
            self.pair(more_without, fewer_without, r - 1, a, to_more);
            self.pair(more_with, fewer_with, r - 1, a - 1, to_more);
        }
    }

    /// One party at a time, each set gathers the lines of the sets that hold it, or with down set of its subsets.
    fn sum(&self, table: &mut [Line], r: usize, a: usize, down: bool) {
        if r > 0 && a > 0 {
            let (without, with) = table.split_at_mut(self.lines[r - 1][a]);
            self.pair(without, with, r - 1, a, !down);
            self.sum(without, r - 1, a, down);
            self.sum(with, r - 1, a - 1, down);
        }
    }

    /// Adds the lines of a table for a to those of equal sets in a table for e, each times the term of its size.
    fn weigh(&self, to: &mut [Line], from: &[Line], r: usize, e: usize, a: usize, terms: &[u64]) {
        if r == 0 || e == 0 || a == 0 {
            for c in 0..SIDE {
                to[0][c] = to[0][c].wrapping_add(terms[0].wrapping_mul(from[0][c]));
            }
        } else {
            let (without, with) = to.split_at_mut(self.lines[r - 1][e]);
            let cut = self.lines[r - 1][a];
            self.weigh(without, &from[..cut], r - 1, e, a, terms);
            self.weigh(with, &from[cut..], r - 1, e - 1, a - 1, &terms[1..]);
        }
    }

    /// One pass, on some coefficients of all draws, where those of worker w begin at starts[w]. It gives these
    /// coefficients of each rest times D, for each listed size in the order of the idle sets. Each fits 32 bits.
    fn pass(&self, drawn: &[Short], starts: &[usize], memory: &mut Memory) -> Result<Vec<Slice>, Abort> {
        for x in 0..memory.sums.len() {
            clear(&mut memory.sums[x]);
        }
        let mut next = starts.to_vec();
        for a in 0..self.at.len() {
            self.level(a, drawn, &mut next, memory);
        }
        let mut out = Vec::with_capacity(memory.sums.len());
        for x in 0..memory.sums.len() {
            out.push(self.rests(self.terms[x].0, &mut memory.sums[x])?);
        }
        Ok(out)
    }

    /// Adds the draws of level a to the table of each size. The draws of worker w begin at next[w].
    fn level(&self, a: usize, drawn: &[Short], next: &mut [usize], memory: &mut Memory) {
        let table = &mut memory.level[..self.lines[self.n][a]];
        clear(table);
        for w in 0..next.len() {
            let (from, to) = part(self.at[a].len(), w, next.len());
            put(&self.at[a][from..to], &drawn[next[w]..], table);
            next[w] += to - from;
        }
        self.sum(table, self.n, a, false);
        for x in 0..memory.sums.len() {
            self.weigh(&mut memory.sums[x], table, self.n, self.terms[x].0, a, &self.terms[x].1[a]);
        }
    }

    /// The rests of the sets with this many idle parties, from their table.
    fn rests(&self, idle: usize, sums: &mut [Line]) -> Result<Slice, Abort> {
        self.sum(sums, self.n, idle, true);
        let mut rests = room(self.at[idle].len(), [0i32; SIDE])?;
        for h in 0..self.at[idle].len() {
            for c in 0..SIDE {
                rests[h][c] = rounded(sums[self.at[idle][h] as usize][c]) as i32;
            }
        }
        Ok(rests)
    }

    fn memory(&self) -> Result<Memory, Abort> {
        let level = room(self.lines[self.n][self.at.len() - 1], [0; SIDE])?;
        let mut sums = Vec::with_capacity(self.terms.len());
        for x in 0..self.terms.len() {
            sums.push(room(self.lines[self.n][self.terms[x].0], [0; SIDE])?);
        }
        Ok(Memory { level, sums })
    }

    /// The job of a worker: the rests of some groups of coefficients. Each group of draws is dropped once it has given
    /// its rests.
    fn passes(&self, mut groups: Vec<Shorts>, starts: &[usize]) -> Result<Vec<Vec<Slice>>, Abort> {
        let mut out = Vec::with_capacity(groups.len());
        if groups.is_empty() {
            return Ok(out);
        }
        let mut memory = self.memory()?;
        for s in 0..groups.len() {
            let group = core::mem::take(&mut groups[s]);
            out.push(self.pass(&group, starts, &mut memory)?);
        }
        Ok(out)
    }
}

/// Some coefficients of the rests of all sets of one size.
type Slice = Zeroizing<Vec<[i32; SIDE]>>;

/// What the second program gives: for each group of coefficients and each listed size a slice, and the sums
/// over all draws.
pub struct All {
    slices: Vec<Vec<Slice>>,
    /// The sums over all draws.
    pub totals: Totals,
}

impl All {
    /// The rest times D for the listed size at place x and its idle set at place h.
    fn rest(&self, x: usize, h: usize, out: &mut [Int]) {
        for s in 0..self.slices.len() {
            for c in 0..SIDE {
                out[s * SIDE / 256][s * SIDE % 256 + c] = self.slices[s][x][h][c] as i64;
            }
        }
    }

    /// All rests, by size and then in the order of the idle sets.
    #[cfg(feature = "lab")]
    pub fn list(&self, class: &Class) -> Result<Long, Abort> {
        let (mut out, mut rest) = (Zeroizing::new(Vec::new()), room(class.polys(), [0i64; 256])?);
        for x in 0..class.sizes.len() {
            for h in 0..self.slices[0][x].len() {
                self.rest(x, h, &mut rest);
                out.extend_from_slice(&rest);
            }
        }
        Ok(out)
    }

    /// The key check on all rests.
    pub fn check<W: Workers + ?Sized>(&self, class: &Class, workers: &W) -> Result<(), Abort> {
        let parts = part_count(workers.count());
        each!(workers, numbers(parts), |w| self.check_part(class, w, parts))?;
        Ok(())
    }

    fn check_part(&self, class: &Class, w: usize, parts: usize) -> Result<(), Abort> {
        let mut rest = room(class.polys(), [0i64; 256])?;
        for x in 0..class.sizes.len() {
            self.check_size(class, x, part(self.slices[0][x].len(), w, parts), &mut rest)?;
        }
        Ok(())
    }

    fn check_size(
        &self,
        class: &Class,
        x: usize,
        ends: (usize, usize),
        rest: &mut [Int],
    ) -> Result<(), Abort> {
        for h in ends.0..ends.1 {
            self.rest(x, h, rest);
            if !passes(class, class.sizes[x], rest) {
                return Err(Abort::Own);
            }
        }
        Ok(())
    }
}

/// Draws all values once, keeps them in 16 or 32 bits by groups of coefficients, and turns these into rests.
pub fn all<W: Workers + ?Sized>(source: &Source, seeds: &[u8], workers: &W) -> Result<All, Abort> {
    #[cfg(feature = "joined")]
    if !wide::short(&source.class) {
        return wide::all(source, seeds, workers);
    }
    let (plan, polys) = (Plan::new(source, pass_count(&source.class, workers.count())), source.class.polys());
    let (starts, count) = plan.starts();
    let mut kept = blocks(polys * 256 / SIDE, count)?;
    let sums = keep_all(source, seeds, &plan, &starts, &mut kept, workers)?;
    let mut totals = Totals::new(&source.class)?;
    for w in 0..sums.len() {
        totals.add(&sums[w]);
    }
    settle(&mut totals.carried[polys..]);
    let (tables, runs) = (Tables::new(&source.class, &plan.levels), regroup(&mut kept, plan.parts));
    let mut made = each!(workers, runs, |run| tables.passes(run, &starts))?;
    let mut slices = Vec::with_capacity(polys * 256 / SIDE);
    for w in 0..made.len() {
        slices.append(&mut made[w]);
    }
    Ok(All { slices, totals })
}

/// The places of one worker in a group.
#[cfg(not(lean))]
type Places<'a> = &'a mut [Short];

/// Gives each worker its places in each group, and the sums over its draws.
#[cfg(not(lean))]
fn keep_all<W: Workers + ?Sized>(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    starts: &[usize],
    kept: &mut [Shorts],
    workers: &W,
) -> Result<Vec<Totals>, Abort> {
    let mut items: Vec<(usize, Vec<Places>)> = Vec::with_capacity(plan.parts);
    for w in 0..plan.parts {
        items.push((w, space(kept.len())?));
    }
    for group in kept.iter_mut() {
        let mut left = &mut group[..];
        for w in (0..plan.parts).rev() {
            let (before, own) = left.split_at_mut(starts[w]);
            items[w].1.push(own);
            left = before;
        }
    }
    each(workers, items, &|(w, mut places)| kept_part(source, seeds, plan, w, &mut places, 0))
}

/// The translation to Lean gives each job in turn the whole groups, and the place at which its draws begin.
#[cfg(lean)]
type Places = Shorts;

#[cfg(lean)]
fn keep_all<W: Workers + ?Sized>(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    starts: &[usize],
    kept: &mut [Shorts],
    _workers: &W,
) -> Result<Vec<Totals>, Abort> {
    each!(_workers, numbers(plan.parts), |w| kept_part(source, seeds, plan, w, kept, starts[w]))
}

/// The job of worker w: it keeps its draws from place start on.
fn kept_part(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    w: usize,
    kept: &mut [Places],
    start: usize,
) -> Result<Totals, Abort> {
    let (mut worker, mut next) = (Worker::new(source)?, start);
    for a in 0..plan.levels.len() {
        kept_level(source, seeds, plan, a, w, &mut worker, kept, next)?;
        next += plan.sets(a, w).len();
    }
    Ok(worker.totals)
}

/// Room for count draws in each group.
fn blocks(groups: usize, count: usize) -> Result<Vec<Shorts>, Abort> {
    let mut out = Vec::with_capacity(groups);
    for _ in 0..groups {
        out.push(room(count, [0i16; SIDE])?);
    }
    Ok(out)
}

/// The draws of level a that fall to worker w, kept from place next on.
fn kept_level(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    a: usize,
    w: usize,
    worker: &mut Worker,
    kept: &mut [Places],
    next: usize,
) -> Result<(), Abort> {
    let sets = plan.sets(a, w);
    for at in 0..sets.len().div_ceil(BATCH) {
        let (from, to) = (BATCH * at, sets.len().min(BATCH * (at + 1)));
        worker.draw(source, seeds, &plan.factors, a, &sets[from..to])?;
        keep(source.class.polys(), &worker.batch, kept, next + from, next + to);
    }
    Ok(())
}

/// Writes a batch to these places of each group.
fn keep(polys: usize, drawn: &[gauss::Poly], kept: &mut [Places], from: usize, to: usize) {
    for s in 0..kept.len() {
        shorten(polys, s, drawn, &mut kept[s][from..to]);
    }
}

/// Writes group s of the coefficients of a batch.
fn shorten(polys: usize, s: usize, drawn: &[gauss::Poly], to: &mut [Short]) {
    for x in 0..to.len() {
        for c in 0..SIDE {
            to[x][c] = drawn[polys * x + s * SIDE / 256][s * SIDE % 256 + c] as i16;
        }
    }
}

/// Moves the groups into one run for each worker.
fn regroup(kept: &mut [Shorts], parts: usize) -> Vec<Vec<Shorts>> {
    let mut runs = Vec::with_capacity(parts);
    for w in 0..parts {
        let (from, to) = part(kept.len(), w, parts);
        let mut run = Vec::with_capacity(to - from);
        for s in from..to {
            run.push(core::mem::take(&mut kept[s]));
        }
        runs.push(run);
    }
    runs
}

#[cfg(test)]
mod tests;
