//! The check in the ring over 2^n. The 256 lanes of a group in one plane are the coefficients of an element. A row
//! modulo a lower power of two has its factor in the weight of its group. Steps with large frames are not inlined, so
//! that these frames do not add up beyond the stack that a run wipes.
use super::Entry;
use super::add_entries;
use crate::lam;
use crate::lam::Lam;
use crate::lam::Poly;
use crate::lam::Spread;
use crate::lam::Sum;
use crate::lam::Word;
use crate::lam::add_products;
use crate::lam::eight;
use crate::lam::eight::Eight;
use crate::lam::eight::Lanes;
use crate::lam::eight::Long;
use crate::lam::eight::Room;
use crate::lam::planes;
use crate::program::Folds;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Wire;
use crate::rule;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// A party's points of the claim. While there are entries, x and y hold the whole products alone.
pub struct Side<W: Word> {
    n: usize,
    e: Small,
    powers: Vec<Poly<W>>,
    weights: Vec<Poly<W>>,
    entries: Vec<Entry>,
    x: Vec<Poly<W>>,
    y: Vec<Poly<W>>,
    z: Poly<W>,
    /// The weighted sums of the rows in the slots from 1 on.
    others: Vec<Poly<W>>,
}

impl<W: Word> Drop for Side<W> {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
        self.others.zeroize();
    }
}

/// Groups with at most this many lanes are weighed lane by lane.
const SHORT: usize = 64;

/// Weighted sums of planes in one slot. Lane j of long sums plane j mod m, and groups wait until all lanes are full.
struct Sums<W: Word> {
    long: Vec<Long<W>>,
    short: Vec<[W; 512]>,
    /// The weights and the planes that wait, and their number.
    waiting: Vec<Eight<W>>,
    full: usize,
}

impl<W: Word> Drop for Sums<W> {
    fn drop(&mut self) {
        self.long.zeroize();
        self.short.zeroize();
        self.waiting.zeroize();
    }
}

impl<W: Word> Sums<W> {
    #[inline(never)]
    fn new(m: usize) -> Sums<W> {
        let (long, short) = (vec![[Lanes::default(); 512]; 1], vec![[W::default(); 512]; m]);
        Sums { long, short, waiting: vec![lam::zero(); 2], full: 0 }
    }

    fn add(&mut self, room: &mut Room<W>, weight: &Poly<W>, rows: &[Poly<W>], lanes: usize) {
        if lanes <= SHORT {
            add_short(&mut self.short, weight, rows, lanes);
        } else {
            wait(&mut self.waiting, self.full, weight, rows);
            self.full += rows.len();
            self.flush(room);
        }
    }

    /// Forms the products that wait, once all lanes are full.
    fn flush(&mut self, room: &mut Room<W>) {
        if self.full == 8 {
            room.add(&mut self.long[0], &self.waiting[0], &self.waiting[1]);
            self.full = 0;
        }
    }

    #[inline(never)]
    fn total(&mut self, room: &mut Room<W>, powers: &[Poly<W>]) -> Poly<W> {
        clear_from(&mut self.waiting[0], self.full);
        room.add(&mut self.long[0], &self.waiting[0], &self.waiting[1]);
        let (mut parts, mut long) = (reduce_all(&self.short), lam::reduce(&self.long[0]));
        add_lanes(&mut parts, &long);
        let out = lam::dot(powers, &parts);
        parts.zeroize();
        long.zeroize();
        out
    }
}

/// Adds the weight times the first lanes of each plane, lane by lane.
fn add_short<W: Word>(short: &mut [[W; 512]], weight: &Poly<W>, rows: &[Poly<W>], lanes: usize) {
    for c in 0..rows.len() {
        for a in 0..lanes {
            lam::add_scaled(&mut short[c][a..], weight, rows[c][a]);
        }
    }
}

/// Puts the planes, each with the weight, into the lanes from full on.
fn wait<W: Word>(waiting: &mut [Eight<W>], full: usize, weight: &Poly<W>, rows: &[Poly<W>]) {
    for c in 0..rows.len() {
        eight::put(&mut waiting[0], full + c, weight);
        eight::put(&mut waiting[1], full + c, &rows[c]);
    }
}

/// Writes zeros into the lanes from full on.
fn clear_from<W: Word>(to: &mut Eight<W>, full: usize) {
    for j in full..8 {
        eight::put(to, j, &lam::zero());
    }
}

fn reduce_all<W: Word>(short: &[[W; 512]]) -> Vec<Poly<W>> {
    let mut out = Vec::with_capacity(short.len());
    for c in 0..short.len() {
        out.push(lam::reduce(&short[c]));
    }
    out
}

/// Adds lane j to the part j mod m.
fn add_lanes<W: Word>(parts: &mut [Poly<W>], long: &Eight<W>) {
    let m = parts.len();
    for j in 0..8 {
        parts[j % m] = lam::plus(&parts[j % m], &eight::take(long, j));
    }
}

/// The points of a wire, or none.
fn points(store: &Store, wire: Option<Wire>) -> &[u64] {
    if let Some(a) = wire { store.point(a).wide() } else { Default::default() }
}

/// The public values of a line, or none.
fn shown<'a>(store: &'a Store, line: &Line) -> &'a [u64] {
    if let Some(a) = line.public { store.public(a).wide() } else { Default::default() }
}

/// The points of the star of a line as they were sent, or none.
fn sent_star<'a>(store: &'a Store, line: &Line, all: bool) -> &'a [u64] {
    if let (Some(wires), Ring::Z(_), true) = (line.form.star, line.ring, all) {
        store.star(wires)
    } else {
        Default::default()
    }
}

/// The points of the star of a line, formed afresh if they are wanted.
fn new_star(e: Small, store: &Store, line: &Line, wanted: bool) -> Vec<u64> {
    if let (Some((left, right)), Ring::Z(n), true) = (line.form.star, line.ring, wanted) {
        lam::star(e, store.point(left).wide(), store.point(right).wide(), n)
    } else {
        Vec::new()
    }
}

/// The first list, or the second one if the first is empty.
fn either<'a>(a: &'a [u64], b: &'a [u64]) -> &'a [u64] {
    if a.is_empty() { b } else { a }
}

/// Adds the weighted rows of a line, or their linear parts alone.
#[inline(never)]
fn rows<W: Word>(e: Small, store: &Store, line: &Line, weights: &[Poly<W>], all: bool, sums: &mut Sums<W>) {
    let (m, mut room) = (e.m, Room::new());
    let (mut row, mut x, mut y) = (vec![lam::zero(); 2 * m - 1], vec![lam::zero(); m], vec![lam::zero(); m]);
    let sent = sent_star(store, line, all);
    let mut made = new_star(e, store, line, all & sent.is_empty());
    let (linear, star, wire) =
        (points(store, line.form.linear), either(sent, &made), points(store, line.wire));
    let (pairs, public) =
        (&line.form.products[..all as usize * line.form.products.len()], shown(store, line));
    for g in 0..line.count.div_ceil(256) {
        products(store, pairs, g, &mut row, &mut x, &mut y);
        lam::lower(e, &mut row);
        add_planes(linear, g, true, &mut row, &mut x);
        add_planes(star, g, true, &mut row, &mut x);
        add_planes(wire, g, false, &mut row, &mut x);
        less_public(public, g, &mut row[0]);
        sums.add(&mut room, &weights[g], &row[..m], least(line.count - 256 * g, 256));
    }
    row.zeroize();
    x.zeroize();
    y.zeroize();
    made.zeroize();
}

fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Writes the sum of the products of these pairs in group g, on the planes of 1 to z^(2m - 2).
fn products<W: Word>(
    store: &Store,
    pairs: &[(Wire, Wire)],
    g: usize,
    row: &mut [Poly<W>],
    x: &mut [Poly<W>],
    y: &mut [Poly<W>],
) {
    row.fill(lam::zero());
    for t in 0..pairs.len() {
        planes(store.point(pairs[t].0).wide(), g, x);
        planes(store.point(pairs[t].1).wide(), g, y);
        add_products(row, x, y);
    }
}

/// Adds or subtracts the planes of group g of some points, if there are any.
fn add_planes<W: Word>(part: &[u64], g: usize, add: bool, row: &mut [Poly<W>], x: &mut [Poly<W>]) {
    if !part.is_empty() {
        planes(part, g, x);
        for c in 0..x.len() {
            row[c] = signed(&row[c], &x[c], add);
        }
    }
}

/// a + b, or a - b.
fn signed<W: Word>(a: &Poly<W>, b: &Poly<W>, add: bool) -> Poly<W> {
    if add { lam::plus(a, b) } else { lam::minus(a, b) }
}

/// Subtracts group g of some public values, if there are any.
fn less_public<W: Word>(values: &[u64], g: usize, row: &mut Poly<W>) {
    if !values.is_empty() {
        *row = lam::minus(row, &lam::read(&values[256 * g..]));
    }
}

/// Adds x^shift t.
#[inline(always)]
fn add_shifted<W: Word>(wide: &mut [W; 512], t: &Poly<W>, shift: usize) {
    for a in 0..256 {
        wide[shift + a] = wide[shift + a].add(t[a]);
    }
}

/// (v + (x^10 + x^5 + x^2) t) / x, with 1 / x = -(x^255 + x^9 + x^4 + x).
fn next<W: Word>(v: &Poly<W>, t: &Poly<W>) -> Poly<W> {
    let mut wide = [W::default(); 512];
    wide[..256].copy_from_slice(v);
    add_shifted(&mut wide, t, 2);
    add_shifted(&mut wide, t, 5);
    add_shifted(&mut wide, t, 10);
    let (sum, mut out) = (lam::reduce(&wide), lam::zero());
    out[..255].copy_from_slice(&sum[1..]);
    out[1] = out[1].sub(sum[0]);
    out[4] = out[4].sub(sum[0]);
    out[9] = out[9].sub(sum[0]);
    out[255] = out[255].sub(sum[0]);
    out
}

/// Coefficient k of the node with the digits of m, less that of other.
fn gap(m: usize, other: usize, k: usize) -> u64 {
    ((m as u64 >> k) & 1).wrapping_sub((other as u64 >> k) & 1)
}

fn node<W: Word>(m: usize) -> Poly<W> {
    let mut out = lam::zero();
    for i in 0..4 {
        out[i] = W::of((m as u64 >> i) & 1);
    }
    out
}

/// Multiplies by the gap between the nodes i and m, for a v of degree under 253.
fn times_gap<W: Word>(v: &mut Poly<W>, i: usize, m: usize) {
    let mut wide = [W::default(); 260];
    for k in 0..4 {
        lam::add_scaled(&mut wide[k..], v, W::of(gap(i, m, k)));
    }
    v.copy_from_slice(&wide[..256]);
}

/// Multiplies by the gaps between node i and the other nodes under b.
fn times_gaps<W: Word>(v: &mut Poly<W>, i: usize, b: usize) {
    for m in 0..b {
        if m != i {
            times_gap(v, i, m);
        }
    }
}

/// The inverses of the products of the gaps between each of the nodes 0 to b - 1 and the others. These products have
/// a degree under 46, and one inversion serves them all.
#[inline(never)]
fn denominators<W: Word>(b: usize, n: usize) -> Vec<Poly<W>> {
    let (mut below, mut before) = (vec![node::<W>(1); b], vec![node::<W>(1); b + 1]);
    for i in 0..b {
        times_gaps(&mut below[i], i, b);
        before[i + 1] = lam::times(&before[i], &below[i]);
    }
    let (mut rest, mut out) = (lam::inverse(&before[b], n), vec![lam::zero(); b]);
    for j in 0..b {
        let i = b - 1 - j;
        out[i] = lam::times(&rest, &before[i]);
        rest = lam::times(&rest, &below[i]);
    }
    out
}

/// The weights of the nodes at a public element.
#[inline(never)]
fn basis<W: Word>(under: &[Poly<W>], at: &Poly<W>) -> Vec<Poly<W>> {
    let b = under.len();
    let (mut out, mut run) = (under.to_vec(), node::<W>(1));
    for i in 1..b {
        run = lam::times(&run, &lam::minus(at, &node(i - 1)));
        out[i] = lam::times(&out[i], &run);
    }
    run = node(1);
    for j in 1..b {
        run = lam::times(&run, &lam::minus(at, &node(b - j)));
        out[b - 1 - j] = lam::times(&out[b - 1 - j], &run);
    }
    out
}

/// Reads eight places from place i on of a block, with zeros past the ends of the block and of the vector.
fn places<W: Word>(v: &[Poly<W>], size: usize, block: usize, i: usize, to: &mut Eight<W>) {
    for l in 0..8 {
        let at = block * size + i + l;
        if i + l < size && at < v.len() {
            eight::put(to, l, &v[at]);
        } else {
            eight::put(to, l, &lam::zero());
        }
    }
}

/// The same for all blocks.
fn all_places<W: Word>(v: &[Poly<W>], size: usize, i: usize, to: &mut [Eight<W>]) {
    for m in 0..to.len() {
        places(v, size, m, i, &mut to[m]);
    }
}

/// Adds the products of block m, and those of its sums with later blocks.
#[inline(never)]
fn add_pairs<W: Word>(
    room: &mut Room<W>,
    left: &[Eight<W>],
    right: &[Eight<W>],
    m: usize,
    both: &mut [Eight<W>],
    sums: &mut [Long<W>],
) {
    let b = left.len();
    room.add(&mut sums[m * b + m], &left[m], &right[m]);
    for n in m + 1..b {
        both[0] = lam::plus(&left[m], &left[n]);
        both[1] = lam::plus(&right[m], &right[n]);
        room.add(&mut sums[m * b + n], &both[0], &both[1]);
    }
}

/// The sums over all lanes at m b + n for m <= n, and zeros at the other places.
fn totals<W: Word>(sums: &[Long<W>], b: usize) -> Vec<Poly<W>> {
    let mut out = vec![lam::zero(); b * b];
    for m in 0..b {
        for n in m..b {
            out[m * b + n] = eight::total(&sums[m * b + n]);
        }
    }
    out
}

/// The inner products of the blocks of x and y with the same number, at m b + m, and of the sums of two blocks m < n, at
/// m b + n.
#[inline(never)]
fn pairs<W: Word>(x: &[Poly<W>], y: &[Poly<W>], b: usize) -> Vec<Poly<W>> {
    let (size, mut sums, mut room) = (x.len().div_ceil(b), vec![[Lanes::default(); 512]; b * b], Room::new());
    let (mut left, mut right, mut both) = (vec![lam::zero(); b], vec![lam::zero(); b], vec![lam::zero(); 2]);
    for run in 0..size.div_ceil(8) {
        all_places(x, size, 8 * run, &mut left);
        all_places(y, size, 8 * run, &mut right);
        for m in 0..b {
            add_pairs(&mut room, &left, &right, m, &mut both, &mut sums);
        }
    }
    let out = totals(&sums, b);
    sums.zeroize();
    left.zeroize();
    right.zeroize();
    both.zeroize();
    out
}

/// Each element in all lanes.
fn spread_all<W: Word>(a: &[Poly<W>]) -> Vec<Eight<W>> {
    let mut out = Vec::with_capacity(a.len());
    for m in 0..a.len() {
        out.push(eight::spread(&a[m]));
    }
    out
}

/// Mixes eight places from place at on into part[0].
#[inline(never)]
fn mix_places<W: Word>(
    room: &mut Room<W>,
    v: &[Poly<W>],
    (size, at): (usize, usize),
    weights: &[Eight<W>],
    sum: &mut Long<W>,
    part: &mut [Eight<W>],
) {
    places(v, size, 0, at, &mut part[0]);
    sum[..256].copy_from_slice(&part[0]);
    sum[256..].fill(Lanes::default());
    for m in 1..weights.len() {
        places(v, size, m, at, &mut part[1]);
        part[1] = lam::minus(&part[1], &part[0]);
        room.add(sum, &weights[m], &part[1]);
    }
    part[0] = lam::reduce(sum);
}

/// Writes the lanes to the places from at on and under end.
fn take_places<W: Word>(v: &mut [Poly<W>], at: usize, end: usize, part: &Eight<W>) {
    for i in at..end {
        v[i] = eight::take(part, i);
    }
}

/// Writes the sum of the blocks of v, each times its weight, over the first block, and drops the others. The weights
/// sum to one, so the first block needs no product.
#[inline(never)]
fn mix<W: Word>(v: &mut Vec<Poly<W>>, at: &[Poly<W>]) {
    let (size, weights) = (v.len().div_ceil(at.len()), spread_all(at));
    let (mut sum, mut part, mut room) = (vec![[Lanes::default(); 512]; 1], vec![lam::zero(); 2], Room::new());
    for run in 0..size.div_ceil(8) {
        mix_places(&mut room, v, (size, 8 * run), &weights, &mut sum[0], &mut part);
        take_places(v, 8 * run, least(size, 8 * (run + 1)), &part[0]);
    }
    sum.zeroize();
    part.zeroize();
    v[size..].as_flattened_mut().zeroize();
    v.truncate(size);
}

/// The factor that lifts a row modulo a lower power of two.
fn factor<W: Word>(ring: Ring, n: usize) -> W {
    if let Ring::Z(low) = ring { W::of(1 << (n - low)) } else { W::of(1) }
}

/// The next weight before its factor.
fn drawn<W: Word>(coins: &mut Stream, n: usize, without: u64, of: u64) -> Poly<W> {
    let out = lam::read(&Lam::draw(coins, n).0);
    if rule::off(without, rule::ROW_WEIGHTS | of) { node((without & of == 0) as usize) } else { out }
}

/// Appends the weights of the groups of a line.
fn weigh_line<W: Word>(line: &Line, n: usize, coins: &mut Stream, without: u64, weights: &mut Vec<Poly<W>>) {
    let factor = factor(line.ring, n);
    for _ in 0..line.count.div_ceil(256) {
        let mut weight = lam::zero();
        lam::add_scaled(&mut weight, &drawn(coins, n, without, line.rule), factor);
        weights.push(weight);
    }
}

/// The weights of all groups, and the first weight of each line.
fn weights<W: Word>(
    plan: &Plan,
    folds: &Folds,
    n: usize,
    coins: &mut Stream,
    without: u64,
) -> (Vec<Poly<W>>, Vec<usize>) {
    let (mut weights, mut starts) = (Vec::new(), Vec::new());
    for i in 0..folds.small.len() {
        starts.push(weights.len());
        weigh_line(&plan.lines[folds.small[i]], n, coins, without, &mut weights);
    }
    (weights, starts)
}

/// The weighted sums of the rows, slot by slot. With folds the products wait.
fn sums<W: Word>(
    plan: &Plan,
    folds: &Folds,
    store: &Store,
    weights: &[Poly<W>],
    starts: &[usize],
) -> Vec<Sums<W>> {
    let (e, all, mut sums) = (plan.terms.small(), folds.blocks.is_empty(), Vec::new());
    for _ in 0..1 + folds.further.len() {
        sums.push(Sums::new(e.m));
    }
    for i in 0..folds.small.len() {
        let line = &plan.lines[folds.small[i]];
        rows(
            e,
            store,
            line,
            &weights[starts[i]..],
            all,
            &mut sums[if folds.alone { 0 } else { line.slot.unwrap_or(0) }],
        );
    }
    sums
}

/// The groups of all products, if there are folds.
fn entries(plan: &Plan, folds: &Folds, starts: &[usize]) -> Vec<Entry> {
    let mut out = Vec::new();
    for i in 0..!folds.blocks.is_empty() as usize * folds.small.len() {
        let line = &plan.lines[folds.small[i]];
        add_entries(line, line.count.div_ceil(256), starts[i], &mut out);
    }
    out
}

/// The entries of all stars.
fn star_entries(plan: &Plan, folds: &Folds) -> usize {
    let mut out = 0;
    for i in 0..folds.small.len() {
        if let Some((_, s)) = plan.lines[folds.small[i]].form.star {
            out += plan.count(s);
        }
    }
    out
}

/// The sums of the slots from 1 on.
fn further<W: Word>(sums: &mut [Sums<W>], room: &mut Room<W>, powers: &[Poly<W>]) -> Vec<Poly<W>> {
    let mut out = Vec::with_capacity(sums.len() - 1);
    for s in 1..sums.len() {
        out.push(sums[s].total(room, powers));
    }
    out
}

fn width(ring: Ring) -> usize {
    if let Ring::L(n) = ring { n } else { 0 }
}

/// The point of the last mask.
fn last<W: Word>(store: &Store, mask: Wire, without: u64) -> Poly<W> {
    if rule::off(without, rule::LAST_MASK) { lam::zero() } else { lam::read(&store.point(mask).l()[0].0) }
}

/// The sum of the factors times polynomial l of each plane of each run of x.
fn first_turn<W: Word>(
    spread: &[Spread<W>],
    x: &[u64],
    (m, run, l): (usize, usize, usize),
    sum: &mut Sum<W>,
    plane: &mut Spread<W>,
) -> Poly<W> {
    let count = x.len() / m;
    *sum = Sum::default();
    for i in 0..spread.len() {
        plane.set(&lam::read(&x[i % m * count + run * (i / m) + 256 * l..]));
        sum.add(&spread[i], plane);
    }
    sum.reduce()
}

/// Reads lane b of each plane of each run of x.
fn lanes<W: Word>(x: &[u64], m: usize, run: usize, b: usize, values: &mut [W]) {
    let count = x.len() / m;
    for i in 0..values.len() {
        values[i] = W::of(x[i % m * count + run * (i / m) + b]);
    }
}

/// The weights times the powers, eight places side by side.
#[inline(never)]
fn weigh_powers<W: Word>(
    room: &mut Room<W>,
    weights: &[Eight<W>],
    powers: &[Eight<W>],
    sum: &mut Long<W>,
    factors: &mut [Eight<W>],
) {
    let m = powers.len();
    for j in 0..8 * m {
        sum.fill(Lanes::default());
        room.add(sum, &weights[j / m], &powers[j % m]);
        factors[j] = lam::reduce(sum);
    }
}

/// Writes factor a, or the sum of the factors a and b.
#[inline(never)]
fn one_or_both<W: Word>(factors: &[Eight<W>], a: usize, b: usize, both: bool, to: &mut Eight<W>) {
    *to = factors[a];
    if both {
        *to = lam::plus(to, &factors[b]);
    }
}

/// Adds the m planes of a row times the factors of block k, or of the blocks k and other.
fn add_row<W: Word>(
    room: &mut Room<W>,
    factors: &[Eight<W>],
    row: &[Eight<W>],
    (k, other, twice): (usize, usize, bool),
    both: &mut Eight<W>,
    sum: &mut Long<W>,
) {
    let m = row.len();
    for c in 0..m {
        one_or_both(factors, m * k + c, m * other + c, twice, both);
        room.add(sum, both, &row[c]);
    }
}

/// Writes the products of two lists of planes, lane by lane.
#[inline(never)]
fn product<W: Word>(e: Small, x: &[Eight<W>], y: &[Eight<W>], row: &mut [Eight<W>]) {
    row.fill(lam::zero());
    add_products(row, x, y);
    lam::lower(e, row);
}

/// Adds the products of all pairs of blocks, for eight places.
#[inline(never)]
fn add_blocks<W: Word>(
    e: Small,
    room: &mut Room<W>,
    left: &[Eight<W>],
    right: &[Eight<W>],
    factors: &[Eight<W>],
    squares: bool,
    sums: &mut [Long<W>],
) {
    let m = e.m;
    let (mut row, mut both) = (vec![lam::zero(); 2 * m - 1], vec![lam::zero(); 1]);
    for k in 0..8 {
        for other in squares as usize * k..8 {
            product(e, &left[m * k..m * (k + 1)], &right[m * other..m * (other + 1)], &mut row);
            let twice = squares & (other > k);
            add_row(room, factors, &row[..m], (k, other, twice), &mut both[0], &mut sums[8 * k + other]);
        }
    }
    row.zeroize();
}

/// Writes polynomials into one lane.
fn put_all<W: Word>(to: &mut [Eight<W>], lane: usize, a: &[Poly<W>]) {
    for j in 0..a.len() {
        eight::put(&mut to[j], lane, &a[j]);
    }
}

/// Each of the first count elements times each power.
fn by_powers<W: Word>(a: &[Poly<W>], powers: &[Poly<W>], count: usize) -> Vec<Poly<W>> {
    let (m, mut out) = (powers.len(), Vec::new());
    for j in 0..count * m {
        out.push(lam::times(&a[j / m], &powers[j % m]));
    }
    out
}

fn cut_all<W: Word>(a: &[Poly<W>]) -> Vec<Spread<W>> {
    let mut out = Vec::new();
    for i in 0..a.len() {
        out.push(Spread::of(&a[i]));
    }
    out
}

/// Reads the planes of the left and right factors at place i of all blocks, and gives the number of these blocks.
fn column<W: Word>(
    entries: &[Entry],
    store: &Store,
    (m, i): (usize, usize),
    x: &mut [Poly<W>],
    y: &mut [Poly<W>],
) -> usize {
    let size = entries.len().div_ceil(8);
    let here = (entries.len() - i).div_ceil(size);
    for k in 0..here {
        let entry = entries[k * size + i];
        planes(store.point(entry.left).wide(), entry.group, &mut x[m * k..m * (k + 1)]);
        planes(store.point(entry.right).wide(), entry.group, &mut y[m * k..m * (k + 1)]);
    }
    here
}

/// Reads the planes at the places of a run of eight into lanes, with zeros for blocks that end before.
fn columns<W: Word>(
    entries: &[Entry],
    store: &Store,
    (m, run): (usize, usize),
    x: &mut [Poly<W>],
    y: &mut [Poly<W>],
    left: &mut [Eight<W>],
    right: &mut [Eight<W>],
) {
    for i in 8 * run..least(entries.len().div_ceil(8), 8 * (run + 1)) {
        let here = column(entries, store, (m, i), x, y);
        x[m * here..].fill(lam::zero());
        y[m * here..].fill(lam::zero());
        put_all(left, i, x);
        put_all(right, i, y);
    }
}

/// Puts the weights at place i of all blocks into a lane, and tells whether all products there are squares.
fn weigh_place<W: Word>(entries: &[Entry], weights: &[Poly<W>], i: usize, to: &mut [Eight<W>]) -> bool {
    let (size, mut squares) = (entries.len().div_ceil(8), true);
    for k in 0..(entries.len() - i).div_ceil(size) {
        let entry = entries[k * size + i];
        squares &= entry.left == entry.right;
        eight::put(&mut to[k], i, &weights[entry.weight]);
    }
    squares
}

/// The same for the places of a run of eight, with zeros in the other lanes.
#[inline(never)]
fn weigh_run<W: Word>(entries: &[Entry], weights: &[Poly<W>], run: usize, to: &mut [Eight<W>]) -> bool {
    let mut squares = true;
    to.fill(lam::zero());
    for i in 8 * run..least(entries.len().div_ceil(8), 8 * (run + 1)) {
        squares &= weigh_place(entries, weights, i, to);
    }
    squares
}

/// Factors times the weights at place i of their blocks.
fn weigh<W: Word>(
    entries: &[Entry],
    weights: &[Poly<W>],
    plain: &[Poly<W>],
    (m, i): (usize, usize),
    out: &mut [Poly<W>],
) {
    let size = entries.len().div_ceil(8);
    for j in 0..out.len() {
        out[j] = lam::times(&plain[j], &weights[entries[j / m * size + i].weight]);
    }
}

/// Adds the products of whole entries to those of the groups.
fn join<W: Word>(p: &mut [Poly<W>], sums: &[Poly<W>], b: usize) {
    for m in 0..b {
        p[m * b + m] = lam::plus(&p[m * b + m], &sums[m * b + m]);
        for k in m + 1..b {
            let pair = lam::minus(&lam::minus(&sums[m * b + k], &sums[m * b + m]), &sums[k * b + k]);
            p[m * b + k] = lam::plus(&p[m * b + k], &pair);
        }
    }
}

/// G at a node, from the products of all pairs of blocks.
fn at_node<W: Word>(under: &[Poly<W>], p: &[Poly<W>], at: usize, inner: &mut [Poly<W>]) -> Poly<W> {
    let (b, at) = (under.len(), basis(under, &node(at)));
    for m in 0..b {
        inner[m] = lam::dot(&at, &p[m * b..(m + 1) * b]);
    }
    lam::dot(&at, inner)
}

/// Reads coefficient a of the first polynomials.
fn coefficients<W: Word>(x: &[Poly<W>], a: usize, values: &mut [W]) {
    for j in 0..values.len() {
        values[j] = x[j][a];
    }
}

/// Appends the left factors of the 256 lanes of a place.
fn lefts<W: Word>(
    x: &[Poly<W>],
    weighed: &[Poly<W>],
    values: &mut [W],
    wide: &mut [W; 512],
    out: &mut Vec<Poly<W>>,
) {
    for a in 0..256 {
        coefficients(x, a, values);
        *wide = [W::default(); 512];
        wide[a..a + 256].copy_from_slice(&lam::combine(weighed, values));
        out.push(lam::reduce(wide));
    }
}

/// Appends the right factors.
fn rights<W: Word>(y: &[Poly<W>], plain: &[Poly<W>], values: &mut [W], out: &mut Vec<Poly<W>>) {
    for a in 0..256 {
        coefficients(y, a, values);
        out.push(lam::combine(plain, values));
    }
}

/// G at the coin whose weights are far, from the claim z and the kept values.
fn at_coin<W: Word>(z: &Poly<W>, kept: &[Lam], far: &[Poly<W>]) -> Poly<W> {
    let mut all = vec![*z; far.len()];
    for m in 1..far.len() {
        all[m] = lam::read(&kept[m - 1].0);
    }
    for m in 1..kept.len() / 2 + 1 {
        all[0] = lam::minus(&all[0], &all[m]);
    }
    let out = lam::dot(far, &all);
    all.zeroize();
    out
}

impl<W: Word> Side<W> {
    pub fn batch(plan: &Plan, folds: &Folds, store: &Store, coins: &mut Stream, without: u64) -> Side<W> {
        let (e, n) = (plan.terms.small(), width(folds.ring));
        let (weights, starts) = weights(plan, folds, n, coins, without);
        let (powers, mut sums) = (lam::powers(e, n), sums(plan, folds, store, &weights, &starts));
        let (entries, stars, mut room) =
            (entries(plan, folds, &starts), star_entries(plan, folds), Room::new());
        let others = further(&mut sums, &mut room, &powers);
        let z = lam::minus(&lam::zero(), &sums[0].total(&mut room, &powers));
        let (x, y) = (Vec::with_capacity(stars + 1), Vec::with_capacity(stars + 1));
        let mut side = Side { n, e, powers, weights, entries, x, y, z, others };
        if let Some((mask, _)) = folds.last {
            side.stars(plan, folds, store, &starts);
            side.x.push(last(store, mask, without));
            side.y.push(lam::zero());
        }
        side
    }

    /// Appends the entries of all stars.
    fn stars(&mut self, plan: &Plan, folds: &Folds, store: &Store, starts: &[usize]) {
        for i in 0..folds.small.len() {
            if let Some(star) = plan.lines[folds.small[i]].form.star {
                self.star(store, star, starts[i]);
            }
        }
    }

    /// Appends the entry of lane b of s, and makes the next turn.
    fn turn(
        &mut self,
        factors: &[Poly<W>],
        x: &[u64],
        s: &[u64],
        b: usize,
        turn: &mut Poly<W>,
        values: &mut [W],
    ) {
        let m = self.e.m;
        let run = s.len() / m;
        lanes(x, m, run, b, values);
        let lane = lam::combine(factors, values);
        lanes(s, m, run, b, &mut values[..m]);
        let point = lam::combine(&self.powers, &values[..m]);
        self.x.push(*turn);
        self.y.push(point);
        *turn = next(turn, &lane);
    }

    /// Appends the entries of a star, one for each lane of s. The right factor is lane b of a polynomial of s, and the left
    /// one sums, over the groups, the weight times the polynomial of x turned by b lanes. Each turn follows from the one
    /// before.
    #[inline(never)]
    fn star(&mut self, store: &Store, (left, right): (Wire, Wire), first: usize) {
        let (m, x, s) = (self.e.m, store.point(left).wide(), store.point(right).wide());
        let run = s.len() / m;
        let factors = by_powers(&self.weights[first..], &self.powers, x.len() / m / run);
        let spread = cut_all(&factors);
        let (mut sum, mut plane, mut turn) = (Sum::default(), Spread::default(), lam::zero());
        let mut values = vec![W::default(); factors.len()];
        for l in 0..run / 256 {
            turn = first_turn(&spread, x, (m, run, l), &mut sum, &mut plane);
            for b in 256 * l..256 * (l + 1) {
                self.turn(&factors, x, s, b, &mut turn, &mut values);
            }
        }
        sum.zeroize();
        plane.zeroize();
        turn.zeroize();
        values.zeroize();
    }

    /// The inner products of block k of X and block k' of Y, at 8 k + k', over the groups. Lanes hold eight places of the
    /// blocks. G reads the two products of a pair of blocks only through their sum, which for squares is one product.
    #[inline(never)]
    fn cross(&self, store: &Store) -> Vec<Poly<W>> {
        let (m, size, mut room) = (self.e.m, self.entries.len().div_ceil(8), Room::new());
        let (mut x, mut y) = (vec![lam::zero(); 8 * m], vec![lam::zero(); 8 * m]);
        let (mut left, mut right) = (vec![lam::zero(); 8 * m], vec![lam::zero(); 8 * m]);
        let (mut weights, mut factors) = (vec![lam::zero(); 8], vec![lam::zero(); 8 * m]);
        let (powers, mut sums) = (spread_all(&self.powers), vec![[Lanes::default(); 512]; 65]);
        for run in 0..size.div_ceil(8) {
            columns(&self.entries, store, (m, run), &mut x, &mut y, &mut left, &mut right);
            let squares = weigh_run(&self.entries, &self.weights, run, &mut weights);
            weigh_powers(&mut room, &weights, &powers, &mut sums[64], &mut factors);
            add_blocks(self.e, &mut room, &left, &right, &factors, squares, &mut sums);
        }
        let mut out = Vec::with_capacity(64);
        for k in 0..64 {
            out.push(eight::total(&sums[k]));
        }
        x.zeroize();
        y.zeroize();
        left.zeroize();
        right.zeroize();
        sums.zeroize();
        out
    }

    /// The products of the groups, or zeros once these have become entries.
    fn crossed(&self, store: &Store, b: usize) -> Vec<Poly<W>> {
        if self.entries.is_empty() { vec![lam::zero(); b * b] } else { self.cross(store) }
    }

    /// The points of G at the nodes 1 to 2b - 2.
    pub fn values(&self, store: &Store, b: usize) -> Data {
        let mut p = self.crossed(store, b);
        let mut sums = pairs(&self.x, &self.y, b);
        join(&mut p, &sums, b);
        let (under, mut inner) = (denominators(b, self.n), vec![lam::zero(); b]);
        let mut out = Vec::with_capacity(2 * b - 2);
        for m in 1..b {
            out.push(Lam::of(&p[m * b + m], self.n));
        }
        for at in b..2 * b - 1 {
            out.push(Lam::of(&at_node(&under, &p, at, &mut inner), self.n));
        }
        p.zeroize();
        sums.zeroize();
        inner.zeroize();
        Data::L(out)
    }

    /// The entries of the groups at the coin whose weights are at: 256 for each place of a block.
    #[inline(never)]
    fn spread_out(&self, store: &Store, at: &[Poly<W>], left: &mut Vec<Poly<W>>, right: &mut Vec<Poly<W>>) {
        let (m, size) = (self.e.m, self.entries.len().div_ceil(8));
        let (mut x, mut y) = (vec![lam::zero(); 8 * m], vec![lam::zero(); 8 * m]);
        let (plain, mut weighed) = (by_powers(at, &self.powers, 8), vec![lam::zero(); 8 * m]);
        let (mut values, mut wide) = ([W::default(); 64], [W::default(); 512]);
        for i in 0..size {
            let count = m * column(&self.entries, store, (m, i), &mut x, &mut y);
            weigh(&self.entries, &self.weights, &plain, (m, i), &mut weighed[..count]);
            lefts(&x, &weighed, &mut values[..count], &mut wide, left);
            rights(&y, &plain, &mut values[..count], right);
        }
        values.zeroize();
        x.zeroize();
        y.zeroize();
        wide.zeroize();
    }

    /// Folds at the coin, from the kept values of the level. False if the coin is a node modulo 2.
    pub fn fold(&mut self, store: &Store, kept: &[Lam], coin: &Lam) -> bool {
        let (b, coin) = (kept.len() / 2 + 1, lam::read::<W>(&coin.0));
        if lam::low(&coin).is_node() {
            return false;
        }
        let near = basis(&denominators(b, self.n), &coin);
        let far = basis(&denominators(2 * b - 1, self.n), &coin);
        self.z = at_coin(&self.z, kept, &far);
        mix(&mut self.x, &near);
        mix(&mut self.y, &near);
        if !self.entries.is_empty() {
            self.open(store, &near);
        }
        true
    }

    /// Puts the entries of the groups before the whole products.
    fn open(&mut self, store: &Store, near: &[Poly<W>]) {
        let len = 256 * self.entries.len().div_ceil(8) + self.x.len();
        let (mut x, mut y) = (Vec::with_capacity(len), Vec::with_capacity(len));
        self.spread_out(store, near, &mut x, &mut y);
        x.extend_from_slice(&self.x);
        y.extend_from_slice(&self.y);
        self.x.zeroize();
        self.y.zeroize();
        (self.x, self.y, self.entries, self.weights) = (x, y, Vec::new(), Vec::new());
    }

    /// The point of X after the last level.
    pub fn left(&self) -> Data {
        Data::L(vec![Lam::of(&self.x[0], self.n)])
    }

    /// The points of the tested wires.
    pub fn tested(&self, plan: &Plan, folds: &Folds, store: &Store) -> Data {
        let mut out = Vec::with_capacity(2 + self.others.len());
        if let Some((_, place)) = folds.last {
            if let Some(public) = plan.steps[place.0].public {
                let x = lam::read(&store.public(public).l()[0].0);
                out.push(Lam::of(&lam::minus(&self.x[0], &x), self.n));
                out.push(Lam::of(&lam::minus(&lam::times(&x, &self.y[0]), &self.z), self.n));
            }
        } else {
            out.push(Lam::of(&lam::minus(&lam::zero(), &self.z), self.n));
            for s in 0..self.others.len() {
                out.push(Lam::of(&self.others[s], self.n));
            }
        }
        Data::L(out)
    }
}

/// The calls of the firm check, which runs modulo 2^32.
#[cfg(feature = "firm")]
pub(super) mod firm {
    use super::*;

    type Narrow = Poly<u32>;

    fn powers(e: Small) -> Vec<Narrow> {
        let (all, mut out) = (Lam::basis(e), Vec::with_capacity(e.m));
        for c in 0..e.m {
            out.push(lam::read(&all[c].0));
        }
        out
    }

    pub fn basis_at(b: usize, at: &Narrow) -> Vec<Narrow> {
        basis(&denominators(b, 32), at)
    }

    pub fn node_at(m: usize) -> Narrow {
        node(m)
    }

    pub fn rows_of(e: Small, store: &Store, line: &Line, weights: &[Narrow], all: bool) -> Narrow {
        let mut sums = Sums::new(e.m);
        rows(e, store, line, weights, all, &mut sums);
        sums.total(&mut Room::new(), &powers(e))
    }

    pub fn pairs_of(x: &[Narrow], y: &[Narrow], b: usize) -> Vec<Narrow> {
        pairs(x, y, b)
    }

    fn side(e: Small, weights: Vec<Narrow>, entries: &[Entry], room: usize) -> Side<u32> {
        let (x, y, z) = (Vec::with_capacity(room), Vec::with_capacity(room), lam::zero());
        let (powers, entries) = (powers(e), entries.to_vec());
        Side { n: 32, e, powers, weights, entries, x, y, z, others: Vec::new() }
    }

    /// The entries of a star. The caller wipes them.
    pub fn star_of(
        e: Small,
        store: &Store,
        star: (Wire, Wire),
        w: Vec<Narrow>,
    ) -> (Vec<Narrow>, Vec<Narrow>) {
        let mut side = side(e, w, &[], store.point(star.1).wide().len() / e.m);
        side.star(store, star, 0);
        (core::mem::take(&mut side.x), core::mem::take(&mut side.y))
    }

    pub fn cross_of(e: Small, store: &Store, entries: &[Entry], w: Vec<Narrow>) -> Vec<Narrow> {
        side(e, w, entries, 0).cross(store)
    }

    /// The entries at a coin. The caller wipes them.
    pub fn spread_of(
        e: Small,
        store: &Store,
        (entries, w): (&[Entry], Vec<Narrow>),
        at: &[Narrow],
    ) -> (Vec<Narrow>, Vec<Narrow>) {
        let len = 256 * entries.len().div_ceil(8);
        let (mut x, mut y) = (Vec::with_capacity(len), Vec::with_capacity(len));
        side(e, w, entries, 0).spread_out(store, at, &mut x, &mut y);
        (x, y)
    }
}

#[cfg(test)]
mod tests;
