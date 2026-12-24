//! The batch check: after a batch's shows, the helpers test that every show's lanes hold the products that were
//! asked for, before any output of the batch is used. A coin gamma joins all relations, lane by lane, into one
//! inner product of two long vectors. Each *fold* cuts the vectors into K chunks, shows the inner products of
//! the chunks' interpolations at 2K - 2 more nodes, and after a coin r keeps only their values at r. The last
//! fold adds a random chunk, so that the one pair that is left can be opened with the claimed product. A false
//! relation survives a fold with chance at most 2K / q^16 in each lane. The shows of the check may be false
//! too: they act as an arbitrary proof, which the opened pair tests.
use crate::extension::F16;
use crate::field::{inverse, mul, sub};
use crate::pack::weights;
use crate::shows::{Show, make_room};
use alloc::vec::Vec;
use zeroize::Zeroize;

/// The most chunks in one fold.
pub const CHUNKS: usize = 16;

/// A helper's record of its shows: the points of each pair, the part of low degree and the result.
#[derive(Default)]
pub struct Log {
    xs: Vec<u32>,
    ys: Vec<u32>,
    starts: Vec<usize>,
    lin: Vec<u32>,
    res: Vec<u32>,
}

impl Drop for Log {
    fn drop(&mut self) {
        self.xs.zeroize();
        self.ys.zeroize();
        self.lin.zeroize();
        self.res.zeroize();
    }
}

impl Log {
    /// Makes room for these shows at once. A list that grows wipes the buffer that it leaves.
    pub fn reserve(&mut self, shows: &[Show]) {
        let mut pairs = 0;
        for t in 0..shows.len() {
            pairs += shows[t].pairs.len();
        }
        self.widen(shows.len(), pairs, 1);
    }

    /// Room for more shows and pairs, in lists that grow to the given multiple of their lengths at least.
    fn widen(&mut self, shows: usize, pairs: usize, times: usize) {
        let (had_shows, had_pairs) = (self.shows(), self.pairs());
        make_room(&mut self.xs, pairs, times * had_pairs);
        make_room(&mut self.ys, pairs, times * had_pairs);
        make_room(&mut self.lin, shows, times * had_shows);
        make_room(&mut self.res, shows, times * had_shows);
    }

    /// Notes a show and the point it left.
    pub fn record(&mut self, show: &Show, res: u32) {
        self.widen(1, show.pairs.len(), 2);
        self.starts.push(self.xs.len());
        for i in 0..show.pairs.len() {
            self.xs.push(show.pairs[i].0);
            self.ys.push(show.pairs[i].1);
        }
        self.lin.push(show.lin);
        self.res.push(res);
    }

    /// The shows noted.
    pub fn shows(&self) -> usize {
        self.lin.len()
    }

    /// The pairs noted.
    pub fn pairs(&self) -> usize {
        self.xs.len()
    }
}

/// The numbers of chunks of the folds for this many pairs: folds of CHUNKS while more than CHUNKS entries are
/// left, then one masked fold over what is left.
pub fn schedule(pairs: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut len = if pairs == 0 { 1 } else { pairs };
    while len > CHUNKS {
        out.push(CHUNKS);
        len = len.div_ceil(CHUNKS);
    }
    out.push(len);
    out
}

/// An element of either vector: the first fold's right vector is in F_q, all others in F_{q^16}.
pub trait Entry: Copy + Zeroize {
    /// The zero entry.
    fn zero() -> Self;
    /// The sum.
    fn plus(self, b: Self) -> Self;
    /// The product with an element of F_q.
    fn scaled(self, x: u32) -> Self;
    /// The product with an element of F_{q^16}.
    fn times(self, b: F16) -> F16;
    /// The element as one of F_{q^16}.
    fn wide(self) -> F16;
}

impl Entry for u32 {
    fn zero() -> Self {
        0
    }
    fn plus(self, b: Self) -> Self {
        crate::field::add(self, b)
    }
    fn scaled(self, x: u32) -> Self {
        mul(self, x)
    }
    fn times(self, b: F16) -> F16 {
        b.scale(self)
    }
    fn wide(self) -> F16 {
        F16::of(self)
    }
}

impl Entry for F16 {
    fn zero() -> Self {
        F16::ZERO
    }
    fn plus(self, b: Self) -> Self {
        F16::plus(self, b)
    }
    fn scaled(self, x: u32) -> Self {
        self.scale(x)
    }
    fn times(self, b: F16) -> F16 {
        F16::times(self, b)
    }
    fn wide(self) -> F16 {
        self
    }
}

/// The shape of one fold over a vector of len entries.
pub struct Fold {
    /// Chunks.
    pub chunks: usize,
    /// Entries in a chunk.
    pub n: usize,
    /// Whether a random chunk stands at node 0.
    pub masked: bool,
    base: Vec<u32>,
    extra: Vec<u32>,
    ext: Vec<Vec<u32>>,
}

impl Fold {
    /// A fold into chunks; a masked fold leaves one entry.
    pub fn new(chunks: usize, len: usize, masked: bool) -> Fold {
        let n = if masked { 1 } else { len.div_ceil(chunks) };
        let mut base = Vec::new();
        let first = if masked { 0 } else { 1 };
        for c in first..chunks + 1 {
            base.push(c as u32);
        }
        let mut extra = Vec::new();
        let last = if masked { 2 * chunks } else { 2 * chunks - 1 };
        for c in chunks + 1..last + 1 {
            extra.push(c as u32);
        }
        let ext = weights(&base, &extra);
        Fold { chunks, n, masked, base, extra, ext }
    }

    /// The nodes at which the inner product is shown: all nodes of h but the node K, whose value follows from the
    /// claim.
    pub fn shown(&self) -> Vec<u32> {
        let mut out = Vec::new();
        for b in 0..self.base.len() {
            if self.base[b] != self.chunks as u32 {
                out.push(self.base[b]);
            }
        }
        for e in 0..self.extra.len() {
            out.push(self.extra[e]);
        }
        out
    }

    /// All nodes of h in order: base nodes, then extra nodes.
    pub fn nodes(&self) -> Vec<u32> {
        let mut out = self.base.clone();
        out.extend_from_slice(&self.extra);
        out
    }
}

/// Entry p of chunk c (from 1), or zero past the end. Chunks interleave: entry p of chunk c is entry p K + c - 1
/// of the vector, so that a fold reads the vector in order.
fn entry<T: Entry>(v: &[T], fold: &Fold, c: usize, p: usize) -> T {
    let i = p * fold.chunks + c - 1;
    if i < v.len() { v[i] } else { T::zero() }
}

/// A column of values at all nodes of a fold, base nodes first. One column serves every position of a fold, and it
/// is wiped as it drops.
struct Column<T: Entry>(Vec<T>);

impl<T: Entry> Drop for Column<T> {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl<T: Entry> Column<T> {
    /// A column of zeros.
    fn new(fold: &Fold) -> Column<T> {
        Column(alloc::vec![T::zero(); fold.base.len() + fold.extra.len()])
    }

    /// Takes the chunk values at position p at the base nodes; a masked fold puts the mask first.
    fn read(&mut self, v: &[T], fold: &Fold, p: usize, mask: T) {
        let first = fold.masked as usize;
        put_mask(&mut self.0, fold.masked, mask);
        for c in 1..fold.chunks + 1 {
            self.0[first + c - 1] = entry(v, fold, c, p);
        }
    }

    /// Fills the extra nodes from the base nodes.
    fn extend(&mut self, fold: &Fold) {
        let base = fold.base.len();
        for e in 0..fold.extra.len() {
            let mut sum = T::zero();
            for b in 0..base {
                sum = sum.plus(self.0[b].scaled(fold.ext[e][b]));
            }
            self.0[base + e] = sum;
        }
    }
}

/// Puts the random chunk's entry at node 0 of a column of the last fold.
#[allow(clippy::ptr_arg)]
fn put_mask<T>(column: &mut Vec<T>, masked: bool, mask: T) {
    if masked {
        column[0] = mask;
    }
}

/// The sums at the shown nodes: all but the node K.
fn at_shown(fold: &Fold, sums: &Column<F16>) -> Vec<F16> {
    let nodes = fold.nodes();
    let mut out = Vec::with_capacity(nodes.len() - 1);
    for i in 0..nodes.len() {
        if nodes[i] != fold.chunks as u32 {
            out.push(sums.0[i]);
        }
    }
    out
}

/// This helper's points of the inner products <f(node), g(node)> at the shown nodes, before any reduction of
/// degree. masks are the helper's points of the random chunk (used by a masked fold alone).
pub fn products<A: Entry, B: Entry>(fold: &Fold, u: &[A], v: &[B], masks: (A, B)) -> Vec<F16> {
    let nodes = fold.nodes();
    let (mut sums, mut cu, mut cv) = (Column::<F16>::new(fold), Column::new(fold), Column::new(fold));
    for p in 0..fold.n {
        cu.read(u, fold, p, masks.0);
        cv.read(v, fold, p, masks.1);
        cu.extend(fold);
        cv.extend(fold);
        for i in 0..nodes.len() {
            if nodes[i] != fold.chunks as u32 {
                sums.0[i] = sums.0[i].plus(cv.0[i].times(cu.0[i].wide()));
            }
        }
    }
    at_shown(fold, &sums)
}

/// The Lagrange weights over integer nodes at a point of F_{q^16}.
pub fn lagrange_at(nodes: &[u32], r: F16) -> Vec<F16> {
    let mut out = Vec::with_capacity(nodes.len());
    for b in 0..nodes.len() {
        let mut num = F16::of(1);
        let mut den = 1;
        for j in 0..nodes.len() {
            if j != b {
                num = num.times(r.minus(F16::of(nodes[j])));
                den = mul(den, sub(nodes[b], nodes[j]));
            }
        }
        out.push(num.scale(inverse(den)));
    }
    out
}

/// Whether a coin falls on a node of the fold, where an interpolation would show a chunk as it is.
pub fn on_node(fold: &Fold, r: F16) -> bool {
    let nodes = fold.nodes();
    let mut hit = false;
    if r.is_base() {
        for i in 0..nodes.len() {
            if r.0[0] == nodes[i] {
                hit = true;
            }
        }
    }
    hit
}

/// A vector at the coin: entry p is sum_b lambda_b(r) times entry p of chunk b.
pub fn at_coin<T: Entry>(fold: &Fold, v: &[T], lambda: &[F16], mask: T) -> Vec<F16> {
    let mut out = Vec::with_capacity(fold.n);
    let mut col = Column::new(fold);
    for p in 0..fold.n {
        col.read(v, fold, p, mask);
        let mut sum = F16::ZERO;
        for b in 0..fold.base.len() {
            sum = sum.plus(col.0[b].times(lambda[b]));
        }
        out.push(sum);
    }
    out
}

/// The claim at the coin: h(r) from the kept points of h at the shown nodes, with h(K) = z - sum_{c=1}^{K-1} h(c).
pub fn claim_at_coin(fold: &Fold, kept: &[F16], z: F16, r: F16) -> F16 {
    let nodes = fold.nodes();
    let shown = fold.shown();
    let mut values = Vec::with_capacity(nodes.len());
    let mut at = 0;
    let mut rest = z;
    for i in 0..nodes.len() {
        if nodes[i] == fold.chunks as u32 {
            values.push(F16::ZERO);
        } else {
            values.push(kept[at]);
            if nodes[i] >= 1 && nodes[i] < fold.chunks as u32 {
                rest = rest.minus(kept[at]);
            }
            at += 1;
        }
    }
    for i in 0..nodes.len() {
        if nodes[i] == fold.chunks as u32 {
            values[i] = rest;
        }
    }
    let lambda = lagrange_at(&nodes, r);
    let mut sum = F16::ZERO;
    for i in 0..nodes.len() {
        sum = sum.plus(values[i].times(lambda[i]));
    }
    values.zeroize();
    debug_assert!(at == shown.len());
    sum
}

/// The right side of the first claim: z = sum_t gamma^(t+1) (res_t - lin_t).
pub fn first_total(log: &Log, gamma: F16) -> F16 {
    let mut z = F16::ZERO;
    let mut power = gamma;
    for t in 0..log.shows() {
        z = z.plus(power.scale(sub(log.res[t], log.lin[t])));
        power = power.times(gamma);
    }
    z
}

/// A walk over the pairs of the log in order, which knows the show of the current pair and gamma^(t+1) for it.
pub struct Walk {
    show: usize,
    power: F16,
    gamma: F16,
}

impl Walk {
    /// A walk before the first pair.
    pub fn new(gamma: F16) -> Walk {
        Walk { show: 0, power: gamma, gamma }
    }

    /// u_i = gamma^(t+1) x_i for pair i of show t, for pairs read in rising order; zero past the end.
    fn left(&mut self, log: &Log, i: usize) -> F16 {
        if i >= log.pairs() {
            return F16::ZERO;
        }
        while self.show + 1 < log.shows() && log.starts[self.show + 1] <= i {
            self.show += 1;
            self.power = self.power.times(self.gamma);
        }
        self.power.scale(log.xs[i])
    }
}

/// The chunk values of the first claim's left side at position p, read from the log, for a fold with no mask.
fn first_column(log: &Log, fold: &Fold, p: usize, walk: &mut Walk, out: &mut Column<F16>) {
    for c in 1..fold.chunks + 1 {
        out.0[c - 1] = walk.left(log, p * fold.chunks + c - 1);
    }
}

/// The first fold's products (as products), with u read from the log as it goes, so that it is never held whole.
/// The first fold is never the masked one unless the log is short; then the caller uses products on a held vector.
pub fn first_products(fold: &Fold, log: &Log, gamma: F16) -> Vec<F16> {
    let nodes = fold.nodes();
    let (mut sums, mut cu, mut cv) = (Column::<F16>::new(fold), Column::new(fold), Column::new(fold));
    let mut walk = Walk::new(gamma);
    for p in 0..fold.n {
        first_column(log, fold, p, &mut walk, &mut cu);
        cv.read(&log.ys, fold, p, 0u32);
        cu.extend(fold);
        cv.extend(fold);
        for i in 0..nodes.len() {
            if nodes[i] != fold.chunks as u32 {
                sums.0[i] = sums.0[i].plus(cu.0[i].scale(cv.0[i]));
            }
        }
    }
    at_shown(fold, &sums)
}

/// The first claim's left side at the coin, read from the log.
pub fn first_at_coin(fold: &Fold, log: &Log, gamma: F16, lambda: &[F16]) -> Vec<F16> {
    let mut out = Vec::with_capacity(fold.n);
    let (mut walk, mut col) = (Walk::new(gamma), Column::new(fold));
    for p in 0..fold.n {
        first_column(log, fold, p, &mut walk, &mut col);
        let mut sum = F16::ZERO;
        for b in 0..fold.chunks {
            sum = sum.plus(col.0[b].times(lambda[b]));
        }
        out.push(sum);
    }
    out
}

/// The first claim's left side held whole, for a log short enough that its first fold is the masked one.
pub fn first_left(log: &Log, gamma: F16) -> Vec<F16> {
    let mut out = Vec::with_capacity(log.pairs());
    let mut walk = Walk::new(gamma);
    for i in 0..log.pairs() {
        out.push(walk.left(log, i));
    }
    out
}

/// The right vector of the first claim.
pub fn first_right(log: &Log) -> &[u32] {
    &log.ys
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(x: u32) -> F16 {
        let mut v = [0u32; 16];
        v[0] = x;
        v[3] = (x * 7 + 1) % crate::field::Q;
        crate::extension::Ext(v)
    }

    // In the clear, one lane: a true claim folds to a true pair, and a false one fails at the end.
    fn folds_to_truth(len: usize, lie: bool) -> bool {
        let u: Vec<F16> = (0..len).map(|i| f(3 * i as u32 + 1)).collect();
        let v: Vec<u32> = (0..len).map(|i| (5 * i as u32 + 2) % 1000).collect();
        let mut z = F16::ZERO;
        for i in 0..len {
            z = z.plus(u[i].scale(v[i]));
        }
        if lie {
            z = z.plus(F16::of(1));
        }
        let plan = schedule(len);
        let (mut uu, mut vv): (Vec<F16>, Vec<F16>) = (u, v.iter().map(|x| F16::of(*x)).collect());
        let mut coin = 1234567u32;
        for (step, &chunks) in plan.iter().enumerate() {
            let masked = step + 1 == plan.len();
            let fold = Fold::new(chunks, uu.len(), masked);
            let masks = (f(99), f(77));
            let h = products(&fold, &uu, &vv, masks);
            coin = coin.wrapping_mul(48271) % crate::field::Q;
            let r = f(coin).plus(crate::extension::Ext([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]));
            let lambda = lagrange_at(&fold.base, r);
            z = claim_at_coin(&fold, &h, z, r);
            uu = at_coin(&fold, &uu, &lambda, masks.0);
            vv = at_coin(&fold, &vv, &lambda, masks.1);
        }
        uu.len() == 1 && uu[0].times(vv[0]) == z
    }

    #[test]
    fn folds_keep_true_claims_and_catch_false_ones() {
        for len in [1, 2, 15, 16, 17, 255, 300, 4097] {
            assert!(folds_to_truth(len, false), "true claim of length {len}");
            assert!(!folds_to_truth(len, true), "false claim of length {len}");
        }
        assert_eq!(schedule(4097), alloc::vec![16, 16, 16, 2]);
    }

    #[test]
    fn the_first_fold_read_as_it_goes_equals_the_fold_of_the_held_vector() {
        let mut log = Log::default();
        for s in 0..40u32 {
            let mut show = Show::new(crate::shows::Kind::Keep);
            for p in 0..(s % 5) {
                show.pair(7 * s + p + 1, 11 * p + s + 2);
            }
            show.plus(s);
            log.record(&show, 3 * s + 1);
        }
        let gamma = f(12345);
        let held = first_left(&log, gamma);
        let fold = Fold::new(4, log.pairs(), false);
        let ys = first_right(&log);
        assert_eq!(first_products(&fold, &log, gamma), products(&fold, &held, ys, (F16::ZERO, 0u32)));
        let lambda = lagrange_at(&fold.base, f(999));
        assert_eq!(first_at_coin(&fold, &log, gamma, &lambda), at_coin(&fold, &held, &lambda, F16::ZERO));
        // A control: another gamma gives another fold.
        assert_ne!(first_products(&fold, &log, f(54321)), products(&fold, &held, ys, (F16::ZERO, 0u32)));
    }

    #[test]
    fn coins_on_nodes_are_found() {
        let fold = Fold::new(16, 300, false);
        assert!(on_node(&fold, F16::of(1)) && on_node(&fold, F16::of(31)));
        assert!(!on_node(&fold, F16::of(0)) && !on_node(&fold, F16::of(32)) && !on_node(&fold, f(1)));
        let masked = Fold::new(5, 5, true);
        assert!(
            on_node(&masked, F16::of(0)) && on_node(&masked, F16::of(10)) && !on_node(&masked, F16::of(11))
        );
    }
}
