//! The check by a single prover: rows in wires read at one point, and their folding.
use super::Big;
use super::Side;
use super::Whole;
use super::fold_whole;
use super::slots;
use super::slots::Weighed;
use crate::Abort;
use crate::firm::tally;
use crate::fp;
use crate::fp::P;
use crate::fq::F;
use crate::gr;
use crate::hash::Digest;
use crate::k::K;
use crate::lam;
use crate::lam::Lam;
use crate::lam::Poly;
use crate::large::Six;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::firm::Test;
use crate::program::least;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// The rings of accounts, in their order.
pub const RINGS: [Ring; COUNT] = [Ring::K, Ring::F, Ring::P26, Ring::L(17), Ring::L(22), Ring::Large6];
/// Their number.
pub const COUNT: usize = 6;
/// The bits of all arithmetic in the rings over 2^n.
const BITS: usize = 32;

/// Rows over a check ring. Row i is lin[i] plus the products from ends[i - 1] up to ends[i].
#[derive(Default)]
pub struct Rows<T: DefaultIsZeroes> {
    pub(crate) lin: Vec<T>,
    ends: Vec<usize>,
    left: Vec<T>,
    right: Vec<T>,
    /// For each input the row that it ends, and the product whose right factor it is.
    inputs: Vec<(usize, usize)>,
}

impl<T: DefaultIsZeroes> Drop for Rows<T> {
    fn drop(&mut self) {
        self.lin.zeroize();
        self.left.zeroize();
        self.right.zeroize();
    }
}

/// Appends, and wipes the old buffer if the vector moves. A vector that starts empty and grows by this call alone is full
/// at 64 (2^k - 1) entries.
fn push<T: DefaultIsZeroes>(v: &mut Vec<T>, x: T) {
    let more = v.len() + 64;
    if more & (more - 1) == 0 {
        let mut wider = Vec::with_capacity(v.len() + more);
        wider.extend_from_slice(v);
        v.zeroize();
        *v = wider;
    }
    v.push(x);
}

impl<T: DefaultIsZeroes> Rows<T> {
    /// A product of the next row.
    pub fn product(&mut self, left: T, right: T) -> usize {
        push(&mut self.left, left);
        push(&mut self.right, right);
        self.left.len() - 1
    }

    /// Ends a row.
    pub fn row(&mut self, lin: T) -> usize {
        push(&mut self.lin, lin);
        self.ends.push(self.left.len());
        self.lin.len() - 1
    }

    /// An input for the value of a row, which is then the right factor of a product.
    pub fn input(&mut self, row: usize, product: usize) {
        self.inputs.push((row, product));
    }
}

fn value<T: Big>(r: &Rows<T>, i: usize) -> T {
    let from = if i == 0 { 0 } else { r.ends[i - 1] };
    T::dot(&r.left[from..r.ends[i]], &r.right[from..r.ends[i]]).plus(&r.lin[i])
}

fn add<T: Big>(a: &mut Rows<T>, b: &Rows<T>) {
    for i in 0..a.lin.len() {
        a.lin[i] = a.lin[i].plus(&b.lin[i]);
    }
    for i in 0..a.left.len() {
        a.left[i] = a.left[i].plus(&b.left[i]);
        a.right[i] = a.right[i].plus(&b.right[i]);
    }
}

fn inner<T: Big>(r: &Rows<T>) -> Data {
    let mut out = Vec::with_capacity(r.inputs.len());
    for k in 0..r.inputs.len() {
        out.push(value(r, r.inputs[k].0));
    }
    T::wrap(out)
}

fn enter<T: Big>(r: &mut Rows<T>, inputs: &Data) {
    for k in 0..r.inputs.len() {
        let (row, product) = r.inputs[k];
        r.lin[row] = r.lin[row].minus(&T::of(inputs)[k]);
        r.right[product] = T::of(inputs)[k];
    }
}

fn values<T: Big>(r: &Rows<T>) -> Data {
    let mut out = Vec::with_capacity(r.lin.len());
    for i in 0..r.lin.len() {
        out.push(value(r, i));
    }
    T::wrap(out)
}

/// The rows of a dot modulo p, lane by lane as in the engine, with the columns along the basis.
pub struct Grid {
    /// Lanes of an entry, rows, columns and terms.
    pub sizes: [usize; 4],
    /// The sides, row by row or column by column, term by term.
    pub left: Vec<u32>,
    pub right: Vec<u32>,
    pub lin: Vec<u32>,
    /// The first of the inputs for its lanes, and the first of those that form its right side.
    pub ends: Option<usize>,
    pub reads: Option<usize>,
}

impl Drop for Grid {
    fn drop(&mut self) {
        self.left.zeroize();
        self.right.zeroize();
        self.lin.zeroize();
    }
}

/// Adds x times y, lane by lane.
#[inline(always)]
fn add_lanes(to: &mut [u32], x: &[u32], y: &[u32]) {
    for o in 0..to.len() {
        to[o] = fp::reduce(x[o].wrapping_mul(y[o]).wrapping_add(to[o]));
    }
}

impl Grid {
    fn values(&self) -> Vec<u32> {
        let [outer, rows, cols, inner] = self.sizes;
        let mut out = self.lin.clone();
        for i in 0..rows * cols {
            for b in 0..inner {
                let (x, y) = (
                    &self.left[(i / cols * inner + b) * outer..],
                    &self.right[(i % cols * inner + b) * outer..],
                );
                add_lanes(&mut out[i * outer..(i + 1) * outer], x, y);
            }
        }
        out
    }

    /// The weighted sum of the rows of the left side, at term b and lane o.
    fn weighed(&self, w: &[P], b: usize, o: usize) -> P {
        let ([outer, rows, _, inner], mut x) = (self.sizes, fp::Sum::default());
        for r in 0..rows {
            x.add_shifted(self.left[(r * inner + b) * outer + o], 0, &w[r * outer + o]);
            if (r + 1) % fp::TERMS == 0 {
                let held = x.reduce();
                x = fp::Sum::default();
                x.add_shifted(1, 0, &held);
            }
        }
        let out = x.reduce();
        x.zeroize();
        out
    }

    fn weigh(&self, coins: &mut Stream, pile: &mut Pile<P>) {
        let ([outer, rows, cols, inner], mut w) = (self.sizes, Vec::new());
        P::draw_many(coins, rows * outer, &mut w);
        for b in 0..inner {
            for o in 0..outer {
                let mut y = along(&self.right, b * outer + o, inner * outer, cols);
                pile.x.push(self.weighed(&w, b, o));
                pile.y.push(y);
                y.zeroize();
            }
        }
        for i in 0..rows * outer {
            let mut row = along(&self.lin, i / outer * cols * outer + i % outer, outer, cols);
            pile.z = pile.z.minus(&w[i].times(&row));
            row.zeroize();
        }
    }
}

/// The element with count coefficients from v, from place at on at a distance of step.
fn along(v: &[u32], at: usize, step: usize, count: usize) -> P {
    let mut out = [0; fp::DEGREE];
    for c in 0..count {
        out[c] = v[at + c * step];
    }
    P(out)
}

/// The rows of a bundle with stars modulo 2^17, one for each of its points, where lane d points + i stands in point i
/// times z^d. Points of the Galois ring do not lie along the basis, so point 256 g + i has the weight omega_g zeta^i.
pub struct Star {
    pub e: Small,
    /// The linear parts, in m planes.
    pub lin: Vec<u64>,
    /// For each star its first lane, the number of its right side and its left side with the weight of its slot.
    pub lefts: Vec<(usize, usize, Vec<u64>)>,
    pub rights: Vec<Vec<u64>>,
}

/// Adds count lanes, in m planes, from lane at on to the points of a bundle.
pub fn lay(e: Small, points: &mut [u64], x: &[u64], at: usize) {
    let (len, count, by) = (points.len() / e.m, x.len() / e.m, gr::columns(e, &gr::ONE));
    for l in 0..count {
        let mut value = [0; 8];
        for c in 0..e.m {
            value[c] = x[c * count + l];
        }
        value = gr::mul(e, &value, &by[(at + l) / len]);
        for c in 0..e.m {
            let to = &mut points[c * len + (at + l) % len];
            *to = to.wrapping_add(value[c]);
        }
        value.zeroize();
    }
}

impl Drop for Star {
    fn drop(&mut self) {
        self.lin.zeroize();
        for i in 0..self.lefts.len() {
            self.lefts[i].2.zeroize();
        }
        self.rights.zeroize();
    }
}

fn add_words(a: &mut [u64], b: &[u64]) {
    for i in 0..a.len() {
        a[i] = a[i].wrapping_add(b[i]);
    }
}

/// Adds the sum over c of by[c] times coordinate c of a lane, or subtracts it.
fn weighted(to: &mut Poly<u32>, by: &[Poly<u32>], planes: &[u64], lane: usize, minus: bool) {
    let count = planes.len() / by.len();
    for c in 0..by.len() {
        let x = planes[c * count + lane] as u32;
        lam::add_scaled(to, &by[c], if minus { x.wrapping_neg() } else { x });
    }
}

fn narrow(v: &[Lam]) -> Vec<Poly<u32>> {
    let mut out = Vec::with_capacity(v.len());
    for i in 0..v.len() {
        out.push(lam::read(&v[i].0));
    }
    out
}

fn times_all(z: &[Lam], w: &Lam) -> Vec<Lam> {
    let mut out = Vec::with_capacity(z.len());
    for c in 0..z.len() {
        out.push(z[c].times(w, BITS));
    }
    out
}

/// zeta^0 to zeta^256.
fn powers_of(zeta: &Lam) -> Vec<Lam> {
    let mut powers = vec![Lam::node(1); 257];
    for i in 0..256 {
        powers[i + 1] = powers[i].times(zeta, BITS);
    }
    powers
}

/// The weights of a bundle: the images of z^c, zeta and then each omega, and the powers of zeta.
struct Weights {
    z: Vec<Lam>,
    w: Vec<Lam>,
    powers: Vec<Lam>,
}

impl Weights {
    /// W_i and zeta W_(i - 1) for the star from lane at on, among count points: their sum if i is 0, and else their
    /// difference.
    fn step(&self, count: usize, at: usize, i: usize) -> Lam {
        let mut ends = [Lam::ZERO; 2];
        for n in 0..2 {
            let lane = at + (i + 255 * n) % 256;
            let weight = self.w[1 + lane % count / 256].times(&self.powers[lane % count % 256 + n], BITS);
            ends[n] = weight.times(&self.z[lane / count], BITS);
        }
        if i == 0 { ends[0].plus(&ends[1], BITS) } else { ends[0].minus(&ends[1], BITS) }
    }
}

/// Adds to entry b the lane b + i of its group of 256, or subtracts it where it wraps.
fn add_turned(sum: &mut [Poly<u32>], by: &[Poly<u32>], left: &[u64], i: usize) {
    for b in 0..sum.len() {
        let from = b - b % 256 + (b + i) % 256;
        weighted(&mut sum[b], by, left, from, b % 256 + i > 255);
    }
}

/// From L_b - zeta L_(b + 1) to L_b, in a group of 256. over is 1 / (zeta^256 + 1).
fn unwind(x: &mut [Lam], by: &Weights, over: &Lam) {
    let mut next = Lam::ZERO.minus(&Lam::dot(&by.powers[..256], x).times(over, BITS), BITS);
    for k in 0..256 {
        next = next.times(&by.w[0], BITS).plus(&x[255 - k], BITS);
        x[255 - k] = next;
    }
    next.zeroize();
}

impl Star {
    fn products(&self) -> usize {
        let mut out = 0;
        for i in 0..self.rights.len() {
            out += self.rights[i].len() / self.e.m;
        }
        out
    }

    fn like(&self, b: &Star) -> bool {
        let mut good = (self.lin.len() == b.lin.len()) & (self.lefts.len() == b.lefts.len());
        good &= self.rights.len() == b.rights.len();
        for i in 0..if good { self.lefts.len() } else { 0 } {
            let (x, y) = (&self.lefts[i], &b.lefts[i]);
            good &= (x.0 == y.0) & (x.1 == y.1) & (x.2.len() == y.2.len());
        }
        for i in 0..if good { self.rights.len() } else { 0 } {
            good &= self.rights[i].len() == b.rights[i].len();
        }
        good
    }

    fn add(&mut self, b: &Star) {
        add_words(&mut self.lin, &b.lin);
        for k in 0..self.lefts.len() {
            add_words(&mut self.lefts[k].2, &b.lefts[k].2);
        }
        for k in 0..self.rights.len() {
            add_words(&mut self.rights[k], &b.rights[k]);
        }
    }

    /// All its values.
    fn constants(&self) -> Vec<u64> {
        let mut all = self.lin.clone();
        for k in 0..self.lefts.len() {
            all.extend_from_slice(&self.lefts[k].2);
        }
        for k in 0..self.rights.len() {
            all.extend_from_slice(&self.rights[k]);
        }
        all
    }

    /// The bits of all rows, joined.
    fn any(&self) -> u64 {
        let (mut rows, mut out) = (self.lin.clone(), 0);
        for i in 0..self.lefts.len() {
            let (at, right, left) = &self.lefts[i];
            let mut star = lam::star(self.e, left, &self.rights[*right], 17);
            lay(self.e, &mut rows, &star, *at);
            star.zeroize();
        }
        for i in 0..rows.len() {
            out |= rows[i] & gr::mask(17);
        }
        rows.zeroize();
        out
    }

    /// The linear parts of the rows from..to of one group under the powers of zeta, plane by plane.
    fn group(&self, powers: &[Lam], from: usize, to: usize, sums: &mut [Lam]) {
        let count = self.lin.len() / self.e.m;
        sums.fill(Lam::ZERO);
        for i in from..to {
            for c in 0..self.e.m {
                lam::add_scaled(&mut sums[c].0, &powers[i % 256].0, self.lin[c * count + i]);
            }
        }
    }

    /// Takes the weighted linear parts off z.
    fn linear(&self, by: &Weights, z: &mut Lam) {
        let (count, mut sums) = (self.lin.len() / self.e.m, vec![Lam::ZERO; self.e.m]);
        for g in 0..count.div_ceil(256) {
            let to = if count < 256 * (g + 1) { count } else { 256 * (g + 1) };
            self.group(&by.powers, 256 * g, to, &mut sums);
            *z = z.minus(&Lam::dot(&times_all(&by.z, &by.w[1 + g]), &sums), BITS);
        }
        sums.zeroize();
    }

    /// Adds L_b - zeta L_(b + 1) of all stars on the right side r.
    fn steps(&self, by: &Weights, r: usize, sum: &mut [Poly<u32>]) {
        let count = self.lin.len() / self.e.m;
        for k in 0..256 * self.lefts.len() {
            let ((at, right, left), i) = (&self.lefts[k / 256], k % 256);
            if (*right == r) & ((i == 0) | ((*at + i) % count).is_multiple_of(256)) {
                add_turned(sum, &narrow(&times_all(&by.z, &by.step(count, *at, i))), left, i);
            }
        }
    }

    /// Appends the entries of the right side r, and the sums of the left sides on it.
    fn side(&self, by: &Weights, over: &Lam, r: usize, pile: &mut Pile<Lam>) {
        let (first, len) = (pile.x.len(), self.rights[r].len() / self.e.m);
        let (mut sum, plain) = (vec![lam::zero::<u32>(); len], narrow(&by.z));
        self.steps(by, r, &mut sum);
        for b in 0..len {
            pile.x.push(Lam::of(&sum[b], BITS));
            sum[b] = lam::zero();
            weighted(&mut sum[b], &plain, &self.rights[r], b, false);
            pile.y.push(Lam::of(&sum[b], BITS));
        }
        sum.zeroize();
        for l in 0..len / 256 {
            unwind(&mut pile.x[first + 256 * l..first + 256 * (l + 1)], by, over);
        }
    }

    /// With W_i for the weights of the 256 lanes of a star, entry b of its left side is L_b, the sum of W_i x_(b + i).
    /// L_b - zeta L_(b + 1) reads x only where W_i is not zeta W_(i - 1), and L_256 = -L_0.
    #[inline(never)]
    fn weigh(&self, coins: &mut Stream, pile: &mut Pile<Lam>, without: u64) {
        let (z, count, mut w) = (Lam::powers(self.e, BITS), self.lin.len() / self.e.m, Vec::new());
        Lam::draw_many(coins, 1 + count.div_ceil(256), &mut w);
        if crate::rule::off(without, crate::rule::ROW_WEIGHTS) {
            w[1..].fill(Lam::node(1));
        }
        let powers = powers_of(&w[0]);
        let over = Lam::of(&lam::inverse(&powers[256].plus(&powers[0], BITS).0, BITS), BITS);
        let by = Weights { z, w, powers };
        self.linear(&by, &mut pile.z);
        for r in 0..self.rights.len() {
            self.side(&by, &over, r, pile);
        }
    }
}

impl Grid {
    fn like(&self, b: &Grid) -> bool {
        self.sizes == b.sizes && self.ends == b.ends && self.reads == b.reads
    }

    fn add(&mut self, b: &Grid) {
        add_residues(&mut self.left, &b.left);
        add_residues(&mut self.right, &b.right);
        add_residues(&mut self.lin, &b.lin);
    }

    /// Writes the values of its lanes where they are inputs.
    fn inner(&self, shorts: &mut [u32]) {
        if let Some(at) = self.ends {
            let mut lanes = self.values();
            shorts[at..at + lanes.len()].copy_from_slice(&lanes);
            lanes.zeroize();
        }
    }

    fn enter(&mut self, shorts: &[u32]) {
        if let Some(at) = self.ends {
            take_residues(&mut self.lin, &shorts[at..]);
        }
        if let Some(at) = self.reads {
            let len = self.right.len();
            self.right.copy_from_slice(&shorts[at..at + len]);
        }
    }

    /// The bits of all rows, joined.
    fn any(&self) -> u64 {
        let (mut lanes, mut any) = (self.values(), 0);
        for l in 0..lanes.len() {
            any |= lanes[l] as u64;
        }
        lanes.zeroize();
        any
    }
}

fn add_residues(a: &mut [u32], b: &[u32]) {
    for i in 0..a.len() {
        a[i] = fp::add(a[i], b[i]);
    }
}

fn take_residues(a: &mut [u32], b: &[u32]) {
    for i in 0..a.len() {
        a[i] = fp::sub(a[i], b[i]);
    }
}

/// Three vectors, end to end.
fn joined<T: Copy>(a: &[T], b: &[T], c: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len() + b.len() + c.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(c);
    out
}

fn constants<T: Big>(r: &Rows<T>) -> Data {
    T::wrap(joined(&r.lin, &r.left, &r.right))
}

fn size<T: Big>(r: &Rows<T>) -> [usize; 3] {
    [r.lin.len(), r.left.len(), r.inputs.len()]
}

/// The block counts for this many products.
fn blocks(products: usize) -> Vec<usize> {
    if products > 0 { least(products, 0) } else { Vec::new() }
}

/// The bits of all entries, joined.
fn any_k(x: &[K]) -> u64 {
    let mut any = 0;
    for i in 0..x.len() {
        any |= x[i].0[0] | x[i].0[1] | x[i].0[2] | x[i].0[3];
    }
    any
}

fn any_f(x: &[F]) -> u64 {
    let mut any = 0;
    for i in 0..x.len() * 11 {
        any |= x[i / 11].0[i % 11] as u64;
    }
    any
}

fn any_p(x: &[P]) -> u64 {
    let mut any = 0;
    for i in 0..x.len() * fp::DEGREE {
        any |= x[i / fp::DEGREE].0[i % fp::DEGREE] as u64;
    }
    any
}

fn any_l(x: &[Lam], n: usize) -> u64 {
    let mut any = 0;
    for i in 0..256 * x.len() {
        any |= x[i / 256].0[i % 256] & gr::mask(n);
    }
    any
}

fn any_large(x: &[Six]) -> u64 {
    let mut any = 0;
    for i in 0..6 * x.len() {
        any |= x[i / 6].0[i % 6];
    }
    any
}

/// All rows of a statement.
#[derive(Default)]
pub struct Book {
    pub k: Rows<K>,
    pub f: Rows<F>,
    pub p: Rows<P>,
    /// Modulo 2^17 and 2^22, and modulo the large prime.
    pub a: Rows<Lam>,
    pub b: Rows<Lam>,
    pub g: Rows<Six>,
    pub stars: Vec<Star>,
    pub grids: Vec<Grid>,
    /// The inputs modulo p, and the rows over P that read one of them, with a factor.
    pub shorts: usize,
    pub spent: Vec<(usize, usize, u32)>,
}

impl Book {
    /// Rows, products and whole inputs in each ring.
    pub fn sizes(&self) -> [[usize; 3]; COUNT] {
        let (mut p, mut a) = (size(&self.p), size(&self.a));
        for i in 0..self.stars.len() {
            a[0] += self.stars[i].lin.len() / self.stars[i].e.m;
            a[1] += self.stars[i].products();
        }
        for i in 0..self.grids.len() {
            p[0] += self.grids[i].lin.len();
            p[1] += self.grids[i].sizes[0] * self.grids[i].sizes[3];
        }
        [size(&self.k), size(&self.f), p, a, size(&self.b), size(&self.g)]
    }

    /// The block counts of each ring.
    pub fn blocks(&self) -> [Vec<usize>; COUNT] {
        let [k, f, p, a, b, g] = self.sizes();
        [blocks(k[1]), blocks(f[1]), blocks(p[1]), blocks(a[1]), blocks(b[1]), blocks(g[1])]
    }

    /// Whether the rows of both end at the same products.
    fn ends_like(&self, b: &Book) -> bool {
        let good = (self.k.ends == b.k.ends) & (self.f.ends == b.f.ends) & (self.p.ends == b.p.ends);
        good & (self.a.ends == b.a.ends) & (self.b.ends == b.b.ends) & (self.g.ends == b.g.ends)
    }

    /// Whether both have one shape.
    pub fn like(&self, b: &Book) -> bool {
        let mut good = (self.sizes() == b.sizes()) & (self.shorts == b.shorts) & (self.spent == b.spent);
        good &= self.ends_like(b);
        good &= (self.grids.len() == b.grids.len()) & (self.stars.len() == b.stars.len());
        for i in 0..if good { self.stars.len() } else { 0 } {
            good &= self.stars[i].like(&b.stars[i]);
        }
        for i in 0..if good { self.grids.len() } else { 0 } {
            good &= self.grids[i].like(&b.grids[i]);
        }
        good
    }

    /// Adds a book of the same shape.
    pub fn add(&mut self, b: &Book) {
        add(&mut self.k, &b.k);
        add(&mut self.f, &b.f);
        add(&mut self.p, &b.p);
        add(&mut self.a, &b.a);
        add(&mut self.b, &b.b);
        add(&mut self.g, &b.g);
        for i in 0..self.stars.len() {
            self.stars[i].add(&b.stars[i]);
        }
        for i in 0..self.grids.len() {
            self.grids[i].add(&b.grids[i]);
        }
    }

    /// All its values, which are public in a shadow: three fields, the grids, the other three rings and the stars.
    pub fn constants(&self) -> Vec<(Ring, Data)> {
        let mut out = vec![
            (Ring::K, constants(&self.k)),
            (Ring::F, constants(&self.f)),
            (Ring::P26, constants(&self.p)),
        ];
        for i in 0..self.grids.len() {
            let g = &self.grids[i];
            out.push((Ring::Short, Data::Residues(joined(&g.lin, &g.left, &g.right))));
        }
        out.push((RINGS[3], constants(&self.a)));
        out.push((RINGS[4], constants(&self.b)));
        out.push((RINGS[5], constants(&self.g)));
        for i in 0..self.stars.len() {
            out.push((Ring::Z(17), Data::Wide(self.stars[i].constants())));
        }
        out
    }

    /// The values of the inner forms: modulo p, and then in each ring.
    pub fn inner(&self) -> [Data; 1 + COUNT] {
        let mut shorts = vec![0; self.shorts];
        for i in 0..self.grids.len() {
            self.grids[i].inner(&mut shorts);
        }
        let (a, b, g) = (inner(&self.a), inner(&self.b), inner(&self.g));
        [Data::Residues(shorts), inner(&self.k), inner(&self.f), inner(&self.p), a, b, g]
    }

    /// Puts the wires of the inputs in their places.
    pub fn enter(&mut self, inputs: &[Data]) {
        let shorts = inputs[0].residues();
        for i in 0..self.grids.len() {
            self.grids[i].enter(shorts);
        }
        for i in 0..self.spent.len() {
            let (row, at, factor) = self.spent[i];
            self.p.lin[row].0[0] = fp::add(self.p.lin[row].0[0], fp::mul(shorts[at], factor));
        }
        enter(&mut self.k, &inputs[1]);
        enter(&mut self.f, &inputs[2]);
        enter(&mut self.p, &inputs[3]);
        enter(&mut self.a, &inputs[4]);
        enter(&mut self.b, &inputs[5]);
        enter(&mut self.g, &inputs[6]);
    }

    /// Whether all rows are zero.
    pub fn holds(&self) -> bool {
        let mut any = any_k(values(&self.k).k()) | any_f(values(&self.f).f()) | any_p(values(&self.p).p());
        any |= any_l(values(&self.a).l(), 17) | any_l(values(&self.b).l(), 22);
        any |= any_large(values(&self.g).large());
        for i in 0..self.stars.len() {
            any |= self.stars[i].any();
        }
        for i in 0..self.grids.len() {
            any |= self.grids[i].any();
        }
        ct::open(((any | any.wrapping_neg()) >> 63) as u32) == 0
    }

    /// Draws one weight for each row and for each group of a grid, ring by ring, but zeta and one omega for each 256 rows
    /// of a star. last holds x_0 for each ring.
    pub fn weigh(&self, coins: &mut Stream, last: &[Data; COUNT], without: u64) -> Piles {
        let room = self.sizes();
        let (k, f) =
            (Pile::of(&self.k, room[0][1], coins, without), Pile::of(&self.f, room[1][1], coins, without));
        let mut p = Pile::of(&self.p, room[2][1], coins, without);
        for i in 0..self.grids.len() {
            self.grids[i].weigh(coins, &mut p);
        }
        let mut a = Pile::of(&self.a, room[3][1], coins, without);
        for i in 0..self.stars.len() {
            self.stars[i].weigh(coins, &mut a, without);
        }
        let (b, g) =
            (Pile::of(&self.b, room[4][1], coins, without), Pile::of(&self.g, room[5][1], coins, without));
        let mut out = Piles { k, f, p, a, b, g };
        out.k.end(&last[0]);
        out.f.end(&last[1]);
        out.p.end(&last[2]);
        out.a.end(&last[3]);
        out.b.end(&last[4]);
        out.g.end(&last[5]);
        out
    }
}

/// The claim <x, y> = z in one ring.
struct Pile<T: Big> {
    x: Vec<T>,
    y: Vec<T>,
    z: T,
}

impl<T: Big> Drop for Pile<T> {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
    }
}

impl<T: Big> Pile<T> {
    fn of(r: &Rows<T>, room: usize, coins: &mut Stream, without: u64) -> Pile<T> {
        let (mut w, mut x, mut y, mut at) =
            (Vec::new(), Vec::with_capacity(room + 1), Vec::with_capacity(room + 1), 0);
        T::draw_many(coins, r.lin.len(), &mut w);
        if crate::rule::off(without, crate::rule::ROW_WEIGHTS) {
            w.fill(T::node(1));
        }
        for i in 0..r.lin.len() {
            for t in at..r.ends[i] {
                x.push(w[i].times(&r.left[t]));
            }
            at = r.ends[i];
        }
        y.extend_from_slice(&r.right);
        Pile { x, y, z: T::default().minus(&T::dot(&w, &r.lin)) }
    }

    fn end(&mut self, last: &Data) {
        if !self.x.is_empty() {
            self.x.push(T::of(last)[0]);
            self.y.push(T::default());
        }
    }

    fn values(&self, b: usize) -> Data {
        let (mut sums, mut inner) = (vec![T::default(); b * b], [T::default(); 8]);
        T::pairs(&self.x, &self.y, b, self.x.len().div_ceil(b), &mut sums);
        for m in 0..b {
            for n in m + 1..b {
                sums[m * b + n] = sums[m * b + n].minus(&sums[m * b + m]).minus(&sums[n * b + n]);
            }
        }
        let mut out = Vec::with_capacity(2 * b - 2);
        for m in 1..b {
            out.push(sums[m * b + m]);
        }
        for node in b..2 * b - 1 {
            let at = T::basis(b, &T::node(node));
            for m in 0..b {
                inner[m] = T::dot(&at, &sums[m * b..(m + 1) * b]);
            }
            out.push(T::dot(&at, &inner[..b]));
        }
        sums.zeroize();
        inner.zeroize();
        T::wrap(out)
    }

    fn fold(&mut self, kept: &Data, coins: &mut Stream) -> bool {
        let (kept, mut coin) = (T::of(kept), Vec::new());
        T::draw_many(coins, 1, &mut coin);
        let b = kept.len() / 2 + 1;
        if coin[0].is_node() {
            return false;
        }
        let (near, far) = (T::basis(b, &coin[0]), T::basis(2 * b - 1, &coin[0]));
        let mut first = self.z;
        for m in 1..b {
            first = first.minus(&kept[m - 1]);
        }
        self.z = far[0].times(&first).plus(&T::dot(&far[1..], kept));
        first.zeroize();
        let size = self.x.len().div_ceil(b);
        fold_whole(&mut self.x, &near, size);
        fold_whole(&mut self.y, &near, size);
        true
    }

    /// x Y - Z + theta (X - x), where only a shadow takes x off, or -Z.
    fn delta(&self, x: &Data, shadow: bool, coins: &mut Stream) -> Data {
        let mut out = T::default().minus(&self.z);
        if !self.x.is_empty() {
            let (x, mut theta) = (T::of(x)[0], Vec::new());
            T::draw_many(coins, 1, &mut theta);
            let left = if shadow { self.x[0].minus(&x) } else { self.x[0] };
            out = out.plus(&x.times(&self.y[0])).plus(&theta[0].times(&left));
        }
        T::wrap(vec![out])
    }
}

/// The claims of all rings, by the numbers of RINGS.
pub struct Piles {
    k: Pile<K>,
    f: Pile<F>,
    p: Pile<P>,
    a: Pile<Lam>,
    b: Pile<Lam>,
    g: Pile<Six>,
}

impl Piles {
    /// G at the nodes 1 to 2b - 2.
    pub fn values(&self, ring: usize, b: usize) -> Data {
        match ring {
            0 => self.k.values(b),
            1 => self.f.values(b),
            2 => self.p.values(b),
            3 => self.a.values(b),
            4 => self.b.values(b),
            _ => self.g.values(b),
        }
    }

    /// Draws a coin and folds. False at a node.
    pub fn fold(&mut self, ring: usize, kept: &Data, coins: &mut Stream) -> bool {
        match ring {
            0 => self.k.fold(kept, coins),
            1 => self.f.fold(kept, coins),
            2 => self.p.fold(kept, coins),
            3 => self.a.fold(kept, coins),
            4 => self.b.fold(kept, coins),
            _ => self.g.fold(kept, coins),
        }
    }

    /// X after the last level.
    pub fn left(&self, ring: usize) -> Data {
        match ring {
            0 => Data::K(vec![self.k.x[0]]),
            1 => Data::F(vec![self.f.x[0]]),
            2 => Data::P(vec![self.p.x[0]]),
            3 => Data::L(vec![self.a.x[0]]),
            4 => Data::L(vec![self.b.x[0]]),
            _ => Data::Large(vec![self.g.x[0]]),
        }
    }

    /// The point of Delta, or its public term.
    pub fn delta(&self, ring: usize, x: &Data, shadow: bool, coins: &mut Stream) -> Data {
        match ring {
            0 => self.k.delta(x, shadow, coins),
            1 => self.f.delta(x, shadow, coins),
            2 => self.p.delta(x, shadow, coins),
            3 => self.a.delta(x, shadow, coins),
            4 => self.b.delta(x, shadow, coins),
            _ => self.g.delta(x, shadow, coins),
        }
    }
}

/// One ring of a check of a run, as the account of sender j reads it.
#[derive(Clone, Copy)]
pub struct Told<'a> {
    pub plan: &'a Plan,
    pub store: &'a Store,
    pub test: &'a Test,
    /// The number of the check, the sender and the digests of the run.
    pub check: usize,
    pub j: usize,
    pub views: &'a [Digest],
    /// The replies to its places of Open.
    pub opened: &'a [Data],
    pub shadow: bool,
    /// The weighted word, or minus the message: for each level, each place of Open and the tally.
    pub rest: &'a [Data],
    pub without: u64,
}

/// The weight of the sender at each slot. Order if a claim has groups.
fn senders<T: Weighed>(sides: &[Side<T>], plan: &Plan, j: usize) -> Result<Vec<T>, Abort> {
    let mut w = Vec::new();
    for s in 0..sides.len() {
        w.push(T::weight(&plan.terms, plan.parties.preparers, j, s));
        if !sides[s].groups.entries.is_empty() {
            return Err(Abort::Order);
        }
    }
    Ok(w)
}

/// The b blocks of x, read at node m, whose weights are at.
fn at_node<T: Big>(x: &[T], b: usize, m: usize, at: &[T]) -> Vec<T> {
    let size = x.len().div_ceil(b);
    let mut u = vec![T::default(); b * size];
    if (m >= b) & (size > 0) {
        u[..x.len()].copy_from_slice(x);
        T::mix(&mut u, at, size, size);
    }
    for i in 0..if m < b { size } else { 0 } {
        if m * size + i < x.len() {
            u[i] = x[m * size + i];
        }
    }
    u
}

/// The products of G_s at node m, times the weight of the slot.
fn node<T: Big>(rows: &mut Rows<T>, side: &Side<T>, w: &T, (b, m): (usize, usize), at: &[T]) {
    let (mut u, mut v) = (at_node(&side.x, b, m, at), at_node(&side.y, b, m, at));
    for i in 0..side.x.len().div_ceil(b) {
        rows.product(w.times(&u[i]), v[i]);
    }
    u.zeroize();
    v.zeroize();
}

/// The rows of a level with b blocks, from the rest of its message and its mask.
fn level<T: Big>(rows: &mut Rows<T>, sides: &[Side<T>], w: &[T], b: usize, rest: &[T], mask: &[T]) {
    for m in 1..2 * b - 1 {
        let at = T::basis(b, &T::node(m));
        for s in 0..sides.len() {
            node(rows, &sides[s], &w[s], (b, m), &at);
        }
        rows.row(rest[m - 1].minus(&w[0].times(&mask[m - 1])));
    }
}

/// The rows of all levels, each before its fold.
fn levels<T: Big>(rows: &mut Rows<T>, sides: &mut [Side<T>], w: &[T], t: Told) -> Result<(), Abort> {
    for l in 0..t.test.levels.len() {
        let step = &t.plan.steps[t.test.levels[l].0];
        let (Some(mask), Some(kept)) = (step.mask, step.out) else { return Err(Abort::Order) };
        level(rows, sides, w, t.test.blocks[l], T::of(&t.rest[l]), T::of(t.store.point(mask)));
        let (mut coin, view) = (Vec::new(), &t.views[t.test.weighed + 1 + l]);
        T::draw_many(&mut tally::coins(view, t.check, t.test.ring), 1, &mut coin);
        if !slots::fold(sides, t.plan, t.store, false, T::of(t.store.point(kept)), coin[0]) {
            return Err(Abort::Test);
        }
    }
    Ok(())
}

/// The row <X, Y> - Z of a slot, as an inner form.
fn form<T: Big>(rows: &mut Rows<T>, side: &Side<T>, lin: T) -> usize {
    for i in 0..side.x.len() {
        rows.product(side.x[i], side.y[i]);
    }
    rows.row(lin)
}

/// -Z in each slot, and if wanted the row of each slot that has products.
fn forms<T: Big>(rows: &mut Rows<T>, sides: &[Side<T>], wanted: bool) -> (Vec<T>, Vec<Option<usize>>) {
    let (mut parts, mut inner) = (Vec::with_capacity(sides.len()), vec![None; sides.len()]);
    for s in 0..sides.len() {
        parts.push(T::default().minus(&sides[s].z));
        if wanted & !sides[s].x.is_empty() {
            inner[s] = Some(form(rows, &sides[s], parts[s]));
        }
    }
    (parts, inner)
}

/// The rows of Open. Each adds x Y to the part of its slot.
fn opens<T: Big>(rows: &mut Rows<T>, sides: &[Side<T>], w: &[T], t: Told, parts: &mut [T]) {
    let rest = &t.rest[t.test.levels.len()..];
    for i in 0..t.test.lasts.len() {
        let s = t.test.lasts[i].slot;
        rows.row(w[s].times(&sides[s].x[0]).plus(&T::of(&rest[i])[0]));
        parts[s] = parts[s].plus(&T::of(&t.opened[i])[0].times(&sides[s].y[0]));
    }
}

/// x at a shadow, and else zero.
fn shown<T: Big>(shadow: bool, opened: &Data) -> T {
    if shadow { T::of(opened)[0] } else { T::default() }
}

/// The products of the tally on X - x.
fn on_lasts<T: Big>(rows: &mut Rows<T>, sides: &[Side<T>], w: &[T], t: Told) {
    for i in 0..t.test.lasts.len() {
        let (s, x) = (t.test.lasts[i].slot, shown::<T>(t.shadow, &t.opened[i]));
        rows.product(w[s].times(&T::of(t.store.point(t.test.lasts[i].blind))[0]), sides[s].x[0].minus(&x));
    }
}

/// An input for an inner form, if there is one.
fn input<T: Big>(rows: &mut Rows<T>, row: Option<usize>, product: usize) {
    if let Some(row) = row {
        rows.input(row, product);
    }
}

/// The products of the tally on the parts of the sum of the rows.
fn on_parts<T: Big>(rows: &mut Rows<T>, w: &[T], t: Told, parts: &[T], inner: &[Option<usize>]) {
    for s in 0..t.test.rows.len() {
        if let Some(blind) = t.test.rows[s] {
            let at = rows.product(w[s].times(&T::of(t.store.point(blind))[0]), parts[s]);
            input(rows, inner[s], at);
        }
    }
}

fn told<T: Weighed>(rows: &mut Rows<T>, t: Told) -> Result<(), Abort> {
    let mut coins = tally::coins(&t.views[t.test.weighed], t.check, t.test.ring);
    let mut sides = slots::split::<T>(t.plan, t.test, t.store, &mut coins, t.without, true);
    let w = senders(&sides, t.plan, t.j)?;
    levels(rows, &mut sides, &w, t)?;
    let tallied = !crate::rule::off(t.without, crate::firm::rule::TALLY_ROWS);
    let (mut parts, inner) = forms(rows, &sides, tallied & t.test.lasts.is_empty());
    opens(rows, &sides, &w, t, &mut parts);
    if tallied {
        on_lasts(rows, &sides, &w, t);
        on_parts(rows, &w, t, &parts, &inner);
        rows.row(T::of(&t.rest[t.test.levels.len() + t.test.lasts.len()])[0]);
    }
    parts.zeroize();
    Ok(())
}

impl Book {
    /// Adds the rows of the levels, of Open and of the tally.
    pub fn told(&mut self, t: Told) -> Result<(), Abort> {
        match t.test.ring {
            Ring::K => told(&mut self.k, t),
            Ring::F => told(&mut self.f, t),
            Ring::P26 => told(&mut self.p, t),
            Ring::L(17) => told(&mut self.a, t),
            _ => Err(Abort::Order),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_vector_moves_in_push_alone() {
        let mut v: Vec<u32> = Vec::new();
        for i in 0..5000 {
            let (at, full) = (v.as_ptr(), v.len() == v.capacity());
            push(&mut v, i);
            assert_eq!(full, ((i + 64) & (i + 63)) == 0);
            assert!(full || v.as_ptr() == at);
        }
    }

    /// The element with one bit in one word.
    fn one(word: usize, bit: usize) -> Lam {
        let mut x = Lam::ZERO;
        x.0[word] = 1 << bit;
        x
    }

    #[test]
    fn each_bit_of_a_row_counts() {
        for bit in 0..32 {
            for product in [false, true] {
                let row = |r: &mut Rows<Lam>| {
                    if product {
                        r.product(one(77, bit), one(0, 0));
                    }
                    r.row(if product { Lam::ZERO } else { one(77, bit) });
                };
                let (mut a, mut b) = (Book::default(), Book::default());
                row(&mut a.a);
                row(&mut b.b);
                assert_eq!((a.holds(), b.holds()), (bit >= 17, bit >= 22), "{bit}");
            }
        }
    }

    #[test]
    fn each_bit_of_a_star_counts() {
        let e = Small::of(4);
        for bit in 0..32 {
            for place in 0..3 {
                let (mut lin, mut left, mut right) =
                    (vec![0; e.m * 256], vec![0; e.m * 256], vec![0; e.m * 256]);
                match place {
                    0 => lin[300] = 1 << bit,
                    1 => (left[5], right[0]) = (1 << bit, 1),
                    _ => (left[0], right[0], lin[0]) = (1 << bit, 1, (1u64 << bit).wrapping_neg()),
                }
                let star = Star { e, lin, lefts: vec![(0, 0, left)], rights: vec![right] };
                let book = Book { stars: vec![star], ..Book::default() };
                assert_eq!(book.holds(), bit >= 17 || place == 2, "{bit} {place}");
            }
        }
    }

    #[test]
    fn each_lane_of_a_grid_counts() {
        let (left, right) = (vec![1, 2, 3, 4, 5, 6, 7, 8], vec![9, 8, 7, 6, 5, 4, 3, 2]);
        let grid = |lin: Vec<u32>| Grid {
            sizes: [2, 2, 2, 2],
            left: left.clone(),
            right: right.clone(),
            lin,
            ends: None,
            reads: None,
        };
        let less: Vec<u32> = grid(vec![0; 8]).values().iter().map(|x| fp::sub(0, *x)).collect();
        for lane in 0..=8 {
            for bit in 0..9 {
                let mut lin = less.clone();
                if lane < 8 {
                    lin[lane] = fp::add(lin[lane], 1 << bit);
                }
                let book = Book { grids: vec![grid(lin)], ..Book::default() };
                assert_eq!(book.holds(), lane == 8);
            }
        }
    }
}
