//! The check in one ring: the claim <X, Y> = Z on points, and levels that fold it, where inner products of
//! pairs of blocks give G. Level one reads small wires in place, except in dots, in stars and mod large::P.
mod bits;
mod dots;
#[cfg(feature = "firm")]
mod lam;
mod large;
mod primes;
#[cfg(feature = "firm")]
pub mod prove;
mod residues;
mod ring;
mod short;
#[cfg(feature = "firm")]
pub(crate) mod slots;
#[cfg(test)]
mod tests;
#[cfg(feature = "firm")]
pub(crate) mod trace;

use crate::fp::P;
use crate::fq::F;
use crate::k::K;
use crate::lam::Lam;
use crate::prime::Six;
use crate::program::Folds;
use crate::program::Form;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Wire;
use crate::rule;
use crate::store::Data;
use crate::store::Store;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// One group of lanes of a product, with the number of its weight.
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    left: Wire,
    right: Wire,
    group: usize,
    weight: usize,
}

/// The first level as its small part sees it: block m of eight holds the entries from m size on.
pub(crate) struct Groups<T> {
    entries: Vec<Entry>,
    weights: Vec<T>,
    size: usize,
}

/// A check ring.
pub(crate) trait Whole: Copy + DefaultIsZeroes {
    fn plus(&self, b: &Self) -> Self;
    fn minus(&self, b: &Self) -> Self;
    fn times(&self, b: &Self) -> Self;
    /// Appends count draws.
    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<Self>);
    fn node(m: usize) -> Self;
    fn is_node(&self) -> bool;
    fn basis(n: usize, at: &Self) -> Vec<Self>;
    /// The inner product of two vectors of one length.
    fn dot(a: &[Self], b: &[Self]) -> Self;
    fn of(data: &Data) -> &[Self];
    fn wrap(v: Vec<Self>) -> Data;
    /// v[i] becomes the sum of w[m] v[m size + i], for i under count.
    fn mix(v: &mut [Self], w: &[Self], size: usize, count: usize);
}

/// A check ring, with its small values.
pub(crate) trait Big: Whole {
    /// Lanes of a group.
    const PACK: usize;
    /// The weighted sum of a small line's rows, or of their linear parts alone. Mod prime::P it omits a star.
    fn rows(plan: &Plan, store: &Store, line: &Line, weights: &[Self], products: bool) -> Self;
    /// Appends the whole products of a line. With a dot it gives weighted linear parts and other products.
    fn joined(_: &Plan, _: &Store, _: &Line, _: &[Self], _: &mut Vec<Self>, _: &mut Vec<Self>) -> Self {
        Self::default()
    }
    /// Appends the whole products of the star of a small line.
    fn star(_: &Store, _: &Line, _: &[Self], _: &mut Vec<Self>, _: &mut Vec<Self>) {}
    /// In a firm check: turns the drawn weights of a small line into those of its rows, and appends the entries of a star.
    #[cfg(feature = "firm")]
    fn lower(_: &mut [Self], _: Ring, _: Ring) {}
    #[cfg(feature = "firm")]
    fn starred(_: &Plan, _: &Store, _: &Line, _: &[Self], _: &mut Vec<Self>, _: &mut Vec<Self>) {}
    /// See add_pairs.
    #[cfg(feature = "firm")]
    fn pairs(x: &[Self], y: &[Self], blocks: usize, size: usize, sums: &mut [Self]) {
        add_pairs(x, y, blocks, size, sums)
    }
    /// The inner products of block m of X and block m' of Y, at 8 m + m'.
    fn cross(plan: &Plan, store: &Store, g: &Groups<Self>) -> Vec<Self>;
    /// Appends the entries of X and Y at the coin whose weights are at. If the second level keeps groups whole, then
    /// holds the weights of its coin, and the entries are those after both levels. Else then holds the element one.
    fn fold(
        plan: &Plan,
        store: &Store,
        g: &Groups<Self>,
        at: &[Self],
        then: &[Self],
        x: &mut Vec<Self>,
        y: &mut Vec<Self>,
    );
    /// Adds the products of the blocks of such a second level, in the form of add_pairs.
    fn second(plan: &Plan, store: &Store, g: &Groups<Self>, at: &[Self], sums: &mut [Self]);
}

/// A party's points of a claim in one ring. While there are entries, x and y hold the whole products alone, and first
/// holds the weights of the first coin once it stands.
struct Side<T: Big> {
    groups: Groups<T>,
    first: Vec<T>,
    x: Vec<T>,
    y: Vec<T>,
    z: T,
    /// The weighted sums of the rows in the slots from 1 on.
    others: Vec<T>,
}

impl<T: Big> Drop for Side<T> {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
        self.others.zeroize();
    }
}

/// The entries of a block from place from on, up to count of them, and fewer where the vector ends.
fn part<T>(v: &[T], from: usize, count: usize) -> &[T] {
    let start = if from < v.len() { from } else { v.len() };
    let end = if v.len() - start < count { v.len() } else { start + count };
    &v[start..end]
}

/// Entries that a pass over the blocks takes at a time.
const RUN: usize = 64;

/// Adds the inner products of the blocks of x and y with the same number, at m blocks + m, and the inner products of
/// the sums of two blocks m < n, at m blocks + n.
fn add_pairs<T: Whole>(x: &[T], y: &[T], blocks: usize, size: usize, sums: &mut [T]) {
    let (mut u, mut v, mut from) = ([T::default(); RUN], [T::default(); RUN], 0);
    while from < size {
        let here = if size - from < RUN { size - from } else { RUN };
        for m in 0..blocks {
            let (a, b) = (part(x, m * size + from, here), part(y, m * size + from, here));
            sums[m * blocks + m] = sums[m * blocks + m].plus(&T::dot(a, b));
            for n in m + 1..blocks {
                let (c, d) = (part(x, n * size + from, here), part(y, n * size + from, here));
                for i in 0..c.len() {
                    u[i] = a[i].plus(&c[i]);
                    v[i] = b[i].plus(&d[i]);
                }
                u[c.len()..a.len()].copy_from_slice(&a[c.len()..]);
                v[c.len()..a.len()].copy_from_slice(&b[c.len()..]);
                sums[m * blocks + n] = sums[m * blocks + n].plus(&T::dot(&u[..a.len()], &v[..a.len()]));
            }
        }
        from += here;
    }
    u.zeroize();
    v.zeroize();
}

/// Writes the sum of the blocks of v, each times its weight, over the first block, and drops the others.
fn fold_whole<T: Whole>(v: &mut Vec<T>, at: &[T], size: usize) {
    let blocks = v.len().div_ceil(size);
    let full = v.len() - (blocks - 1) * size;
    T::mix(v, &at[..blocks], size, full);
    if full < size {
        T::mix(&mut v[full..], &at[..blocks - 1], size, size - full);
    }
    v[size..].zeroize();
    v.truncate(size);
}

/// The weights of all rows, and the first weight of each line.
fn weights<T: Big>(plan: &Plan, folds: &Folds, coins: &mut Stream, without: u64) -> (Vec<T>, Vec<usize>) {
    let (mut weights, mut starts) = (Vec::new(), Vec::new());
    for i in 0..folds.small.len() + folds.whole.len() {
        let small = i < folds.small.len();
        let line = &plan.lines[if small { folds.small[i] } else { folds.whole[i - folds.small.len()] }];
        starts.push(weights.len());
        T::draw_many(coins, if small { line.groups(T::PACK) } else { line.count }, &mut weights);
        if rule::off(without, rule::ROW_WEIGHTS | line.rule) {
            weights[starts[i]..].fill(T::node((without & line.rule == 0) as usize));
        }
    }
    (weights, starts)
}

/// Adds weighted rows of small values to the sums. Stars wait. With folds so do products and rows with a dot.
fn add_small<T: Big>(
    plan: &Plan,
    store: &Store,
    line: &Line,
    w: &[T],
    (folded, alone): (bool, bool),
    sums: &mut [T],
) {
    let slot = if alone { 0 } else { line.slot.unwrap_or(0) };
    if line.dot.is_none() {
        sums[slot] = sums[slot].plus(&T::rows(plan, store, line, w, !folded));
    } else if !folded {
        let (mut x, mut y) = (Vec::with_capacity(line.joined()), Vec::with_capacity(line.joined()));
        let linear = T::joined(plan, store, line, w, &mut x, &mut y);
        sums[slot] = sums[slot].plus(&linear).plus(&T::dot(&x, &y));
        x.zeroize();
        y.zeroize();
    }
    for k in 0..line.parts.len() {
        let (part, slot) = (Form::linear(line.parts[k]), plan.nodes[line.parts[k].0].slot);
        let part = Line::plain((line.ring, line.count), part, (None, None), None, 0);
        sums[slot] = sums[slot].plus(&T::rows(plan, store, &part, w, false));
    }
}

/// Appends the groups of the products of such a line, whose first weight has the number start.
fn add_entries(line: &Line, groups: usize, start: usize, entries: &mut Vec<Entry>) {
    for t in 0..line.form.products.len() {
        let (left, right) = line.form.products[t];
        for group in 0..groups {
            entries.push(Entry { left, right, group, weight: start + group });
        }
    }
}

/// Adds the weighted linear parts of a line of whole values to the sums, and appends its products.
fn add_whole<T: Whole>(store: &Store, line: &Line, w: &[T], sums: &mut [T], x: &mut Vec<T>, y: &mut Vec<T>) {
    if let Some(a) = line.form.linear {
        sums[0] = sums[0].plus(&T::dot(&w[..line.count], &T::of(store.point(a))[..line.count]));
        for s in 1..if line.slot.is_none() { sums.len() } else { 1 } {
            sums[s] = sums[s].plus(&w[0].times(&T::of(store.point(a))[s]));
        }
    }
    if let Some(a) = line.wire {
        sums[0] = sums[0].minus(&T::dot(&w[..line.count], T::of(store.point(a))));
    }
    if let Some(a) = line.public {
        sums[0] = sums[0].minus(&T::dot(&w[..line.count], T::of(store.public(a))));
    }
    for t in 0..line.form.products.len() {
        let (left, right) = line.form.products[t];
        for l in 0..line.count {
            x.push(w[l].times(&T::of(store.point(left))[l]));
        }
        y.extend_from_slice(T::of(store.point(right)));
    }
}

impl<T: Big> Side<T> {
    fn batch(plan: &Plan, folds: &Folds, store: &Store, coins: &mut Stream, without: u64) -> Side<T> {
        let ((weights, starts), folded) =
            (weights::<T>(plan, folds, coins, without), !folds.blocks.is_empty());
        let (mut entries, mut sums, mut whole) = (Vec::new(), vec![T::default(); 1 + folds.further.len()], 1);
        for i in 0..folds.small.len() {
            let line = &plan.lines[folds.small[i]];
            add_small(plan, store, line, &weights[starts[i]..], (folded, folds.alone), &mut sums);
            if folded {
                add_entries(line, line.count.div_ceil(T::PACK), starts[i], &mut entries);
                whole += line.joined();
            }
            if let Some((_, s)) = line.form.star {
                whole += plan.count(s);
            }
        }
        for i in 0..folds.whole.len() {
            whole += plan.lines[folds.whole[i]].count * plan.lines[folds.whole[i]].form.products.len();
        }
        let (mut x, mut y) = (Vec::with_capacity(whole), Vec::with_capacity(whole));
        for i in 0..folds.small.len() {
            T::star(store, &plan.lines[folds.small[i]], &weights[starts[i]..], &mut x, &mut y);
        }
        for i in 0..folds.whole.len() {
            let w = &weights[starts[folds.small.len() + i]..];
            add_whole(store, &plan.lines[folds.whole[i]], w, &mut sums, &mut x, &mut y);
        }
        for i in 0..folds.small.len() {
            let line = &plan.lines[folds.small[i]];
            if folded && line.dot.is_some() {
                sums[0] = sums[0].plus(&T::joined(plan, store, line, &weights[starts[i]..], &mut x, &mut y));
            }
        }
        if let Some((mask, _)) = folds.last {
            x.push(if rule::off(without, rule::LAST_MASK) {
                T::default()
            } else {
                T::of(store.point(mask))[0]
            });
            y.push(T::default());
        }
        let (z, others) = (T::default().minus(&sums[0]), sums[1..].to_vec());
        sums.zeroize();
        let groups = Groups { size: entries.len().div_ceil(8), entries, weights };
        Side { groups, first: Vec::new(), x, y, z, others }
    }

    /// G reads the two products of a pair of blocks only through their sum, which one product of sums gives.
    fn values(&self, plan: &Plan, store: &Store, b: usize) -> Vec<T> {
        let (mut p, mut sums) = (vec![T::default(); b * b], vec![T::default(); b * b]);
        if !self.first.is_empty() {
            T::second(plan, store, &self.groups, &self.first, &mut sums);
        } else if !self.groups.entries.is_empty() {
            p = T::cross(plan, store, &self.groups);
        }
        #[cfg(feature = "firm")]
        T::pairs(&self.x, &self.y, b, self.x.len().div_ceil(b), &mut sums);
        #[cfg(not(feature = "firm"))]
        add_pairs(&self.x, &self.y, b, self.x.len().div_ceil(b), &mut sums);
        for m in 0..b {
            p[m * b + m] = p[m * b + m].plus(&sums[m * b + m]);
            for n in m + 1..b {
                let pair = sums[m * b + n].minus(&sums[m * b + m]).minus(&sums[n * b + n]);
                p[m * b + n] = p[m * b + n].plus(&pair);
            }
        }
        sums.zeroize();
        let (mut out, mut inner) = (Vec::with_capacity(2 * b - 2), [T::default(); 8]);
        for m in 1..b {
            out.push(p[m * b + m]);
        }
        for node in b..2 * b - 1 {
            let at = T::basis(b, &T::node(node));
            for m in 0..b {
                inner[m] = T::dot(&at, &p[m * b..(m + 1) * b]);
            }
            out.push(T::dot(&at, &inner[..b]));
        }
        p.zeroize();
        inner.zeroize();
        out
    }

    fn fold(&mut self, plan: &Plan, store: &Store, wait: bool, kept: &[T], coin: T) -> bool {
        let b = kept.len() / 2 + 1;
        if coin.is_node() {
            return false;
        }
        let (near, far) = (T::basis(b, &coin), T::basis(2 * b - 1, &coin));
        let mut first = self.z;
        for m in 1..b {
            first = first.minus(&kept[m - 1]);
        }
        self.z = far[0].times(&first).plus(&T::dot(&far[1..], kept));
        first.zeroize();
        let size = self.x.len().div_ceil(b);
        fold_whole(&mut self.x, &near, size);
        fold_whole(&mut self.y, &near, size);
        if wait && !self.groups.entries.is_empty() {
            self.first = near;
        } else if !self.groups.entries.is_empty() {
            let len = T::PACK * self.groups.size.div_ceil(if self.first.is_empty() { 1 } else { b }) + size;
            let (mut x, mut y) = (Vec::with_capacity(len), Vec::with_capacity(len));
            if self.first.is_empty() {
                T::fold(plan, store, &self.groups, &near, &[T::node(1)], &mut x, &mut y);
            } else {
                T::fold(plan, store, &self.groups, &self.first, &near, &mut x, &mut y);
            }
            x.extend_from_slice(&self.x);
            y.extend_from_slice(&self.y);
            self.x.zeroize();
            self.y.zeroize();
            (self.x, self.y) = (x, y);
            self.groups = Groups { entries: Vec::new(), weights: Vec::new(), size: 0 };
            self.first = Vec::new();
        }
        true
    }

    fn tested(&self, plan: &Plan, folds: &Folds, store: &Store) -> Vec<T> {
        let mut out = Vec::with_capacity(2 + self.others.len());
        if let Some((_, place)) = folds.last {
            if let Some(public) = plan.steps[place.0].public {
                let x = T::of(store.public(public))[0];
                out.push(self.x[0].minus(&x));
                out.push(x.times(&self.y[0]).minus(&self.z));
            }
        } else if folds.small.len() + folds.whole.len() > 0 {
            out.push(T::dot(&self.x, &self.y).minus(&self.z));
            out.extend_from_slice(&self.others);
        }
        out
    }
}

enum Either {
    K(Box<Side<K>>),
    F(Box<Side<F>>),
    Narrow(Box<ring::Side<u32>>),
    Wide(Box<ring::Side<u64>>),
    Six(Box<Side<Six>>),
    P(Box<Side<P>>),
    Large(Box<Side<crate::large::Six>>),
    BySlot(Vec<One>),
}

/// The claim of one slot.
enum One {
    K(Box<Side<K>>),
    F(Box<Side<F>>),
    Narrow(Box<ring::Side<u32>>),
    Wide(Box<ring::Side<u64>>),
}

impl One {
    fn batch(plan: &Plan, folds: &Folds, store: &Store, coins: &mut Stream, without: u64) -> One {
        match folds.ring {
            Ring::K => One::K(Box::new(Side::batch(plan, folds, store, coins, without))),
            Ring::L(..=32) => One::Narrow(Box::new(ring::Side::batch(plan, folds, store, coins, without))),
            Ring::L(_) => One::Wide(Box::new(ring::Side::batch(plan, folds, store, coins, without))),
            _ => One::F(Box::new(Side::batch(plan, folds, store, coins, without))),
        }
    }

    fn values(&self, plan: &Plan, store: &Store, blocks: usize) -> Data {
        match self {
            One::K(s) => K::wrap(s.values(plan, store, blocks)),
            One::F(s) => F::wrap(s.values(plan, store, blocks)),
            One::Narrow(s) => s.values(store, blocks),
            One::Wide(s) => s.values(store, blocks),
        }
    }

    fn left(&self) -> Data {
        match self {
            One::K(s) => K::wrap(vec![s.x[0]]),
            One::F(s) => F::wrap(vec![s.x[0]]),
            One::Narrow(s) => s.left(),
            One::Wide(s) => s.left(),
        }
    }

    fn tested(&self, plan: &Plan, folds: &Folds, store: &Store) -> Data {
        match self {
            One::K(s) => K::wrap(s.tested(plan, folds, store)),
            One::F(s) => F::wrap(s.tested(plan, folds, store)),
            One::Narrow(s) => s.tested(plan, folds, store),
            One::Wide(s) => s.tested(plan, folds, store),
        }
    }

    fn fold(&mut self, plan: &Plan, store: &Store, wait: bool, shown: &Data, (k, f, l): (K, F, Lam)) -> bool {
        match self {
            One::K(s) => s.fold(plan, store, wait, shown.k(), k),
            One::F(s) => s.fold(plan, store, wait, shown.f(), f),
            One::Narrow(s) => s.fold(store, shown.l(), &l),
            One::Wide(s) => s.fold(store, shown.l(), &l),
        }
    }
}

/// The claims of slot 0 and of each slot with rows, in rising order.
fn slots(plan: &Plan, folds: &Folds, store: &Store, coins: &mut Stream, without: u64) -> Vec<One> {
    let mut claims = Vec::with_capacity(folds.by_slot.len());
    for i in 0..folds.by_slot.len() {
        claims.push(One::batch(plan, &folds.of_slot(i), store, coins, without));
    }
    claims
}

/// Their tested wires, one slot after another.
fn tested_slots(claims: &[One], plan: &Plan, folds: &Folds, store: &Store) -> Data {
    let room = 2 * claims.len();
    let (mut k, mut f) = (Vec::with_capacity(room), Vec::with_capacity(room));
    let mut l = Vec::with_capacity(room);
    for i in 0..claims.len() {
        let part = claims[i].tested(plan, &folds.of_slot(i), store);
        k.extend_from_slice(part.k());
        f.extend_from_slice(part.f());
        l.extend_from_slice(part.l());
    }
    match folds.ring {
        Ring::K => Data::K(k),
        Ring::F => Data::F(f),
        _ => Data::L(l),
    }
}

/// A party's points of a claim in one check ring.
pub struct Claim(Either);

impl Claim {
    /// Draws the weights of all rows from the coins, and forms the claim. Lines whose rule is in without take the weight
    /// zero, after their weights are drawn.
    pub fn batch(plan: &Plan, folds: &Folds, store: &Store, coins: &mut Stream, without: u64) -> Claim {
        if !folds.by_slot.is_empty() {
            return Claim(Either::BySlot(slots(plan, folds, store, coins, without)));
        }
        Claim(match folds.ring {
            Ring::K => Either::K(Box::new(Side::batch(plan, folds, store, coins, without))),
            Ring::L(..=32) => Either::Narrow(Box::new(ring::Side::batch(plan, folds, store, coins, without))),
            Ring::L(_) => Either::Wide(Box::new(ring::Side::batch(plan, folds, store, coins, without))),
            Ring::Six => Either::Six(Box::new(Side::batch(plan, folds, store, coins, without))),
            Ring::P26 => Either::P(Box::new(Side::batch(plan, folds, store, coins, without))),
            Ring::Large6 => Either::Large(Box::new(large::batch(plan, folds, store, coins, without))),
            _ => Either::F(Box::new(Side::batch(plan, folds, store, coins, without))),
        })
    }

    /// The points of G at the nodes 1 to 2b - 2, for the level with this number, from 0.
    pub fn values(&mut self, plan: &Plan, folds: &Folds, store: &Store, level: usize) -> Data {
        match &self.0 {
            Either::K(s) => K::wrap(s.values(plan, store, folds.blocks[level])),
            Either::F(s) => F::wrap(s.values(plan, store, folds.blocks[level])),
            Either::Narrow(s) => s.values(store, folds.blocks[level]),
            Either::Wide(s) => s.values(store, folds.blocks[level]),
            Either::Six(s) => Six::wrap(s.values(plan, store, folds.blocks[level])),
            Either::P(s) => P::wrap(s.values(plan, store, folds.blocks[level])),
            Either::Large(s) => Data::Large(s.values(plan, store, folds.blocks[level])),
            Either::BySlot(_) => Data::None,
        }
    }

    /// Draws the coin and folds, from the kept wire of the level. False if the coin is a node.
    pub fn fold(
        &mut self,
        plan: &Plan,
        folds: &Folds,
        store: &Store,
        level: usize,
        coins: &mut Stream,
    ) -> bool {
        let Some(kept) = plan.steps[folds.levels[level].0].out else { return false };
        let (wait, shown) = (folds.split && level == 0, store.point(kept));
        let n = if let Ring::L(n) = folds.ring { n } else { 0 };
        match &mut self.0 {
            Either::K(s) => s.fold(plan, store, wait, shown.k(), K::draw(coins)),
            Either::F(s) => s.fold(plan, store, wait, shown.f(), F::draw(coins)),
            Either::Narrow(s) => s.fold(store, shown.l(), &Lam::draw(coins, n)),
            Either::Wide(s) => s.fold(store, shown.l(), &Lam::draw(coins, n)),
            Either::Six(s) => s.fold(plan, store, wait, shown.six(), Six::draw(coins)),
            Either::P(s) => s.fold(plan, store, wait, shown.p(), P::draw(coins)),
            Either::Large(s) => s.fold(plan, store, wait, shown.large(), crate::large::Six::draw(coins)),
            Either::BySlot(claims) => fold_slots(claims, plan, store, (wait, folds.ring), shown, coins),
        }
    }

    /// The points of G for the claim with rank k among the slots that have a claim.
    pub fn values_in(&self, k: usize, plan: &Plan, folds: &Folds, store: &Store, level: usize) -> Data {
        match &self.0 {
            Either::BySlot(claims) => claims[k].values(plan, store, folds.blocks[level]),
            _ => Data::None,
        }
    }

    /// Its point of X after the last level.
    pub fn left_in(&self, k: usize) -> Data {
        match &self.0 {
            Either::BySlot(claims) => claims[k].left(),
            _ => Data::None,
        }
    }

    /// The point of X after the last level.
    pub fn left(&self) -> Data {
        match &self.0 {
            Either::K(s) => K::wrap(vec![s.x[0]]),
            Either::F(s) => F::wrap(vec![s.x[0]]),
            Either::Narrow(s) => s.left(),
            Either::Wide(s) => s.left(),
            Either::Six(s) => Six::wrap(vec![s.x[0]]),
            Either::P(s) => P::wrap(vec![s.x[0]]),
            Either::Large(s) => Data::Large(vec![s.x[0]]),
            Either::BySlot(_) => Data::None,
        }
    }

    /// The points of the tested wires of the rows: X - x and x Y - Z after Open, or <X, Y> - Z alone if the ring has no
    /// levels, or none if it has no row. With slots, the parts in the slots from 1 on follow.
    pub fn tested(&self, plan: &Plan, folds: &Folds, store: &Store) -> Data {
        match &self.0 {
            Either::K(s) => K::wrap(s.tested(plan, folds, store)),
            Either::F(s) => F::wrap(s.tested(plan, folds, store)),
            Either::Narrow(s) => s.tested(plan, folds, store),
            Either::Wide(s) => s.tested(plan, folds, store),
            Either::Six(s) => Six::wrap(s.tested(plan, folds, store)),
            Either::P(s) => P::wrap(s.tested(plan, folds, store)),
            Either::Large(s) => Data::Large(s.tested(plan, folds, store)),
            Either::BySlot(claims) => tested_slots(claims, plan, folds, store),
        }
    }
}

/// Folds all slots at one coin. Only the claim of slot 0 takes the kept values.
fn fold_slots(
    claims: &mut [One],
    plan: &Plan,
    store: &Store,
    (wait, ring): (bool, Ring),
    shown: &Data,
    coins: &mut Stream,
) -> bool {
    let (mut k, mut f, mut l, mut good) = (K::ZERO, F::ZERO, Lam::ZERO, true);
    match ring {
        Ring::K => k = K::draw(coins),
        Ring::L(n) => l = Lam::draw(coins, n),
        _ => f = F::draw(coins),
    }
    let none = match ring {
        Ring::K => Data::K(vec![K::ZERO; shown.k().len()]),
        Ring::L(_) => Data::L(vec![Lam::ZERO; shown.l().len()]),
        _ => Data::F(vec![F::ZERO; shown.f().len()]),
    };
    for i in 0..claims.len() {
        good &= if i == 0 {
            claims[i].fold(plan, store, wait, shown, (k, f, l))
        } else {
            claims[i].fold(plan, store, wait, &none, (k, f, l))
        };
    }
    good
}
