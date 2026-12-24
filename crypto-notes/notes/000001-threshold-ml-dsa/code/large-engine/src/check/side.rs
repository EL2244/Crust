//! One ring of the check at one party. An entry is a pair X, Y over the tensor product. X is held on the dual basis, so
//! that T(X Y) is the sum of the products lane by lane. For entries from products X is Theta S, where Theta reads all
//! values and S sums weighted points. Only S and Y are kept.
use super::layout::Layout;
use super::ring;
use super::ring::Check;
use super::rows::Read;
use super::rows::Rows;
use super::rows::first_lane;
use super::rows::functional;
use super::rows::held;
use super::rows::tested;
use crate::base::Base;
use crate::base::Data;
use crate::base::Planes;
use crate::base::seen;
use crate::hash;
use crate::hash::Digest;
use crate::points;
use crate::points::Element;
use crate::points::Terms;
use crate::program;
use crate::program::Plan;
use crate::program::Star;
use crate::program::Wire;
use crate::rule;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

pub(crate) struct Side<B: Check> {
    test: usize,
    me: usize,
    layout: Layout,
    rows: Rows<B>,
    /// The sums of linear terms.
    linear: Vec<B::T>,
    /// The weights of this party at the slots, and the images of the powers of z.
    weights: Vec<Element>,
    z: B::T,
    /// The columns of the product with Theta.
    theta: Vec<B::T>,
    /// S and Y of the whole entries.
    s: Vec<B::T>,
    y: Vec<B::T>,
    /// The parts of X from linear terms and from x_0, each with the place of its entry and its factor.
    extra: Vec<(B::T, usize, B::L)>,
    /// The weights of the blocks of level 0.
    first: Vec<B::L>,
    /// The weighted masks of the present level, and the weighted point of Z.
    kept: Vec<B::L>,
    claim: B::L,
    room: B::Room,
    without: u64,
}

impl<B: Check> Drop for Side<B> {
    fn drop(&mut self) {
        self.linear.zeroize();
        self.s.zeroize();
        self.y.zeroize();
        self.kept.zeroize();
        self.claim.zeroize();
        wipe_first(&mut self.extra);
    }
}

/// Wipes the first part of each entry.
fn wipe_first<X: Zeroize, Y>(list: &mut [(X, usize, Y)]) {
    for i in 0..list.len() {
        list[i].0.zeroize();
    }
}

/// Wipes the entries from number from on.
fn wipe_from<X: Zeroize>(list: &mut [X], from: usize) {
    for i in from..list.len() {
        list[i].zeroize();
    }
}

fn coins<B: Check>(label: &str, g: &Digest) -> Stream {
    hash::oracle(label, &[g, &[B::RING as u8]])
}

/// Writes one element into each lane.
fn set_lanes<B: Check>(to: &mut B::T, each: &[B::L]) {
    for d in 0..each.len() {
        B::set_lane(to, d, &each[d]);
    }
}

/// From a functional the columns of the product with it: column c holds its values on z^c times each coordinate.
fn columns<B: Check>(tau: &B::T) -> Vec<B::T> {
    let w = B::RING.planes();
    let (mut on, mut power, mut out) = (Vec::with_capacity(2 * w), points::constant(1), vec![B::NONE; w]);
    for _ in 0..2 * w - 1 {
        on.push(ring::embed::<B>(tau, &power));
        power = points::double::<B>(&power);
    }
    for c in 0..w {
        set_lanes::<B>(&mut out[c], &on[c..c + w]);
    }
    out
}

/// Adds the product of a functional, by its columns, with an element.
fn add_dual<B: Check>(to: &mut B::Sum, columns: &[B::T], x: &B::T, room: &mut B::Room) {
    for c in 0..columns.len() {
        B::add_scaled_by(to, &B::lane(x, c), &columns[c], room);
    }
}

/// The element whose coefficients are count lanes from lane from on.
fn whole<B: Check>(x: &Planes<B>, from: usize, count: usize) -> B::T {
    let mut group = B::group(x, from, count, 0, 1, count);
    let out = B::whole(&group);
    group.zeroize();
    out
}

fn point<B: Base>(x: &Planes<B>, lane: usize) -> Element {
    let mut out = [0; 8];
    for c in 0..x.planes {
        out[c] = B::get(x.plane(c), lane);
    }
    out
}

/// The weights of holder me at the slots.
fn weights<B: Base>(terms: &Terms, me: usize) -> Vec<Element> {
    let (mut nodes, mut slots, mut out) = (Vec::new(), Vec::new(), Vec::new());
    for j in 0..terms.n {
        nodes.push(terms.point::<B>(j));
    }
    for s in 0..terms.slots {
        slots.push(terms.slot::<B>(s));
    }
    let all = points::lagrange::<B>(&nodes, &slots);
    for s in 0..terms.slots {
        out.push(all[s * terms.n + me]);
    }
    out
}

/// The point of holder me to the power kappa - 1.
fn raised<B: Base>(terms: &Terms, me: usize) -> Element {
    let (own, mut power) = (terms.point::<B>(me), points::constant(1));
    for _ in 1..terms.slots {
        power = points::mul::<B>(&power, &own);
    }
    power
}

/// Adds the functional that reads a point times this weight.
fn add_weighed<B: Check>(to: &mut B::T, tau: &B::T, weight: &Element) {
    let mut power = *weight;
    for c in 0..B::RING.planes() {
        B::add_outer(to, &ring::embed::<B>(tau, &power), &points::digits(1 << c));
        power = points::double::<B>(&power);
    }
}

fn zeros<B: Check>(count: usize) -> Vec<B::Sum> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(B::sum());
    }
    out
}

/// The run from lane i + k on times right factor number first + k, summed over k under len.
fn runs<B: Check>(
    run: &B::Turns,
    (i, len, period): (usize, usize, usize),
    right: &[Element],
    first: usize,
) -> B::T {
    let mut out = B::NONE;
    for k in 0..len {
        if first + k < right.len() {
            B::add_run(&mut out, run, i + k, period, &right[first + k]);
        }
    }
    out
}

/// Adds the total of each sum to its term.
fn add_totals<B: Check>(to: &mut [B::L], sums: &mut [B::Sum]) {
    for i in 0..sums.len() {
        to[i] = B::plus(&to[i], &B::total(&mut sums[i]));
    }
}

/// The set that holds entry e of the stars, and the place of the entry in it.
fn find<L>(sets: &[(Star, usize, L)], e: usize) -> (usize, usize) {
    let (mut set, mut at) = (0, e);
    while at >= sets[set].0.period * sets[set].0.runs {
        at -= sets[set].0.period * sets[set].0.runs;
        set += 1;
    }
    (set, at)
}

/// The sum of the products a[i] b[i].
fn dot<B: Check>(a: &[B::L], b: &[B::L]) -> B::L {
    let mut out = B::ZERO;
    for i in 0..a.len() {
        out = B::plus(&out, &B::times(&a[i], &b[i]));
    }
    out
}

/// The value at node i of the polynomial of a level with b blocks, from its cross terms.
fn at_node<B: Check>(cross: &[B::L], below: &[B::L], b: usize, i: usize) -> B::L {
    if i < b {
        return cross[i * (b + 1)];
    }
    let (at, mut value) = (ring::basis::<B>(below, &B::node(i)), B::ZERO);
    for m in 0..at.len() {
        value = B::plus(&value, &B::times(&at[m], &dot::<B>(&at, &cross[m * b..(m + 1) * b])));
    }
    value
}

/// Adds entry r of each block times the weight of the block.
fn add_blocks<B: Check>(
    sum: &mut B::Sum,
    list: &[B::T],
    by: &[B::L],
    (each, r): (usize, usize),
    room: &mut B::Room,
) {
    for m in 0..by.len() {
        if m * each + r < list.len() {
            B::add_scaled_by(sum, &by[m], &list[m * each + r], room);
        }
    }
}

/// Folds a list into its first block, and wipes the rest.
fn fold<B: Check>(list: &mut Vec<B::T>, by: &[B::L], each: usize, sum: &mut B::Sum, room: &mut B::Room) {
    for r in 0..each {
        add_blocks::<B>(sum, list, by, (each, r), room);
        list[r] = B::take(sum);
    }
    wipe_from(list, each);
    list.truncate(each);
}

/// All products of an element of a with one of b.
fn pairs<B: Check>(a: &[B::L], b: &[B::L]) -> Vec<B::L> {
    let mut out = Vec::with_capacity(a.len() * b.len());
    for k in 0..a.len() * b.len() {
        out.push(B::times(&a[k / b.len()], &b[k % b.len()]));
    }
    out
}

/// The element whose lanes are the planes of slot s.
fn slot<B: Check>(slots: &Planes<B>, s: usize) -> B::T {
    let (w, mut y) = (B::RING.planes(), B::NONE);
    for c in 0..w {
        B::set_lane(&mut y, c, &B::read(slots.plane(w * s + c), 0));
    }
    y
}

impl<B: Check> Side<B> {
    fn wires<'a>(&self, plan: &'a Plan) -> &'a program::Rows {
        plan.tests[self.test].rows.as_ref().expect("each ring has rows")
    }

    /// The functional of a way to read at this party: the sum over the slots with its weights.
    fn at_me(&self, read: Read) -> B::T {
        let (mut out, slots) = (B::NONE, self.weights.len());
        for s in 0..slots {
            let tau = functional::<B>(read, &self.rows.values, slots, s);
            add_weighed::<B>(&mut out, &tau, &self.weights[s]);
        }
        out
    }

    pub fn new(
        plan: &Plan,
        points: &[Data],
        test: usize,
        me: usize,
        g: &Digest,
        without: u64,
    ) -> Box<Side<B>> {
        let (layout, mut room, weights) =
            (Layout::of(plan, B::RING), B::room(), weights::<B>(&plan.terms, me));
        let mut rows =
            Rows::of(plan, points, layout.width, coins::<B>("large-engine/weights", g), without, &mut room);
        let mut linear = Vec::with_capacity(rows.sums.len());
        for i in 0..rows.sums.len() {
            linear.push(B::take(&mut rows.sums[i]));
        }
        rows.sums.clear();
        let stars = 3 + layout.stars.div_ceil(layout.blocks[0]);
        let early = if layout.stay == 2 { stars.div_ceil(layout.blocks[1]) } else { stars };
        let most = stars.max(early + layout.each * layout.width);
        let mut out = Box::new(Side {
            test,
            me,
            layout,
            rows,
            linear,
            weights,
            z: B::powers(),
            theta: Vec::new(),
            s: Vec::with_capacity(most),
            y: Vec::with_capacity(most),
            extra: Vec::with_capacity(2),
            first: Vec::new(),
            kept: Vec::with_capacity(16),
            claim: B::ZERO,
            room,
            without,
        });
        out.start(plan, points);
        out
    }

    /// Adds sum number i of the linear terms, as it is read at this party.
    fn add_linear(&mut self, i: usize, sum: &mut B::Sum) {
        let by = columns::<B>(&self.at_me(self.rows.reads[i]));
        add_dual::<B>(sum, &by, &self.linear[i], &mut self.room);
    }

    /// Theta and the first three entries.
    fn start(&mut self, plan: &Plan, points: &[Data]) {
        self.theta = columns::<B>(&self.at_me(Read::Out));
        let (wires, n, mut sum) = (self.wires(plan), B::RING.degree(), B::sum());
        for i in 0..self.linear.len() {
            self.add_linear(i, &mut sum);
        }
        self.extra.push((B::take(&mut sum), 0, B::node(1)));
        let by = columns::<B>(&self.at_me(Read::Unit));
        if !rule::off(self.without, rule::X0) {
            add_dual::<B>(&mut sum, &by, &whole::<B>(held(points, wires.x0), 0, n), &mut self.room);
        }
        self.extra.push((B::take(&mut sum), 1, B::node(1)));
        let one = first_lane::<B>(&B::node(1));
        let y0 = if rule::off(self.without, rule::Y0) {
            B::NONE
        } else {
            whole::<B>(held(points, wires.y0), 0, n)
        };
        self.s.extend_from_slice(&[B::NONE; 3]);
        self.y.extend_from_slice(&[one, B::NONE, y0]);
    }

    pub fn levels(&self) -> usize {
        self.layout.blocks.len()
    }

    /// Adds Theta times the sum to a cross term.
    fn close(&mut self, sum: &mut B::Sum, to: &mut B::L) {
        let (mut x, mut last) = (B::take(sum), B::sum());
        B::add_lanewise(&mut last, &self.theta[0], &x, &mut self.room);
        *to = B::plus(to, &B::total(&mut last));
        x.zeroize();
    }

    /// Adds the products of right factor y with the left factors at its place r in all blocks, to the sum of each block.
    fn meet(
        &mut self,
        (y, r): (usize, usize),
        (b, before, far, run): (usize, usize, usize, usize),
        sums: &mut [B::Sum],
        product: &mut B::Group,
    ) {
        let mut turns = B::turns(&self.rows.right[y]);
        for k in 0..b * before {
            let x = k / b * far + k % b * run + r;
            if x < self.rows.left.len() {
                B::product(&self.rows.left[x], &turns, product);
                B::add_group(&mut sums[k % b], &self.rows.weights[x], product, &mut self.room);
            }
        }
        turns.zeroize();
    }

    /// The same for the run of right factors from number first on.
    fn meet_run(
        &mut self,
        first: usize,
        sizes: (usize, usize, usize, usize),
        sums: &mut [B::Sum],
        product: &mut B::Group,
    ) {
        for r in 0..sizes.3 {
            if first + r < self.rows.left.len() {
                self.meet((first + r, r), sizes, sums, product);
            }
        }
    }

    /// Moves each sum to the outer one, times the weight of block early of level 0.
    fn carry(&mut self, early: usize, sums: &mut [B::Sum], outer: &mut [B::Sum]) {
        for m in 0..sums.len() {
            let mut part = B::take(&mut sums[m]);
            B::add_scaled_by(&mut outer[m], &self.first[early], &part, &mut self.room);
            part.zeroize();
        }
    }

    /// Closes sum number m into cross term at + step m.
    fn close_all(&mut self, sums: &mut [B::Sum], cross: &mut [B::L], at: usize, step: usize) {
        for m in 0..sums.len() {
            self.close(&mut sums[m], &mut cross[at + step * m]);
        }
    }

    /// The cross terms of groups. Group (m_1 b_2 + m_2) each + r lies in block m_1 of level 0 and m_2 of level 1.
    fn cross_groups(&mut self, l: usize, cross: &mut [B::L]) {
        let (b, count, each) = (self.layout.blocks[l], self.rows.left.len(), self.layout.each);
        let inner = if self.layout.stay == 2 { self.layout.blocks[1] } else { 1 };
        let (before, run) = if l == 0 { (1, inner * each) } else { (self.layout.blocks[0], each) };
        let (far, mut sums, mut outer) = (inner * each, zeros::<B>(b), zeros::<B>(b));
        let empty = Planes::<B>::new(B::RING.planes(), 0);
        let mut product = B::group(&empty, 0, 0, 0, 1, self.layout.width);
        for right in 0..if count == 0 { 0 } else { b } {
            for early in 0..before {
                self.meet_run(early * far + right * run, (b, before, far, run), &mut sums, &mut product);
                if l != 0 {
                    self.carry(early, &mut sums, &mut outer);
                }
            }
            if l == 0 {
                self.close_all(&mut sums, cross, right, b);
            } else {
                self.close_all(&mut outer, cross, right, b);
            }
        }
        product.zeroize();
    }

    /// Set, run and place of entry e of the stars, and the lane of its right factor.
    fn star(&self, plan: &Plan, e: usize) -> (usize, usize, usize, usize) {
        let (set, at) = find(&self.rows.sets, e);
        let (star, g) = (self.rows.sets[set].0, self.rows.sets[set].1);
        let (size, first) = (star.period * star.runs, star.period * star.runs * g);
        let lane = if plan.nodes[star.s.0].count == size { at } else { first + at };
        (set, first + at / star.period * star.period, at % star.period, lane)
    }

    /// The right factor of entry e of the stars.
    fn right(&self, plan: &Plan, points: &[Data], e: usize) -> Element {
        let (set, _, _, lane) = self.star(plan, e);
        point(held::<B>(points, self.rows.sets[set].0.s), lane)
    }

    /// The right factors of all entries of the stars.
    fn rights(&self, plan: &Plan, points: &[Data]) -> Vec<Element> {
        let mut right = Vec::with_capacity(self.layout.stars);
        for e in 0..self.layout.stars {
            right.push(self.right(plan, points, e));
        }
        right
    }

    /// Adds the entries from e on that lie in one run, up to end, times the right factors at their places in all blocks.
    /// It gives their number. at is the place of e in its block.
    fn cross_run(
        &mut self,
        (plan, points): (&Plan, &[Data]),
        (e, end, at, each): (usize, usize, usize, usize),
        right: &[Element],
        sums: &mut [B::Sum],
    ) -> usize {
        let (set, from, i, _) = self.star(plan, e);
        let (star, weight) = (self.rows.sets[set].0, self.rows.sets[set].2);
        let (mut run, len) =
            (B::run(held(points, star.x), from, star.period), (star.period - i).min(end - e));
        for other in 0..sums.len() {
            let mut part = runs::<B>(&run, (i, len, star.period), right, other * each + at);
            B::add_scaled_by(&mut sums[other], &weight, &part, &mut self.room);
            part.zeroize();
        }
        run.zeroize();
        len
    }

    /// The cross terms of stars in level 0.
    fn cross_stars(&mut self, plan: &Plan, points: &[Data], cross: &mut [B::L]) {
        let (b, count) = (self.layout.blocks[0], self.layout.stars);
        let (each, mut right, mut sums) = (count.div_ceil(b), self.rights(plan, points), zeros::<B>(b));
        for m in 0..b {
            let (mut e, end) = (m * each, count.min((m + 1) * each));
            while e < end {
                e += self.cross_run((plan, points), (e, end, e - m * each, each), &right, &mut sums);
            }
            self.close_all(&mut sums, cross, m * b, 1);
        }
        right.zeroize();
    }

    /// X of whole entry number at.
    fn left(&mut self, at: usize, sum: &mut B::Sum) -> B::T {
        add_dual::<B>(sum, &self.theta, &self.s[at], &mut self.room);
        let mut x = B::take(sum);
        for i in 0..self.extra.len() {
            if self.extra[i].1 == at {
                B::add_to(&mut x, &self.extra[i].0);
            }
        }
        x
    }

    /// Adds x times entry r of Y in each block.
    fn cross_entry(&mut self, x: &B::T, each: usize, r: usize, sums: &mut [B::Sum]) {
        for other in 0..sums.len() {
            if other * each + r < self.s.len() {
                B::add_lanewise(&mut sums[other], x, &self.y[other * each + r], &mut self.room);
            }
        }
    }

    /// The same for all entries of block m.
    fn cross_block(&mut self, m: usize, each: usize, sum: &mut B::Sum, sums: &mut [B::Sum]) {
        for at in m * each..self.s.len().min((m + 1) * each) {
            let mut x = self.left(at, sum);
            self.cross_entry(&x, each, at - m * each, sums);
            x.zeroize();
        }
    }

    /// The cross terms of whole entries.
    fn cross_whole(&mut self, b: usize, cross: &mut [B::L]) {
        let (each, mut sum, mut sums) = (self.s.len().div_ceil(b), B::sum(), zeros::<B>(b));
        for m in 0..b {
            self.cross_block(m, each, &mut sum, &mut sums);
            add_totals::<B>(&mut cross[m * b..(m + 1) * b], &mut sums);
        }
    }

    pub fn level(&mut self, plan: &Plan, points: &[Data], l: usize) -> Data {
        let (b, n, slots) = (self.layout.blocks[l], B::RING.degree(), self.weights.len());
        let (mut cross, low) = (vec![B::ZERO; b * b], n / B::RING.planes());
        if l < self.layout.stay {
            self.cross_groups(l, &mut cross);
        }
        if l == 0 {
            self.cross_stars(plan, points, &mut cross);
        }
        self.cross_whole(b, &mut cross);
        let (masks, below) = (held::<B>(points, self.wires(plan).masks[l]), ring::denominators::<B>(b));
        let mut out = Planes::<B>::new(1, n * (2 * b - 2));
        self.kept.zeroize();
        for i in 0..2 * b - 2 {
            let value = at_node::<B>(&cross, &below, b, i + 1);
            let mask = ring::scale::<B>(&whole(masks, low * (i / slots), low), &self.weights[i % slots]);
            self.kept.push(ring::join::<B>(&self.z, &mask, &mut self.room));
            B::write(&mut out.data, n * i, &ring::minus::<B>(&value, &self.kept[i]));
        }
        cross.zeroize();
        B::hold(out)
    }

    /// Folds the whole entries.
    fn fold(&mut self, by: &[B::L]) {
        let (each, mut sum) = (self.s.len().div_ceil(by.len()), B::sum());
        fold::<B>(&mut self.s, by, each, &mut sum, &mut self.room);
        fold::<B>(&mut self.y, by, each, &mut sum, &mut self.room);
        for i in 0..self.extra.len() {
            let m = self.extra[i].1 / each;
            B::add_scaled_by(&mut sum, &by[m], &self.extra[i].0, &mut self.room);
            self.extra[i] = (B::take(&mut sum), self.extra[i].1 % each, B::times(&self.extra[i].2, &by[m]));
        }
    }

    /// Adds the entries of the stars from e on that lie in one run and one block to the folded ones, which start at
    /// first. It gives their number.
    fn spread_run(
        &mut self,
        (plan, points): (&Plan, &[Data]),
        (e, first, each): (usize, usize, usize),
        by: &[B::L],
        sum: &mut B::Sum,
    ) -> usize {
        let ((set, from, i, lane), m) = (self.star(plan, e), e / each);
        let star = self.rows.sets[set].0;
        let (weight, len) =
            (B::times(&self.rows.sets[set].2, &by[m]), (star.period - i).min((m + 1) * each - e));
        let (mut run, right) = (B::run(held(points, star.x), from, star.period), held::<B>(points, star.s));
        for k in 0..len {
            let at = first + e + k - m * each;
            B::add_scaled_by(sum, &weight, &B::run_at(&run, i + k, star.period), &mut self.room);
            B::add_to(&mut self.s[at], &B::take(sum));
            B::add_outer(&mut self.y[at], &by[m], &point(right, lane + k));
        }
        run.zeroize();
        len
    }

    /// Appends the folded entries of the stars.
    fn spread_stars(&mut self, plan: &Plan, points: &[Data], by: &[B::L]) {
        let (count, first, mut sum) = (self.layout.stars, self.s.len(), B::sum());
        let each = count.div_ceil(by.len());
        self.s.resize(first + each, B::NONE);
        self.y.resize(first + each, B::NONE);
        let mut e = 0;
        while e < count {
            e += self.spread_run((plan, points), (e, first, each), by, &mut sum);
        }
    }

    /// Appends the entry for lane t of folded group r.
    fn spread_lane(&mut self, right: &[B::L], r: usize, t: usize) {
        let (mut s, mut y) = (B::NONE, B::NONE);
        for m in 0..right.len() {
            let g = m * self.layout.each + r;
            if g < self.rows.left.len() {
                B::add_outer(&mut s, &self.rows.weights[g], &B::point(&self.rows.left[g], t));
                B::add_outer(&mut y, &right[m], &B::point(&self.rows.right[g], t));
            }
        }
        self.s.push(B::shift(&s, t));
        self.y.push(y);
    }

    /// Appends one entry for each lane of each folded group, and drops the groups. right holds the weight of each block.
    fn spread_groups(&mut self, right: &[B::L]) {
        for r in 0..self.layout.each {
            for t in 0..self.layout.width {
                self.spread_lane(right, r, t);
            }
        }
        self.rows.left.zeroize();
        self.rows.right.zeroize();
        (self.rows.left, self.rows.right, self.rows.weights) = (Vec::new(), Vec::new(), Vec::new());
    }

    /// Moves Z to the coin, whose weights over the 2 b - 1 nodes are wide.
    fn move_claim(&mut self, b: usize, sums: &Planes<B>, wide: &[B::L]) {
        let (weight, mut claim, mut zero) =
            (ring::embed::<B>(&self.z, &self.weights[0]), B::ZERO, self.claim);
        for i in 0..2 * b - 2 {
            let sum = B::read(&sums.data, B::RING.degree() * i);
            let kept = B::plus(&self.kept[i], &B::times(&weight, &sum));
            claim = B::plus(&claim, &B::times(&wide[i + 1], &kept));
            if i + 1 < b {
                zero = ring::minus::<B>(&zero, &kept);
            }
        }
        self.claim = B::plus(&claim, &B::times(&wide[0], &zero));
    }

    /// Weighs each group by its block in level l.
    fn weigh(&mut self, l: usize, by: &[B::L]) {
        let inner = if self.layout.stay == 2 { self.layout.blocks[1] } else { 1 };
        let run = if l == 0 { inner * self.layout.each } else { self.layout.each };
        for i in 0..self.rows.weights.len() {
            self.rows.weights[i] = B::times(&self.rows.weights[i], &by[i / run % by.len()]);
        }
    }

    /// False if the coin meets a node.
    pub fn take_level(&mut self, plan: &Plan, points: &[Data], l: usize, sums: &Data, g: &Digest) -> bool {
        let (b, sums) = (self.layout.blocks[l], seen::<B>(sums));
        let coin = B::draw_one(&mut coins::<B>("large-engine/coin", g));
        #[cfg(feature = "lab")]
        let coin =
            if B::RING.bits() == 1 && rule::off(self.without, rule::ON_NODE) { B::node(15) } else { coin };
        let by = ring::basis::<B>(&ring::denominators::<B>(b), &coin);
        let wide = ring::basis::<B>(&ring::denominators::<B>(2 * b - 1), &coin);
        self.move_claim(b, sums, &wide);
        self.fold(&by);
        if l == 0 {
            self.spread_stars(plan, points, &by);
            self.first = by.clone();
        }
        if l < self.layout.stay {
            self.weigh(l, &by);
        }
        if l + 1 == self.layout.stay {
            let right = if l == 1 { pairs::<B>(&self.first, &by) } else { by };
            self.spread_groups(&right);
        }
        !B::is_node(&coin)
    }

    /// Adds each run of a vector to each of the first `sides` sums, under a weight of its own for each sum.
    fn test(&mut self, x: &Planes<B>, count: usize, sides: usize, s: &mut Stream, sums: &mut [B::Sum; 2]) {
        let low = B::RING.degree() / B::RING.planes();
        for k in 0..count.div_ceil(low) {
            let len = low.min(count - low * k);
            let mut group = B::group(x, low * k, len, 0, 1, len);
            for side in 0..sides {
                B::add_group(&mut sums[side], &B::draw_one(s), &group, &mut self.room);
            }
            group.zeroize();
        }
    }

    pub fn form(&mut self, plan: &Plan, points: &[Data], g: &Digest) -> Data {
        let blind = plan.tests[self.test].form;
        let (mut s, mut sums) = (coins::<B>("large-engine/form", g), [B::sum(), B::sum()]);
        for i in 0..plan.nodes.len() {
            if tested(plan, B::RING, blind, i) {
                let twice = plan.nodes[i].shape.single() && !rule::off(self.without, rule::RAISED);
                self.test(held(points, Wire(i)), plan.nodes[i].count, 1 + twice as usize, &mut s, &mut sums);
            }
        }
        let power = raised::<B>(&plan.terms, self.me);
        let mut all = ring::scale::<B>(&B::take(&mut sums[1]), &power);
        B::add_to(&mut all, &B::take(&mut sums[0]));
        let mut out = ring::split::<B>(&ring::join::<B>(&self.z, &all, &mut self.room));
        out.add_scaled(held(points, blind), 1);
        B::hold(out)
    }

    pub fn open(&self) -> Data {
        let mut out = Planes::<B>::new(B::RING.planes(), B::RING.degree());
        for c in 0..out.planes {
            B::write(out.plane_mut(c), 0, &B::lane(&self.y[0], c));
        }
        B::hold(out)
    }

    /// The columns of the sum over the slots of weight, opened slot and functional.
    fn opened(&mut self, read: Read, shown: &[B::T]) -> Vec<B::T> {
        let mut sum = B::sum();
        for s in 0..if let Read::Lane(_) = read { 1 } else { shown.len() } {
            let by = columns::<B>(&functional::<B>(read, &self.rows.values, shown.len(), s));
            add_dual::<B>(&mut sum, &by, &shown[s], &mut self.room);
        }
        columns::<B>(&B::take(&mut sum))
    }

    /// Part i of X: its way to read, its factor and its element.
    fn part(&self, i: usize, x0: &Planes<B>) -> (Read, B::L, B::T) {
        if i < self.linear.len() {
            (self.rows.reads[i], self.extra[0].2, self.linear[i])
        } else if i > self.linear.len() {
            (Read::Out, B::node(1), self.s[0])
        } else if rule::off(self.without, rule::X0) {
            (Read::Unit, self.extra[1].2, B::NONE)
        } else {
            (Read::Unit, self.extra[1].2, whole::<B>(x0, 0, B::RING.degree()))
        }
    }

    /// Adds part i of X times the opened slots. The sum part is zero before and after.
    fn add_part(&mut self, i: usize, x0: &Planes<B>, shown: &[B::T], sum: &mut B::Sum, part: &mut B::Sum) {
        let (read, by, mut x) = self.part(i, x0);
        B::add_scaled_by(part, &by, &x, &mut self.room);
        x = B::take(part);
        let columns = self.opened(read, shown);
        add_dual::<B>(sum, &columns, &x, &mut self.room);
        x.zeroize();
    }

    pub fn blind(&mut self, plan: &Plan, points: &[Data], slots: &Data) -> Data {
        let (w, n, wires) = (B::RING.planes(), B::RING.degree(), self.wires(plan));
        let (slots, x0, mut shown) = (seen::<B>(slots), held::<B>(points, wires.x0), Vec::new());
        for s in 0..self.weights.len() {
            shown.push(ring::scale::<B>(&slot(slots, s), &self.weights[s]));
        }
        let (mut sum, mut part) = (B::sum(), B::sum());
        for i in 0..self.linear.len() + 2 {
            self.add_part(i, x0, &shown, &mut sum, &mut part);
        }
        let mut beta = whole::<B>(held(points, wires.beta), 0, n);
        if rule::off(self.without, rule::BLIND) {
            beta = first_lane::<B>(&B::node(1));
        }
        B::add_lanewise(&mut part, &B::take(&mut sum), &beta, &mut self.room);
        let claim = B::times(&ring::join::<B>(&self.z, &beta, &mut self.room), &self.claim);
        let mask = ring::scale::<B>(&whole::<B>(held(points, wires.last), 0, n / w), &self.weights[0]);
        let rest = B::plus(&claim, &ring::join::<B>(&self.z, &mask, &mut self.room));
        let mut out = Planes::<B>::new(1, n);
        B::write(&mut out.data, 0, &ring::minus::<B>(&B::total(&mut part), &rest));
        beta.zeroize();
        B::hold(out)
    }

    pub fn passes(&self, value: &Data, e: &Data) -> bool {
        let (Some(value), Some(e)) = (B::view(value), B::view(e)) else { return false };
        let mask = ring::join::<B>(&self.z, &whole(value, 0, value.count), &mut B::room());
        ring::vanishes::<B>(&B::plus(&mask, &B::read(&e.data, 0)))
    }
}
