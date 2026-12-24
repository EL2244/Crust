//! The check of a firm program in one ring, with a claim in each slot. Levels keep the sum over all slots.
use super::*;
use crate::Set;
use crate::fp;
use crate::fq;
use crate::gr;
use crate::keys::Terms;
use crate::program::firm::Test;

/// A check ring with the weights of senders.
pub(super) trait Weighed: Big {
    /// The weight of sender j over a panel at a slot.
    fn weight(terms: &Terms, panel: Set, j: usize, slot: usize) -> Self;
}

impl Weighed for K {
    fn weight(terms: &Terms, panel: Set, j: usize, slot: usize) -> K {
        K::embed(terms.small(), terms.small().lagrange_at(panel, j, terms.slot(slot)))
    }
}

impl Weighed for F {
    fn weight(_: &Terms, panel: Set, j: usize, slot: usize) -> F {
        F::embed(fq::lagrange_at(panel, j, slot))
    }
}

impl Weighed for P {
    fn weight(_: &Terms, panel: Set, j: usize, slot: usize) -> P {
        P::embed(fp::lagrange_at(panel, j, slot))
    }
}

impl Weighed for Lam {
    fn weight(terms: &Terms, panel: Set, j: usize, slot: usize) -> Lam {
        let e = terms.small();
        Lam::embed(&Lam::basis(e), &gr::lagrange(e, panel, j, terms.slot(slot)), 32)
    }
}

/// Appends count weights for a line of a check in this ring.
fn draw<T: Big>(
    line: &Line,
    count: usize,
    ring: Ring,
    coins: &mut Stream,
    without: u64,
    weights: &mut Vec<T>,
) {
    let start = weights.len();
    T::draw_many(coins, count, weights);
    if rule::off(without, rule::ROW_WEIGHTS | line.rule) {
        weights[start..].fill(T::node((without & line.rule == 0) as usize));
    }
    T::lower(&mut weights[start..], line.ring, ring);
}

/// The weights of all rows, and the first weight of each line, small lines first.
pub(super) fn weights<T: Big>(
    plan: &Plan,
    test: &Test,
    coins: &mut Stream,
    without: u64,
) -> (Vec<T>, Vec<usize>) {
    let (mut weights, mut starts) = (Vec::new(), Vec::new());
    for i in 0..test.small.len() {
        let line = &plan.lines[test.small[i]];
        starts.push(weights.len());
        draw(line, line.groups(T::PACK), test.ring, coins, without, &mut weights);
    }
    for i in 0..test.whole.len() {
        let line = &plan.lines[test.whole[i]];
        starts.push(weights.len());
        draw(line, line.count, test.ring, coins, without, &mut weights);
    }
    (weights, starts)
}

/// The claims <X_s, Y_s> = Z_s. Only their sum holds. With no level only dots and whole products enter X, Y.
pub(super) fn sides<T: Big>(
    plan: &Plan,
    test: &Test,
    store: &Store,
    coins: &mut Stream,
    without: u64,
) -> Vec<Side<T>> {
    split(plan, test, store, coins, without, false)
}

/// The room that X and Y take in each slot.
fn room(plan: &Plan, test: &Test, slots: usize, stars: bool) -> Vec<usize> {
    let mut room = vec![1; slots];
    for i in 0..test.small.len() {
        let line = &plan.lines[test.small[i]];
        room[line.slot.unwrap_or(0)] += line.joined();
        if let (Some((_, s)), true) = (line.form.star, stars) {
            room[line.slot.unwrap_or(0)] += plan.count(s);
        }
    }
    for i in 0..test.whole.len() {
        let line = &plan.lines[test.whole[i]];
        room[line.slot.unwrap_or(0)] += line.count * line.form.products.len();
    }
    room
}

/// Claims with no row.
fn empty<T: Big>(room: &[usize]) -> Vec<Side<T>> {
    let mut out = Vec::with_capacity(room.len());
    for s in 0..room.len() {
        let (x, y, z) = (Vec::with_capacity(room[s]), Vec::with_capacity(room[s]), T::default());
        let groups = Groups { entries: Vec::new(), weights: Vec::new(), size: 0 };
        out.push(Side { groups, first: Vec::new(), x, y, z, others: Vec::new() });
    }
    out
}

/// Whether the products of a small line count in Z.
fn in_rows(line: &Line, folded: bool, stars: bool) -> bool {
    !folded && !(stars && line.form.star.is_some() && line.form.products.is_empty())
}

/// Appends count groups for each product of a small line.
fn add_groups<T: Big>(groups: &mut Groups<T>, line: &Line, w: &[T], count: usize) {
    for t in 0..line.form.products.len() {
        let (left, right) = line.form.products[t];
        for group in 0..count {
            groups.entries.push(Entry { left, right, group, weight: groups.weights.len() });
            groups.weights.push(w[group]);
        }
        groups.size = groups.entries.len().div_ceil(8);
    }
}

/// A small line in its own slot, but for its dot.
fn own_small<T: Big>(
    side: &mut Side<T>,
    (plan, store): (&Plan, &Store),
    line: &Line,
    w: &[T],
    (folded, stars): (bool, bool),
) {
    if line.dot.is_none() {
        side.z = side.z.minus(&T::rows(plan, store, line, w, in_rows(line, folded, stars)));
    }
    if folded | stars {
        T::starred(plan, store, line, w, &mut side.x, &mut side.y);
    }
    add_groups(&mut side.groups, line, w, if folded { line.count.div_ceil(T::PACK) } else { 0 });
}

/// The parts of a small line in their slots.
fn add_parts<T: Big>(out: &mut [Side<T>], plan: &Plan, store: &Store, line: &Line, w: &[T]) {
    for k in 0..line.parts.len() {
        let (part, slot) = (Form::linear(line.parts[k]), plan.nodes[line.parts[k].0].slot);
        let part = Line::plain((line.ring, line.count), part, (None, None), None, 0);
        out[slot].z = out[slot].z.minus(&T::rows(plan, store, &part, w, false));
    }
}

/// The lanes from 1 on of a row that lies across the slots.
fn add_across<T: Big>(out: &mut [Side<T>], store: &Store, line: &Line, w: &[T]) {
    if let (Some(a), None) = (line.form.linear, line.slot) {
        for s in 1..out.len() {
            out[s].z = out[s].z.minus(&w[0].times(&T::of(store.point(a))[s]));
        }
    }
}

/// The products of a line of whole values.
fn add_products<T: Big>(store: &Store, line: &Line, w: &[T], x: &mut Vec<T>, y: &mut Vec<T>) {
    for t in 0..line.form.products.len() {
        let (left, right) = line.form.products[t];
        for l in 0..line.count {
            x.push(w[l].times(&T::of(store.point(left))[l]));
        }
        y.extend_from_slice(T::of(store.point(right)));
    }
}

/// A line of whole values in its own slot.
fn own_whole<T: Big>(side: &mut Side<T>, store: &Store, line: &Line, w: &[T]) {
    if let Some(a) = line.form.linear {
        side.z = side.z.minus(&T::dot(&w[..line.count], &T::of(store.point(a))[..line.count]));
    }
    if let Some(a) = line.wire {
        side.z = side.z.plus(&T::dot(&w[..line.count], T::of(store.point(a))));
    }
    if let Some(a) = line.public {
        side.z = side.z.plus(&T::dot(&w[..line.count], T::of(store.public(a))));
    }
    add_products(store, line, w, &mut side.x, &mut side.y);
}

/// The dot of a small line, if it has one.
fn add_dot<T: Big>(side: &mut Side<T>, plan: &Plan, store: &Store, line: &Line, w: &[T]) {
    if line.dot.is_some() {
        let linear = T::joined(plan, store, line, w, &mut side.x, &mut side.y);
        side.z = side.z.minus(&linear);
    }
}

/// The last masks.
fn add_lasts<T: Big>(out: &mut [Side<T>], test: &Test, store: &Store, without: u64) {
    for i in 0..test.lasts.len() {
        let (s, mask) = (test.lasts[i].slot, T::of(store.point(test.lasts[i].mask))[0]);
        let mask = if rule::off(without, rule::LAST_MASK) { T::default() } else { mask };
        out[s].x.push(mask);
        out[s].y.push(T::default());
    }
}

/// The same as sides, where stars may stand in X and Y also without levels, as accounts need it.
pub(super) fn split<T: Big>(
    plan: &Plan,
    test: &Test,
    store: &Store,
    coins: &mut Stream,
    without: u64,
    stars: bool,
) -> Vec<Side<T>> {
    let ((weights, starts), folded) = (weights::<T>(plan, test, coins, without), !test.blocks.is_empty());
    let mut out = empty(&room(plan, test, plan.terms.slots, folded | stars));
    for i in 0..test.small.len() {
        let (line, w) = (&plan.lines[test.small[i]], &weights[starts[i]..]);
        own_small(&mut out[line.slot.unwrap_or(0)], (plan, store), line, w, (folded, stars));
        add_parts(&mut out, plan, store, line, w);
    }
    for i in 0..test.whole.len() {
        let (line, w) = (&plan.lines[test.whole[i]], &weights[starts[test.small.len() + i]..]);
        add_across(&mut out, store, line, w);
        own_whole(&mut out[line.slot.unwrap_or(0)], store, line, w);
    }
    for i in 0..test.small.len() {
        let (line, w) = (&plan.lines[test.small[i]], &weights[starts[i]..]);
        add_dot(&mut out[line.slot.unwrap_or(0)], plan, store, line, w);
    }
    add_lasts(&mut out, test, store, without);
    out
}

/// The points of G_s at the nodes 1 to 2b - 2, each times the weight at its slot over that at slot 0, summed.
fn values<T: Weighed>(sides: &[Side<T>], plan: &Plan, store: &Store, b: usize, me: usize, over: T) -> Vec<T> {
    let mut out = vec![T::default(); 2 * b - 2];
    for s in 0..sides.len() {
        if !sides[s].x.is_empty() {
            let (mut part, w) =
                (sides[s].values(plan, store, b), T::weight(&plan.terms, plan.parties.wide, me, s));
            for m in 0..out.len() {
                out[m] = out[m].plus(&part[m].times(&w.times(&over)));
            }
            part.zeroize();
        }
    }
    out
}

/// Folds one slot. An empty one folds Z alone.
fn fold_one<T: Big>(side: &mut Side<T>, plan: &Plan, store: &Store, wait: bool, kept: &[T], coin: T) {
    if side.x.is_empty() {
        side.x.push(T::default());
        side.y.push(T::default());
        side.fold(plan, store, false, kept, coin);
        side.x.clear();
        side.y.clear();
    } else {
        let wait = wait & !side.groups.entries.is_empty();
        side.fold(plan, store, wait, kept, coin);
    }
}

/// Folds all slots at one coin. Only slot 0 takes the kept values.
pub(super) fn fold<T: Big>(
    sides: &mut [Side<T>],
    plan: &Plan,
    store: &Store,
    wait: bool,
    kept: &[T],
    coin: T,
) -> bool {
    let none = vec![T::default(); kept.len()];
    if coin.is_node() {
        return false;
    }
    for s in 0..sides.len() {
        let kept = if s == 0 { kept } else { &none[..] };
        fold_one(&mut sides[s], plan, store, wait, kept, coin);
    }
    true
}

/// The points of the tested wires: X_s - x_s for each place of Open, and the part of the sum of the rows in each slot.
pub(super) fn tested<T: Big>(sides: &[Side<T>], plan: &Plan, test: &Test, store: &Store) -> (Vec<T>, Vec<T>) {
    let (mut lasts, mut rows) = (Vec::with_capacity(test.lasts.len()), Vec::with_capacity(sides.len()));
    for s in 0..sides.len() {
        let all = if test.lasts.is_empty() { T::dot(&sides[s].x, &sides[s].y) } else { T::default() };
        rows.push(all.minus(&sides[s].z));
    }
    for i in 0..test.lasts.len() {
        let (s, step) = (test.lasts[i].slot, &plan.steps[test.lasts[i].place.0]);
        if let Some(public) = step.public {
            let x = T::of(store.public(public))[0];
            lasts.push(sides[s].x[0].minus(&x));
            rows[s] = rows[s].plus(&x.times(&sides[s].y[0]));
        }
    }
    (lasts, rows)
}

/// The sum over the slots of weight times blind times part.
fn blinded<T: Weighed>(plan: &Plan, store: &Store, me: usize, blinds: &[Option<Wire>], parts: &[T]) -> T {
    let mut out = T::default();
    for s in 0..blinds.len() {
        if let (Some(b), true) = (blinds[s], s < parts.len()) {
            let w = T::weight(&plan.terms, plan.parties.preparers, me, s);
            out = out.plus(&w.times(&T::of(store.point(b))[0].times(&parts[s])));
        }
    }
    out
}

fn terms<T: Weighed>(
    sides: &[Side<T>],
    plan: &Plan,
    test: &Test,
    store: &Store,
    me: usize,
    gap: &Data,
) -> Vec<T> {
    let ((mut lasts, mut rows), mut out) =
        (tested(sides, plan, test, store), Vec::with_capacity(test.lasts.len() + 2));
    for i in 0..lasts.len() {
        let w = T::weight(&plan.terms, plan.parties.preparers, me, test.lasts[i].slot);
        out.push(w.times(&T::of(store.point(test.lasts[i].blind))[0].times(&lasts[i])));
    }
    if !test.rows.is_empty() {
        out.push(blinded(plan, store, me, &test.rows, &rows));
    }
    if !test.gap.is_empty() {
        out.push(blinded(plan, store, me, &test.gap, T::of(gap)));
    }
    lasts.zeroize();
    rows.zeroize();
    out
}

fn total<T: Weighed>(plan: &Plan, me: usize, terms: &[T], word: &Data) -> Data {
    let mut out = T::weight(&plan.terms, plan.parties.preparers, me, 0).times(&T::of(word)[0]);
    for i in 0..terms.len() {
        out = out.plus(&terms[i]);
    }
    T::wrap(vec![out])
}

/// The weight of sender j at slot 0 times its word, plus these terms.
pub(crate) fn sum(plan: &Plan, me: usize, terms: &Data, word: &Data) -> Data {
    match word {
        Data::K(_) => total(plan, me, terms.k(), word),
        Data::F(_) => total(plan, me, terms.f(), word),
        Data::L(_) => total(plan, me, terms.l(), word),
        _ => total(plan, me, terms.p(), word),
    }
}

/// A party's points of the claims of one ring.
pub(crate) struct Spread(pub(super) Sides);

pub(super) enum Sides {
    K(Vec<Side<K>>),
    F(Vec<Side<F>>),
    P(Vec<Side<P>>),
    L(Vec<Side<Lam>>),
}

impl Spread {
    /// Draws the weights of all rows from the coins, and forms the claims.
    pub fn new(plan: &Plan, test: &Test, store: &Store, coins: &mut Stream, without: u64) -> Spread {
        Spread(match test.ring {
            Ring::K => Sides::K(sides(plan, test, store, coins, without)),
            Ring::F => Sides::F(sides(plan, test, store, coins, without)),
            Ring::L(_) => Sides::L(sides(plan, test, store, coins, without)),
            _ => Sides::P(sides(plan, test, store, coins, without)),
        })
    }

    /// What party me hands in for a level, whose place takes the weight at slot 0.
    pub fn values(&self, plan: &Plan, test: &Test, store: &Store, level: usize, me: usize) -> Data {
        let (b, wide) = (test.blocks[level], plan.parties.wide);
        match &self.0 {
            Sides::K(s) => {
                K::wrap(values(s, plan, store, b, me, K::weight(&plan.terms, wide, me, 0).inverse()))
            }
            Sides::F(s) => {
                F::wrap(values(s, plan, store, b, me, F::embed(fq::inverse(fq::lagrange(wide, me)))))
            }
            Sides::P(s) => {
                P::wrap(values(s, plan, store, b, me, P::embed(fp::inverse(fp::lagrange_at(wide, me, 0)))))
            }
            Sides::L(s) => {
                let e = plan.terms.small();
                let over = gr::inverse(e, &gr::lagrange(e, wide, me, 0));
                Data::L(values(s, plan, store, b, me, Lam::embed(&Lam::basis(e), &over, 32)))
            }
        }
    }

    /// Draws the coin and folds, from the kept wire of the level. False if the coin is a node.
    pub fn fold(
        &mut self,
        plan: &Plan,
        test: &Test,
        store: &Store,
        level: usize,
        coins: &mut Stream,
    ) -> bool {
        let Some(kept) = plan.steps[test.levels[level].0].out else { return false };
        let (wait, shown) = (test.split && level == 0, store.point(kept));
        match &mut self.0 {
            Sides::K(s) => fold(s, plan, store, wait, shown.k(), K::draw(coins)),
            Sides::F(s) => fold(s, plan, store, wait, shown.f(), F::draw(coins)),
            Sides::P(s) => fold(s, plan, store, wait, shown.p(), P::draw(coins)),
            Sides::L(s) => fold(s, plan, store, wait, shown.l(), Lam::draw(coins, 22)),
        }
    }

    /// The point of X in a slot after the last level.
    pub fn left(&self, slot: usize) -> Data {
        match &self.0 {
            Sides::K(s) => K::wrap(vec![s[slot].x[0]]),
            Sides::F(s) => F::wrap(vec![s[slot].x[0]]),
            Sides::P(s) => P::wrap(vec![s[slot].x[0]]),
            Sides::L(s) => Data::L(vec![s[slot].x[0]]),
        }
    }

    /// The terms of party me in the tally, one for each tested wire: those of Open, the sum of the rows and the gap of
    /// the ties, whose parts gap holds by slot.
    pub fn terms(&self, plan: &Plan, test: &Test, store: &Store, me: usize, gap: &Data) -> Data {
        match &self.0 {
            Sides::K(s) => K::wrap(terms(s, plan, test, store, me, gap)),
            Sides::F(s) => F::wrap(terms(s, plan, test, store, me, gap)),
            Sides::P(s) => P::wrap(terms(s, plan, test, store, me, gap)),
            Sides::L(s) => Data::L(terms(s, plan, test, store, me, gap)),
        }
    }
}
