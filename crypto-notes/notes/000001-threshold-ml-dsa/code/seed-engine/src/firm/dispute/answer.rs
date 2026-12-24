//! A party's claims.
use super::Held;
use super::Read;
use super::asks::*;
use super::field::Base;
use super::field::Whole;
use super::field::at_slots;
use super::field::pt;
use super::folds;
use super::rows;
use super::sums::Cache;
use super::sums::Sum;
use super::sums::Value;
use super::sums::View;
use super::sums::carried;
use super::sums::point;
use crate::Set;
use crate::check::trace::Replay;
use crate::firm::crew::Crew;
use crate::firm::pads::Class;
use crate::firm::pads::Label;
use crate::firm::spot;
use crate::hash::Digest;
use crate::hash::Key;
use crate::lanes::LANES;
use crate::program::Kind;
use crate::program::Line;
use crate::program::Place;
use crate::program::Plan;
use crate::program::Public as Reply;
use crate::program::Ring;
use crate::program::Step;
use crate::program::Wire;
use crate::program::firm::Load;
use crate::program::firm::Test;
use crate::program::firm::class;
use crate::program::members;
use crate::store::Store;
use crate::wire;

/// What a party brings to a question.
#[derive(Clone, Copy)]
pub struct Own<'a, T> {
    pub me: usize,
    pub setup: &'a Digest,
    pub crew: &'a Crew,
    pub replay: &'a Replay,
    /// The weight times the word of the tally, and the parts of the gap by slot.
    pub word: &'a T,
    pub gap: &'a [T],
}

/// The mask and the reply of the wire of a line, if a reply gives it.
fn shown(cache: &Cache, line: &Line) -> Option<(Wire, Reply)> {
    if let Some(w) = line.wire { cache.shown[w.0] } else { None }
}

/// The form of a lane of a place less its mask, by slot, from points on the lanes that its row reads.
pub fn term<T: Whole>(
    (v, cache): (View, &Cache),
    (line, lane): (usize, usize),
    r: &rows::Reads,
    claims: &[Value<T>],
) -> Vec<Value<T>> {
    let (base, line) = (Base::of(&v.plan.terms, T::RING), &v.plan.lines[line]);
    let mut out = rows::parts(&v.plan.terms, line, r, claims);
    if let Some((_, p)) = shown(cache, line) {
        let (reply, s) =
            (Value::of(base, line.ring, v.store.public(p), line.count, lane), line.slot.unwrap_or(0));
        out[s] = out[s].minus(base, &Value::default().minus(base, &reply));
    }
    out
}

fn points<T: Whole>(v: View, cache: &Cache, r: &rows::Reads) -> Vec<Value<T>> {
    let mut out = Vec::with_capacity(r.lanes.len());
    for k in 0..r.lanes.len() {
        out.push(point(v, cache, r.lanes[k].0, r.lanes[k].1));
    }
    out
}

/// The label of the pads of a place.
pub fn label(v: View, setup: &Digest, place: usize) -> Label {
    let step = &v.plan.steps[place];
    Label { setup: *setup, round: step.round, view: v.views[step.round - 1], class: class(step.ring) }
}

/// Whether a place has pads or covers, and this lane.
pub fn padded(plan: &Plan, place: usize, lane: usize) -> bool {
    place < plan.steps.len()
        && lane < plan.steps[place].count
        && matches!(plan.steps[place].kind, Kind::Kept | Kind::Open | Kind::Sum)
}

fn put_all<T: Whole>(x: &[T], out: &mut Vec<u8>) {
    for i in 0..x.len() {
        x[i].put(out);
    }
}

/// Entry s of a list, or zero past its end.
fn or_zero<T: Whole>(x: &[T], s: usize) -> T {
    if s < x.len() { x[s] } else { T::default() }
}

/// The weight times the blind of the rows in slot s, or zero if there is none.
fn blinded<T: Whole>(store: &Store, blinds: &[Option<Wire>], s: usize, weight: T) -> T {
    let blind = if s < blinds.len() { blinds[s] } else { None };
    if let Some(b) = blind { weight.times(&T::of(store.point(b))[0]) } else { T::default() }
}

/// Appends the form less the mask on one lane of an element of a bundle. False if its place has no line.
fn form<T: Whole>(v: View, cache: &Cache, [slot, _, place, at]: [usize; 4], out: &mut Vec<u8>) -> bool {
    let Some(line) = cache.lines[place] else { return false };
    let (base, r) = (Base::of(&v.plan.terms, T::RING), rows::reads(v.plan, &v.plan.lines[line], at));
    base.put(term((v, cache), (line, at), &r, &points::<T>(v, cache, &r))[slot].small, out);
    true
}

/// The same for all its lanes.
fn forms<T: Whole>(v: View, cache: &Cache, all: &[[usize; 4]], out: &mut Vec<u8>) -> bool {
    for k in 0..all.len() {
        if !form::<T>(v, cache, all[k], out) {
            return false;
        }
    }
    true
}

/// The weights times the blinds of the rows.
fn blind<T: Whole>(store: &Store, blinds: &[Option<Wire>], weights: &mut [T]) {
    for s in 0..weights.len() {
        weights[s] = blinded(store, blinds, s, weights[s]);
    }
}

/// The spots of these sets under a lane.
fn spots(plan: &Plan, carrier: &Carrier, lane: usize, sets: &[Set]) -> Vec<Spot> {
    let mut out = Vec::new();
    for k in 0..sets.len() {
        out.push(Spot::of(plan, carrier, lane, sets[k]));
    }
    out
}

/// The lanes of sum place number k of a pair that lie in from..to, among all their lanes.
fn within(before: &[usize], k: usize, from: usize, to: usize) -> (usize, usize) {
    (if from > before[k] { from } else { before[k] }, if to < before[k + 1] { to } else { before[k + 1] })
}

/// The weighted pads from..to.
fn weigh<T: Whole>(base: Base, weights: &[T], pads: &[u32], from: usize, to: usize) -> T {
    let mut sum = T::default();
    for i in from..to {
        sum = sum.plus(&weights[i].times(&T::small(base, pt(pads[i]))));
    }
    sum
}

/// The name of sum number k of a question on ties.
pub fn tie_sum(parts: &[(usize, usize)], k: usize) -> [usize; 3] {
    if k < parts.len() { [GAP, parts[k].0, parts[k].1] } else { [MU, k - parts.len(), 0] }
}

/// Appends the points of the sums of the gap, and modulo q those of mu. False if one is missing.
fn tie_parts<T: Whole, H: Held>(
    v: View,
    cache: &mut Cache,
    held: &H,
    public: &mut Public<T>,
    out: &mut Vec<u8>,
) -> bool {
    let parts = gaps::<T>(v.plan);
    let count = parts.len() + if T::RING == Ring::F { summed(v.plan).len() } else { 0 };
    for k in 0..count {
        let Some(x) = whole_sum(v, cache, held, public, tie_sum(&parts, k)) else { return false };
        x.put(out);
    }
    true
}

/// The point of all terms of a sum.
fn whole_sum<T: Whole, H: Held>(
    v: View,
    cache: &mut Cache,
    held: &H,
    public: &mut Public<T>,
    of: [usize; 3],
) -> Option<T> {
    let sum = public.sum(v, cache, held, of)?;
    sum.part(v, cache, held, 0, sum.len())
}

/// Appends the point on a lane or a carried value. False if there is none.
fn lane<T: Whole, H: Held>(v: View, cache: &Cache, held: &H, at: Read, out: &mut Vec<u8>) -> bool {
    let base = Base::of(&v.plan.terms, T::RING);
    match at {
        Read::Lane(w, l) => point::<T>(v, cache, w, l).put(base, v.plan.nodes[w.0].ring.whole(), out),
        Read::Carried(n) => {
            let Some(x) = carried(held, T::SMALL, n) else { return false };
            base.put(x, out)
        }
    }
    true
}

/// The points of the terms from..to of a sum.
fn lanes<T: Whole, H: Held>(
    v: View,
    cache: &Cache,
    held: &H,
    sum: &Sum<T>,
    (from, to): (usize, usize),
) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    for i in from..to {
        if !lane::<T, H>(v, cache, held, sum.term(i).0, &mut out) {
            return None;
        }
    }
    Some(out)
}

/// The parts of a sum between these cuts.
fn parts<T: Whole, H: Held>(
    v: View,
    cache: &Cache,
    held: &H,
    sum: &Sum<T>,
    ends: &[usize],
) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    for k in 0..ends.len() - 1 {
        sum.part(v, cache, held, ends[k], ends[k + 1])?.put(&mut out);
    }
    Some(out)
}

fn cut<T: Whole, H: Held>(
    v: View,
    cache: &mut Cache,
    held: &H,
    public: &mut Public<T>,
    [a, b, c, d, e]: [usize; 5],
) -> Option<Vec<u8>> {
    let sum = public.sum(v, cache, held, [a, b, c])?;
    if d >= e || e > sum.len() {
        return None;
    }
    if e - d > PARTS { parts(v, cache, held, sum, &cuts(d, e)) } else { lanes(v, cache, held, sum, (d, e)) }
}

fn row<T: Whole>(v: View, cache: &Cache, line: &Line, lane: usize) -> Vec<u8> {
    let (base, mut out) = (Base::of(&v.plan.terms, T::RING), Vec::new());
    let claims = points::<T>(v, cache, &rows::reads(v.plan, line, lane));
    for k in 0..claims.len() {
        claims[k].put(base, line.ring.whole(), &mut out);
    }
    out
}

impl<T: Whole> Own<'_, T> {
    /// The blinds of the sum of the rows, each with its part if the test has levels.
    fn on_rows(self, store: &Store, test: &Test, out: &mut Vec<u8>) {
        for s in 0..test.rows.len() {
            if let Some(b) = test.rows[s] {
                T::of(store.point(b))[0].put(out);
                if !test.levels.is_empty() {
                    T::of(&self.replay.rows)[s].put(out);
                }
            }
        }
    }

    fn start(self, store: &Store, test: &Test) -> Vec<u8> {
        let mut out = Vec::new();
        self.word.put(&mut out);
        put_all(T::of(&self.replay.terms), &mut out);
        for i in 0..test.lasts.len() {
            T::of(&self.replay.x)[test.lasts[i].slot].put(&mut out);
            T::of(store.point(test.lasts[i].blind))[0].put(&mut out);
        }
        self.on_rows(store, test, &mut out);
        for s in 0..test.gap.len() {
            if let Some(b) = test.gap[s] {
                T::of(store.point(b))[0].put(&mut out);
                or_zero(self.gap, s).put(&mut out);
            }
        }
        out
    }

    /// The weight at each slot, times the blind if the test has no levels.
    fn factors(self, v: View, test: &Test) -> Vec<T> {
        let mut out = at_slots(&v.plan.terms, v.plan.parties.preparers, self.me);
        if test.levels.is_empty() {
            blind(v.store, &test.rows, &mut out);
        }
        out
    }

    /// The mask and the weighted term at each node of a level.
    fn level(self, (v, cache): (View, &Cache), step: &Step, l: usize, weight: &T, out: &mut Vec<u8>) {
        for m in 0..step.count {
            if let Some(mask) = step.mask {
                point::<T>(v, cache, mask, m).whole.put(out);
            }
            T::of(&self.replay.levels[l])[m].times(weight).put(out);
        }
    }

    /// The same for all levels.
    fn nodes(self, (v, cache): (View, &Cache), levels: &[Place], weight: &T, out: &mut Vec<u8>) {
        for l in 0..levels.len() {
            self.level((v, cache), &v.plan.steps[levels[l].0], l, weight, out);
        }
    }

    fn levels(self, v: View, cache: &Cache, public: &Public<T>) -> Vec<u8> {
        let (test, mut out) = (&tests(v.plan)[public.test], Vec::new());
        let factors = self.factors(v, test);
        for i in 0..test.lasts.len() {
            T::of(&self.replay.y)[test.lasts[i].slot].put(&mut out);
        }
        put_all(&T::of(&self.replay.first)[..v.plan.terms.slots], &mut out);
        public.rows.terms(v, &[0, public.rows.len()], &factors)[0].put(&mut out);
        self.nodes((v, cache), &test.levels, &factors[0], &mut out);
        out
    }

    /// The own keys under a vector, with their sets. The caller wipes them.
    fn keys(self, load: &Load) -> (Vec<Key>, Vec<Set>) {
        if packed(load) {
            return (self.crew.covers.clone(), self.crew.sets.clone());
        }
        let (others, mut keys, mut sets) =
            (members(load.senders & !(1 << self.me)), Vec::with_capacity(32), Vec::new());
        for k in 0..others.len() {
            keys.push(self.crew.pairs[others[k]]);
            sets.push(1 << self.me | 1 << others[k]);
        }
        (keys, sets)
    }

    /// The values of the own keys under a lane of a place, after the parts of the element of a bundle.
    fn pads(self, v: View, cache: &Cache, place: usize, lane: usize) -> Option<Vec<u8>> {
        let (carrier, mut out) = (carrier(v.plan, place)?, Vec::new());
        let load = &carrier.0[carrier.1];
        if (load.senders >> self.me) & 1 == 0 {
            return None;
        }
        if packed(load) {
            let all = entries(v.plan, load, (carrier.2 + lane) % load.ask.count);
            if !forms::<T>(v, cache, &all, &mut out) {
                return None;
            }
        }
        let ((mut keys, sets), label) = (self.keys(load), label(v, self.setup, place));
        for first in 0..sets.len().div_ceil(LANES) {
            let from = LANES * first;
            let to = if sets.len() < from + LANES { sets.len() } else { from + LANES };
            let spots = spots(v.plan, &carrier, lane, &sets[from..to]);
            values(&label, &keys[from..to], &sets[from..to], &spots, &mut out);
        }
        zeroize::Zeroize::zeroize(&mut keys);
        Some(out)
    }

    /// The pads with another party on count lanes of a sum place, from a lane on.
    fn pads_at(self, v: View, other: usize, place: usize, lane: usize, count: usize) -> Option<Vec<u32>> {
        let (pair, mut bytes): (Set, _) = (1 << self.me | 1 << other, Vec::new());
        let at = Spot::of(v.plan, &carrier(v.plan, place)?, lane, pair).at;
        let spot = Spot { class: Class::Long, at, count, step: 1 };
        values(&label(v, self.setup, place), &[self.crew.pairs[other]], &[pair], &[spot], &mut bytes);
        wire::take_residues(&bytes, count).ok()
    }

    /// The pads with another party on the lanes from..to of the sum places that both send.
    fn shared_pads(self, v: View, other: usize, from: usize, to: usize) -> Option<Vec<u32>> {
        let pair: Set = 1 << self.me | 1 << other;
        let ((places, before), mut out) = (shared(v.plan, pair), Vec::with_capacity(to - from));
        for k in 0..places.len() {
            let (first, end) = within(&before, k, from, to);
            if first < end {
                let place = summed(v.plan)[places[k]].place.0;
                out.extend_from_slice(&self.pads_at(v, other, place, first - before[k], end - first)?);
            }
        }
        Some(out)
    }

    /// The same pads under the weights of their ties, on the ranges between these cuts.
    fn weighed_pads(self, v: View, cache: &mut Cache, other: usize, cuts: &[usize]) -> Option<Vec<T>> {
        let (from, to, base) = (cuts[0], cuts[cuts.len() - 1], Base::of(&v.plan.terms, T::RING));
        let (pads, mut out) = (self.shared_pads(v, other, from, to)?, Vec::new());
        let weights = pair_weights::<T>(v, cache, 1 << self.me | 1 << other, from, to)?;
        for k in 0..cuts.len() - 1 {
            out.push(weigh(base, &weights, &pads, cuts[k] - from, cuts[k + 1] - from));
        }
        Some(out)
    }

    /// Appends the weighted pads with another party on all sum places, if both send one. False if they are missing.
    fn with_one(self, v: View, cache: &mut Cache, other: usize, out: &mut Vec<u8>) -> bool {
        let (places, before) = shared(v.plan, 1 << self.me | 1 << other);
        if places.is_empty() {
            return true;
        }
        let Some(sums) = self.weighed_pads(v, cache, other, &[0, before[places.len()]]) else { return false };
        sums[0].put(out);
        true
    }

    /// The same with each of these parties.
    fn with_all(self, v: View, cache: &mut Cache, others: &[usize], out: &mut Vec<u8>) -> bool {
        for k in 0..others.len() {
            if !self.with_one(v, cache, others[k], out) {
                return false;
            }
        }
        true
    }

    fn ties<H: Held>(self, v: View, cache: &mut Cache, held: &H, public: &mut Public<T>) -> Option<Vec<u8>> {
        let (others, mut out) = (members(v.plan.parties.preparers & !(1 << self.me)), Vec::new());
        if !tie_parts(v, cache, held, public, &mut out) {
            return None;
        }
        if T::RING == Ring::F && !self.with_all(v, cache, &others, &mut out) {
            return None;
        }
        Some(out)
    }

    fn terms(self, v: View, public: &Public<T>, test: &Test, from: usize, to: usize) -> Vec<u8> {
        let mut out = Vec::new();
        put_all(&public.rows.terms(v, &cuts(from, to), &self.factors(v, test)), &mut out);
        out
    }

    /// Whether a number names a pair with this party, in the ring that has sum places.
    fn in_pair(self, pair: usize) -> bool {
        T::RING == Ring::F && (pair as u64).count_ones() == 2 && (pair >> self.me) & 1 == 1
    }

    fn pair(self, v: View, cache: &mut Cache, pair: usize, from: usize, to: usize) -> Option<Vec<u8>> {
        let (other, before) =
            ((pair & !(1 << self.me)).trailing_zeros() as usize, shared(v.plan, pair as Set).1);
        if from >= to || to > before[before.len() - 1] {
            return None;
        }
        let (base, mut out) = (Base::of(&v.plan.terms, T::RING), Vec::new());
        if to - from > PARTS {
            put_all(&self.weighed_pads(v, cache, other, &cuts(from, to))?, &mut out);
            return Some(out);
        }
        let pads = self.shared_pads(v, other, from, to)?;
        for k in 0..pads.len() {
            base.put(pt(pads[k]), &mut out);
        }
        Some(out)
    }

    /// The claims, or None if the question does not belong to the view.
    pub fn answer<H: Held>(
        self,
        v: View,
        cache: &mut Cache,
        held: &H,
        public: &mut Public<T>,
        ask: &Ask,
    ) -> Option<Vec<u8>> {
        let (test, [a, b, c, ..]) = (&tests(v.plan)[ask.test], ask.n);
        match ask.kind {
            START => Some(self.start(v.store, test)),
            LEVELS if !test.levels.is_empty() => Some(self.levels(v, cache, public)),
            CUT => cut(v, cache, held, public, ask.n),
            ROWS if a < b && b <= public.rows.len() => Some(self.terms(v, public, test, a, b)),
            ROW if public.rows.lines.contains(&a) && b < v.plan.lines[a].count => {
                Some(row::<T>(v, cache, &v.plan.lines[a], b))
            }
            PADS if padded(v.plan, a, b) && class(v.plan.steps[a].ring) == class(T::RING) => {
                self.pads(v, cache, a, b)
            }
            TIES if !test.gap.is_empty() => self.ties(v, cache, held, public),
            PAIR if self.in_pair(a) => self.pair(v, cache, a, b, c),
            _ => None,
        }
    }
}

/// The weights of the lanes from..to of the sum places of a pair.
pub fn pair_weights<T: Whole>(
    v: View,
    cache: &mut Cache,
    pair: Set,
    from: usize,
    to: usize,
) -> Option<Vec<T>> {
    let ((places, before), mut out) = (shared(v.plan, pair), Vec::with_capacity(to - from));
    for k in 0..places.len() {
        let (first, end) = within(&before, k, from, to);
        if first < end {
            let tie = summed(v.plan)[places[k]].tie.0;
            out.extend_from_slice(&folds::tie_weights(cache.link(v)?, tie, first - before[k], end - first));
        }
    }
    Some(out)
}

/// Whether a set has a key under a vector.
fn keyed(load: &Load, covers: &[Set], set: Set) -> bool {
    if packed(load) { covers.contains(&set) } else { set.count_ones() == 2 && set & !load.senders == 0 }
}

/// The dispute on the key of a set under a lane of a place, if the set has a key there.
pub fn quarrel(v: View, covers: &[Set], [place, lane, set]: [usize; 3]) -> Option<spot::Spot> {
    if !padded(v.plan, place, lane) {
        return None;
    }
    let (carrier, set) = (carrier(v.plan, place)?, set as Set);
    let keyed = keyed(&carrier.0[carrier.1], covers, set);
    let (Spot { class, at, count, step }, round) =
        (Spot::of(v.plan, &carrier, lane, set), v.plan.steps[place].round);
    let (rid, view) = (*v.rid, v.views[round - 1]);
    if keyed { Some(spot::Spot { rid, set, class, round, view, first: at, count, step }) } else { None }
}
