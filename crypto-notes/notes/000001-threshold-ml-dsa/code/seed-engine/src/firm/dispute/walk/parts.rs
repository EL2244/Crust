//! Cuts of sums, of rows and of the pads of a pair.
use super::*;

/// How the answers to a cut are read: which values are whole, their factors, and the lanes of a last cut of a sum.
struct Form<T> {
    whole: Vec<bool>,
    factors: Vec<T>,
    reads: Vec<Read>,
}

fn is_whole(plan: &Plan, read: Read) -> bool {
    matches!(read, Read::Lane(w, _) if plan.nodes[w.0].ring.whole())
}

/// The form for the terms from..to of a sum.
fn lanes<T: Whole>(plan: &Plan, sum: &Sum<T>, from: usize, to: usize) -> Form<T> {
    let mut out = Form { whole: Vec::new(), factors: Vec::new(), reads: Vec::new() };
    for i in from..to {
        let (read, factor) = sum.term(i);
        out.whole.push(is_whole(plan, read));
        out.factors.push(factor);
        out.reads.push(read);
    }
    out
}

/// The range that a question cuts.
fn range(ask: &Ask) -> (usize, usize) {
    match ask.kind {
        ROWS => (ask.n[0], ask.n[1]),
        PAIR => (ask.n[1], ask.n[2]),
        _ => (ask.n[3], ask.n[4]),
    }
}

fn weighed<T: Whole>(factors: &[T], c: &[Value<T>]) -> T {
    let mut sum = T::default();
    for k in 0..c.len() {
        sum = sum.plus(&factors[k].times(&c[k].whole));
    }
    sum
}

/// The parties whose parts do not sum to their earlier claims.
fn false_sums<T: Whole>(asked: Set, factors: &[T], claims: &Claims<T>, before: &[T]) -> Set {
    let (list, mut bad) = (members(asked), 0);
    for j in 0..claims.len() {
        bad |= (!weighed(factors, &claims[j]).same(&before[j]) as Set) << list[j];
    }
    bad
}

/// The first of count parts whose terms do not cancel.
fn open_part<T: Whole>(claims: &Claims<T>, count: usize) -> Option<usize> {
    for k in 0..count {
        if !total(&column(claims, k)).is_zero() {
            return Some(k);
        }
    }
    None
}

/// The first of count parts on which two members differ.
fn split_part<T: Whole>(claims: &Claims<T>, count: usize) -> Option<usize> {
    for k in 0..count {
        if !claims[0][k].whole.same(&claims[1][k].whole) {
            return Some(k);
        }
    }
    None
}

/// The wire of term k of a last cut, if it is a lane.
fn wire_of(reads: &[Read], k: usize) -> Option<Wire> {
    if let Some(Read::Lane(w, _)) = reads.get(k) { Some(*w) } else { None }
}

/// A residue in the form of a spot.
fn residue(x: Pt) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_values(&mut out, &[x[0] as u32], 23);
    out
}

/// The sum place and the lane of number i among the lanes that a pair shares.
fn shared_lane(plan: &Plan, pair: Set, i: usize) -> (usize, usize) {
    let ((places, starts), mut k) = (shared(plan, pair), 0);
    while starts[k + 1] <= i {
        k += 1;
    }
    (summed(plan)[places[k]].place.0, i - starts[k])
}

impl<T: Whole> Walk<T> {
    fn form<O: Outer>(&mut self, v: View, cache: &mut Cache, outer: &O, count: usize) -> Option<Form<T>> {
        let ((from, to), kind, n) = (range(&self.ask), self.ask.kind, self.ask.n);
        if (to - from > PARTS) | (kind == ROWS) {
            return Some(Form {
                whole: vec![true; count],
                factors: vec![T::node(1); count],
                reads: Vec::new(),
            });
        }
        if kind == PAIR {
            let factors = answer::pair_weights(v, cache, n[0] as Set, from, to)?;
            return Some(Form { whole: vec![false; count], factors, reads: Vec::new() });
        }
        Some(lanes(v.plan, self.public.sum(v, cache, outer, [n[0], n[1], n[2]])?, from, to))
    }

    /// The first of count parts whose claims do not fit.
    fn unfit_part(&self, plan: &Plan, reads: &[Read], claims: &Claims<T>, count: usize) -> Option<usize> {
        for k in 0..count {
            if !self.fit(plan, wire_of(reads, k), &column(claims, k)) {
                return Some(k);
            }
        }
        None
    }

    fn after_cut<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        (ends, reads): (&[usize], &[Read]),
        claims: &Claims<T>,
    ) -> Next {
        let Some(k) = self.unfit_part(v.plan, reads, claims, ends.len() - 1) else { return STUCK };
        if !reads.is_empty() {
            return self.descend(v, cache, outer, reads[k], (claims, k));
        }
        let n = self.ask.n;
        self.put(self.asked, CUT, [n[0], n[1], n[2], ends[k], ends[k + 1]], Wait::Sum(column(claims, k)))
    }

    fn after_rows(&mut self, ends: &[usize], claims: &Claims<T>) -> Next {
        let Some(k) = open_part(claims, ends.len() - 1) else { return STUCK };
        self.rows(ends[k], ends[k + 1], column(claims, k))
    }

    fn after_pair(&mut self, v: View, ends: &[usize], claims: &Claims<T>) -> Next {
        let Some(k) = split_part(claims, ends.len() - 1) else { return STUCK };
        let [pair, from, to, ..] = self.ask.n;
        if to - from > PARTS {
            let wait = Wait::Sum(column(claims, k));
            return self.put(self.asked, PAIR, [pair, ends[k], ends[k + 1], 0, 0], wait);
        }
        let (place, lane) = shared_lane(v.plan, pair as Set, from + k);
        let values = (residue(claims[0][k].small), residue(claims[1][k].small));
        self.quarrel(v, [place, lane, pair], self.asked, values)
    }

    /// The answers to a cut of a sum, of rows or of the pads of a pair.
    pub(super) fn parts<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        before: &[T],
        answers: &Answers,
    ) -> Result<Next, Next> {
        let (from, to) = range(&self.ask);
        let ends = cuts(from, to);
        let form = self.form(v, cache, outer, ends.len() - 1).ok_or(STUCK)?;
        let claims = self.read(Base::of(&v.plan.terms, T::RING), answers, &form.whole)?;
        named(false_sums(self.asked, &form.factors, &claims, before))?;
        match self.ask.kind {
            ROWS => Ok(self.after_rows(&ends, &claims)),
            PAIR => Ok(self.after_pair(v, &ends, &claims)),
            _ => Ok(self.after_cut(v, cache, outer, (&ends, &form.reads), &claims)),
        }
    }
}
