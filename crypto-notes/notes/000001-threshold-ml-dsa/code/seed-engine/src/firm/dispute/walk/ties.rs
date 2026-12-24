//! Step 5: the gap of the ties.
use super::*;

/// The weights of a sum place, and its reply under them.
fn weighed_reply<T: Whole>(v: View, cache: &mut Cache, one: Summed) -> Option<(Vec<T>, T)> {
    let weights = folds::tie_weights::<T>(cache.link(v)?, one.tie.0, 0, v.plan.count(one.mu));
    let shown = v.store.public(v.plan.steps[one.place.0].public?);
    let constant = T::lanes(Base::of(&v.plan.terms, T::RING), shown, weights.len(), 0, &weights);
    Some((weights, constant))
}

/// The weights of all sum places. Their replies under them join the constants.
fn sum_weights<T: Whole>(
    v: View,
    cache: &mut Cache,
    sums: &[Summed],
    constants: &mut Vec<T>,
) -> Option<Vec<Vec<T>>> {
    let mut out = Vec::new();
    for i in 0..sums.len() {
        let (weights, constant) = weighed_reply(v, cache, sums[i])?;
        out.push(weights);
        constants.push(constant);
    }
    Some(out)
}

/// The sum places of the ring.
fn sums_in(plan: &Plan, ring: Ring) -> &[Summed] {
    if ring == Ring::F { summed(plan) } else { Default::default() }
}

fn read_wholes<T: Whole>(count: usize, r: &mut Reader, answer: &[u8]) -> Vec<Value<T>> {
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(Value::whole(r.whole::<T>(answer)));
    }
    out
}

/// The parts of the gap by slot that the claimed sums give.
fn gap_of<T: Whole>(parts: &[(usize, usize)], constants: &[T], own: &[Value<T>], slots: usize) -> Vec<T> {
    let mut left = vec![T::default(); slots];
    for k in 0..own.len() {
        let with = own[k].whole.plus(&constants[k]);
        if k < parts.len() {
            left[parts[k].1] = left[parts[k].1].plus(&with);
        } else {
            left[0] = left[0].minus(&with);
        }
    }
    left
}

fn same_gap<T: Whole>(left: &[T], gap: &[Vec<T>], j: usize) -> bool {
    let mut good = true;
    for s in 0..gap.len() {
        good &= left[s].same(&gap[s][j]);
    }
    good
}

fn holders(plan: &Plan) -> usize {
    plan.terms.n
}

/// Reads the weighted pads of holder me with each other one among all that shares a sum place with it.
fn read_pads<T: Whole>(
    plan: &Plan,
    all: &[usize],
    me: usize,
    r: &mut Reader,
    answer: &[u8],
) -> Vec<Option<T>> {
    let mut out = vec![None; holders(plan)];
    for l in 0..all.len() {
        if all[l] != me && !shared(plan, 1 << me | 1 << all[l]).0.is_empty() {
            out[all[l]] = Some(r.whole::<T>(answer));
        }
    }
    out
}

/// The claims of both members on their pads, if they differ.
fn differ<T: Whole>(a: Option<T>, b: Option<T>) -> Option<Vec<T>> {
    if let (Some(a), Some(b)) = (a, b)
        && !a.same(&b)
    {
        return Some(vec![a, b]);
    }
    None
}

/// The first pair whose members differ, with their claims.
fn split_pair<T: Whole>(pads: &[Vec<Option<T>>]) -> Option<(Set, Vec<T>)> {
    let n = pads.len();
    for k in 0..n * n {
        let (a, b) = (k / n, k % n);
        if let (Some(claims), true) = (differ(pads[a][b], pads[b][a]), a < b) {
            return Some((1 << a | 1 << b, claims));
        }
    }
    None
}

fn add_to<T: Whole>(points: &mut [T], constant: &T) {
    for j in 0..points.len() {
        points[j] = points[j].plus(constant);
    }
}

/// The claims on sum number k, with its constant if it has one among these.
fn with_constant<T: Whole>(claims: &Claims<T>, k: usize, constants: &[T]) -> Vec<T> {
    let mut points = column(claims, k);
    if k < constants.len() {
        add_to(&mut points, &constants[k]);
    }
    points
}

/// The message of holder me with rank j at a sum place.
fn sent_sum(d: Desk, place: usize, me: usize, j: usize) -> Option<Data> {
    let (step, (loads, at, _)) = (&d.v.plan.steps[place], carrier(d.v.plan, place)?);
    let from = d.v.plan.load_at(&loads, at, me);
    Data::decode(step.ring, step.count, &d.log[step.round][j][from..from + loads[at].bytes]).ok()
}

/// Takes the weighted message of a sender at a sum place off its sum, and its weighted claim on mu.
fn less_sent<T: Whole>(
    d: Desk,
    place: usize,
    (me, j): (usize, usize),
    weights: &[T],
    mu: &T,
    own: T,
) -> Option<T> {
    let (base, step) = (Base::of(&d.v.plan.terms, T::RING), &d.v.plan.steps[place]);
    if (step.senders >> me) & 1 == 0 {
        return Some(own);
    }
    let sent = sent_sum(d, place, me, j)?;
    let mask = T::small(base, base.weight(step.senders, me, [0; 8])).times(mu);
    Some(own.minus(&T::lanes(base, &sent, step.count, 0, weights)).minus(&mask))
}

/// Adds a pad toward a higher number, and else subtracts it.
fn with_pad<T: Whole>(own: T, pad: Option<T>, up: bool) -> T {
    match pad {
        Some(pad) if up => own.plus(&pad),
        Some(pad) => own.minus(&pad),
        None => own,
    }
}

/// The holders whose sums do not vanish after their pads.
fn off<T: Whole>(own: &mut [T], pads: &[Vec<Option<T>>]) -> Set {
    let (n, mut bad) = (own.len(), 0);
    for k in 0..n * n {
        own[k / n] = with_pad(own[k / n], pads[k / n][k % n], k / n < k % n);
    }
    for p in 0..n {
        bad |= (!own[p].is_zero() as Set) << p;
    }
    bad
}

/// What the answers on ties hold: the claims on the sums by rank, the pads by number, and the parties that are off.
type Told<T> = (Vec<Vec<Value<T>>>, Vec<Vec<Option<T>>>, Set);

impl<T: Whole> Walk<T> {
    /// The constants of the parts of the gap.
    fn constants<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        parts: &[(usize, usize)],
    ) -> Option<Vec<T>> {
        let mut out = Vec::new();
        for k in 0..parts.len() {
            out.push(self.constant(v, cache, outer, [GAP, parts[k].0, parts[k].1])?);
        }
        Some(out)
    }

    fn constant<O: Outer>(&mut self, v: View, cache: &mut Cache, outer: &O, of: [usize; 3]) -> Option<T> {
        Some(self.public.sum(v, cache, outer, of)?.constant)
    }

    fn read_ties(
        &self,
        plan: &Plan,
        (parts, constants): (&[(usize, usize)], &[T]),
        gap: &[Vec<T>],
        answers: &Answers,
    ) -> Told<T> {
        let n = holders(plan);
        let (mut claims, mut pads, mut bad) = (Vec::new(), vec![vec![None; n]; n], 0);
        let others = if T::RING == Ring::F { self.all.len() } else { 0 };
        for j in 0..self.all.len() {
            let (me, mut r, answer) = (self.all[j], Reader::new(), bytes(&answers[j]));
            let own = read_wholes(constants.len(), &mut r, answer);
            pads[me] = read_pads(plan, &self.all[..others], me, &mut r, answer);
            let good = r.ends(answer) & same_gap(&gap_of(parts, constants, &own, gap.len()), gap, j);
            bad |= (!good as Set) << me;
            claims.push(own);
        }
        (claims, pads, bad)
    }

    /// The first of count sums whose claims do not fit.
    fn unfit_sum(&self, claims: &Claims<T>, count: usize) -> Option<usize> {
        for k in 0..count {
            if !self.curve.fits(&column(claims, k)) {
                return Some(k);
            }
        }
        None
    }

    /// Cuts the lanes of a pair whose members differ.
    fn cut_pair(&mut self, plan: &Plan, pair: Set, two: Vec<T>) -> Next {
        let (places, before) = shared(plan, pair);
        self.put(pair, PAIR, [pair as usize, 0, before[places.len()], 0, 0], Wait::Sum(two))
    }

    /// The sums of the gap at their slots, by owner.
    fn owned(&self, n: usize, parts: &[(usize, usize)], constants: &[T], claims: &Claims<T>) -> Vec<T> {
        let mut own = vec![T::default(); n];
        for k in 0..parts.len() {
            let value = self.curve.value(&column(claims, k), parts[k].1).plus(&constants[k]);
            own[parts[k].0] = own[parts[k].0].plus(&value);
        }
        own
    }

    /// Takes the messages at all sum places off. The claims on mu start at first. False if one cannot be read.
    fn less_sums(
        &self,
        d: Desk,
        (sums, weights): (&[Summed], &[Vec<T>]),
        (claims, first): (&Claims<T>, usize),
        own: &mut [T],
    ) -> bool {
        for k in 0..sums.len() * self.all.len() {
            let (i, j) = (k / self.all.len(), k % self.all.len());
            let (me, mu) = (self.all[j], &claims[j][first + i].whole);
            let Some(x) = less_sent(d, sums[i].place.0, (me, j), &weights[i], mu, own[me]) else {
                return false;
            };
            own[me] = x;
        }
        true
    }

    pub(super) fn ties<O: Outer>(
        &mut self,
        d: Desk,
        cache: &mut Cache,
        outer: &O,
        gap: &[Vec<T>],
        answers: &Answers,
    ) -> Result<Next, Next> {
        let (v, parts, sums) = (d.v, gaps::<T>(d.v.plan), sums_in(d.v.plan, T::RING));
        let mut constants = self.constants(v, cache, outer, &parts).ok_or(STUCK)?;
        let weights = sum_weights(v, cache, sums, &mut constants).ok_or(STUCK)?;
        let (claims, pads, bad) = self.read_ties(v.plan, (&parts, &constants), gap, answers);
        named(bad)?;
        if let Some(k) = self.unfit_sum(&claims, constants.len()) {
            let points = with_constant(&claims, k, &constants[..parts.len()]);
            return Ok(self.cut(v, cache, outer, answer::tie_sum(&parts, k), &points));
        }
        if let Some((pair, two)) = split_pair(&pads) {
            return Ok(self.cut_pair(v.plan, pair, two));
        }
        let mut own = self.owned(v.plan.terms.n, &parts, &constants, &claims);
        if !self.less_sums(d, (sums, &weights), (&claims, parts.len()), &mut own) {
            return Err(STUCK);
        }
        named(off(&mut own, &pads))?;
        Err(STUCK)
    }
}
