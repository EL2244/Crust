//! Step 2: the levels.
use super::*;

fn less_if<T: Whole>(x: T, y: &T, wanted: bool) -> T {
    if wanted { x.minus(y) } else { x }
}

/// One level, on Z by slot and the sum at nodes below b. It gives the next sum. c alternates mask and term.
fn level<T: Whole>(far: &[T], b: usize, replies: &[T], c: &[Value<T>], z: &mut [T], mut claim: T) -> T {
    let (mut kept, mut terms) = (T::default(), T::default());
    for m in 0..2 * b - 2 {
        let (wire, term) = (c[2 * m].whole.plus(&replies[m]), c[2 * m + 1].whole);
        z[0] = less_if(z[0], &wire, m + 1 < b);
        claim = less_if(claim, &term, m + 1 < b);
        kept = kept.plus(&far[m + 1].times(&wire));
        terms = terms.plus(&far[m + 1].times(&term));
    }
    for s in 0..z.len() {
        z[s] = z[s].times(&far[0]);
    }
    z[0] = z[0].plus(&kept);
    claim.times(&far[0]).plus(&terms)
}

fn wholes<T: Whole>(c: &[Value<T>]) -> Vec<T> {
    let mut out = Vec::new();
    for i in 0..c.len() {
        out.push(c[i].whole);
    }
    out
}

/// The claims on the masks and terms of all levels.
fn nodes(plan: &Plan, test: &Test) -> usize {
    let mut count = 0;
    for l in 0..test.levels.len() {
        count += 2 * plan.steps[test.levels[l].0].count;
    }
    count
}

/// The claim less the weighted products X Y of party j.
fn less_products<T: Whole>(
    lasts: &[Last],
    factors: &[T],
    (left, j): (&[Vec<T>], usize),
    y: &[Value<T>],
    mut claim: T,
) -> T {
    for i in 0..lasts.len() {
        claim = claim.minus(&factors[lasts[i].slot].times(&left[i][j]).times(&y[i].whole));
    }
    claim
}

/// Takes x Y off Z in each slot with a place of Open.
fn less_opened<T: Whole>(plan: &Plan, store: &Store, lasts: &[Last], y: &[Value<T>], z: &mut [T]) {
    for i in 0..lasts.len() {
        let s = lasts[i].slot;
        z[s] = z[s].minus(&opened::<T>(plan, store, &lasts[i]).times(&y[i].whole));
    }
}

/// Whether the parts of party j follow from these values.
fn cancel<T: Whole>(test: &Test, z: &[T], parts: &[Vec<T>], j: usize) -> bool {
    let mut good = true;
    for s in 0..z.len() {
        good &= test.rows[s].is_none() || z[s].plus(&parts[s][j]).is_zero();
    }
    good
}

/// Sum number k among all X, Y and Z, with its claims.
fn side<T: Whole>(test: &Test, left: &[Vec<T>], claims: &Claims<T>, k: usize) -> ([usize; 3], Vec<T>) {
    let first = test.lasts.len();
    if k < first {
        ([LEFT, test.lasts[k].slot, 0], left[k].clone())
    } else if k < 2 * first {
        ([RIGHT, test.lasts[k - first].slot, 0], column(claims, k - first))
    } else {
        ([Z, k - 2 * first, 0], column(claims, k - first))
    }
}

/// A node at which the search goes on.
#[derive(Clone, Copy)]
struct Node {
    place: usize,
    m: usize,
    /// The place of its mask in the claims, and this mask if its claims do not fit.
    at: usize,
    mask: Option<Wire>,
}

impl<T: Whole> Walk<T> {
    /// All levels, on the claims of one party from the first mask on.
    fn fold(&self, v: View, test: &Test, c: &[Value<T>], z: &mut [T], mut claim: T) -> T {
        let mut at = 0;
        for l in 0..test.levels.len() {
            let (b, replies) = (test.blocks[l], reply::<T>(v.plan, v.store, test.levels[l].0));
            claim = level(&self.public.far[l], b, replies, &c[at..], z, claim);
            at += 4 * b - 4;
        }
        claim
    }

    /// Whether the claims of party j keep the identities of the levels.
    fn keeps(&self, v: View, (test, left, parts): Earlier<T>, j: usize, c: &[Value<T>]) -> bool {
        let (first, slots) = (test.lasts.len(), v.plan.terms.slots);
        let mut z = wholes(&c[first..first + slots]);
        let mut claim = c[first + slots].whole.plus(&T::dot(&self.factors[j], &z));
        claim = self.fold(v, test, &c[first + slots + 1..], &mut z, claim);
        claim = less_products(&test.lasts, &self.factors[j], (left, j), c, claim);
        less_opened(v.plan, v.store, &test.lasts, c, &mut z);
        let good = claim.is_zero() | crate::rule::off(v.without, crate::firm::rule::ONE_PANEL);
        good & cancel(test, &z, parts, j)
    }

    fn false_levels(&self, v: View, earlier: Earlier<T>, claims: &Claims<T>) -> Set {
        let mut bad = 0;
        for j in 0..claims.len() {
            bad |= (!self.keeps(v, earlier, j, &claims[j]) as Set) << self.all[j];
        }
        bad
    }

    /// The first among count sums whose claims do not fit.
    fn unfit_side(&self, test: &Test, left: &[Vec<T>], claims: &Claims<T>, count: usize) -> Option<usize> {
        for k in 0..count {
            if !self.curve.fits(&side(test, left, claims, k).1) {
                return Some(k);
            }
        }
        None
    }

    /// The first place of Open whose reply is not X.
    fn false_open(&self, v: View, lasts: &[Last], left: &[Vec<T>]) -> Option<usize> {
        for i in 0..lasts.len() {
            if !self.curve.value(&left[i], lasts[i].slot).same(&opened(v.plan, v.store, &lasts[i])) {
                return Some(i);
            }
        }
        None
    }

    /// The terms at a place of Open.
    fn open_terms(&self, terms: &Terms, panel: Set, slot: usize, x: &[T]) -> Vec<Value<T>> {
        let (base, mut out) = (Base::of(terms, T::RING), Vec::new());
        for j in 0..self.all.len() {
            let weight = base.weight(panel, self.all[j], base.slot(terms, slot));
            out.push(Value::whole(T::small(base, weight).times(&x[j])));
        }
        out
    }

    /// The first node of a level whose mask does not fit, or whose kept value is not the sum of its terms.
    fn false_in(&self, v: View, place: usize, claims: &Claims<T>, first: usize) -> Option<Node> {
        let (replies, mask) = (reply::<T>(v.plan, v.store, place), v.plan.steps[place].mask);
        for m in 0..replies.len() {
            let at = first + 2 * m;
            let masks = column(claims, at);
            if !self.curve.fits(&masks) & mask.is_some() {
                return Some(Node { place, m, at, mask });
            }
            if !total(&column(claims, at + 1)).same(&self.curve.value(&masks, 0).plus(&replies[m])) {
                return Some(Node { place, m, at, mask: None });
            }
        }
        None
    }

    /// The same among all levels.
    fn false_node(&self, v: View, test: &Test, claims: &Claims<T>, mut at: usize) -> Option<Node> {
        for l in 0..test.levels.len() {
            let found = self.false_in(v, test.levels[l].0, claims, at);
            if found.is_some() {
                return found;
            }
            at += 2 * reply::<T>(v.plan, v.store, test.levels[l].0).len();
        }
        None
    }

    /// The terms at a node, less the weighted masks.
    fn node_terms(&self, claims: &Claims<T>, at: usize) -> Vec<Value<T>> {
        let mut out = Vec::new();
        for j in 0..claims.len() {
            let mask = self.factors[j][0].times(&claims[j][at].whole);
            out.push(Value::whole(claims[j][at + 1].whole.minus(&mask)));
        }
        out
    }

    pub(super) fn levels<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        (test, left, parts): Earlier<T>,
        answers: &Answers,
    ) -> Result<Next, Next> {
        let (plan, first, slots) = (v.plan, test.lasts.len(), v.plan.terms.slots);
        let whole = vec![true; first + slots + 1 + nodes(plan, test)];
        let claims = self.read(Base::of(&plan.terms, T::RING), answers, &whole)?;
        named(self.false_levels(v, (test, left, parts), &claims))?;
        if let Some(k) = self.unfit_side(test, left, &claims, 2 * first + slots) {
            let (of, points) = side(test, left, &claims, k);
            return Ok(self.cut(v, cache, outer, of, &points));
        }
        if let Some(i) = self.false_open(v, &test.lasts, left) {
            let place = test.lasts[i].place.0;
            let terms = self.open_terms(&plan.terms, plan.steps[place].senders, test.lasts[i].slot, &left[i]);
            return Ok(self.pads(plan, place, 0, terms));
        }
        Ok(self.after_levels(v, cache, outer, (test, first + slots), &claims))
    }

    /// Goes on at a node, or else with the terms of all rows, which stand at place at of the claims.
    fn after_levels<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        (test, at): (&Test, usize),
        claims: &Claims<T>,
    ) -> Next {
        let Some(node) = self.false_node(v, test, claims, at + 1) else {
            return self.rows(0, self.public.rows.len(), column(claims, at));
        };
        match node.mask {
            Some(mask) => self.descend(v, cache, outer, Read::Lane(mask, node.m), (claims, node.at)),
            None => self.pads(v.plan, node.place, node.m, self.node_terms(claims, node.at)),
        }
    }
}

/// The test, the claims on X by place of Open, and those on the parts of the sum by slot.
type Earlier<'a, T> = (&'a Test, &'a [Vec<T>], &'a [Vec<T>]);
