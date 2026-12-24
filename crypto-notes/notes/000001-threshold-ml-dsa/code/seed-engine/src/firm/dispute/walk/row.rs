//! Step 3 at one row.
use super::*;

/// The term that a party's claims give on a row, under its factors by slot.
fn row_term<T: Whole>(v: View, (line, lane): (&Line, usize), r: &Reads, c: &[Value<T>], factors: &[T]) -> T {
    let (base, slot) = (Base::of(&v.plan.terms, T::RING), line.slot.unwrap_or(0));
    let (mut row, mut sum) = (rows::parts(&v.plan.terms, line, r, c), T::default());
    if let Some(p) = line.public {
        row[slot] = row[slot].minus(base, &Value::of(base, line.ring, v.store.public(p), line.count, lane));
    }
    for s in 0..row.len() {
        sum = sum.plus(&factors[s].times(&row[s].whole));
    }
    sum
}

/// The forms less masks of all parties, by slot.
fn forms<T: Whole>(
    v: View,
    cache: &Cache,
    at: (usize, usize),
    r: &Reads,
    claims: &Claims<T>,
) -> Vec<Vec<Value<T>>> {
    let mut out = Vec::new();
    for j in 0..claims.len() {
        out.push(answer::term((v, cache), at, r, &claims[j]));
    }
    out
}

fn owners(plan: &Plan) -> &[(usize, usize)] {
    if let Some(firm) = &plan.firm { &firm.owners } else { Default::default() }
}

/// The owner of a line, as a set, or none.
fn owner(plan: &Plan, line: usize) -> Set {
    let all = owners(plan);
    for k in 0..all.len() {
        if all[k].0 == line {
            return 1 << all[k].1;
        }
    }
    0
}

/// The sum over the slots of the weight of holder j times its part.
fn over_slots<T: Whole>(terms: &Terms, panel: Set, j: usize, parts: &[Value<T>]) -> Value<T> {
    let (base, mut sum) = (Base::of(terms, T::RING), Value::<T>::default());
    for s in 0..parts.len() {
        let weight = base.weight(panel, j, base.slot(terms, s));
        sum.small = base.add(sum.small, base.mul(weight, parts[s].small));
        sum.whole = sum.whole.plus(&T::small(base, weight).times(&parts[s].whole));
    }
    sum
}

/// What holder j gives at a place before pads or covers: its part in a bundle, or else its term.
fn sent<T: Whole>(terms: &Terms, step: &Step, j: usize, slot: usize, parts: &[Value<T>]) -> Value<T> {
    if step.packed.is_some() {
        return parts[slot];
    }
    let (base, sum) = (Base::of(terms, T::RING), over_slots(terms, step.senders, j, parts));
    if matches!(step.ring, Ring::Bit | Ring::Z(_)) {
        Value::small(base, pt(base.coordinate(sum.small, 0, bits(step.ring)) as u32))
    } else {
        sum
    }
}

impl<T: Whole> Walk<T> {
    /// The factor of the row that was asked for.
    fn factor(&self, line: &Line) -> T {
        let [_, lane, i, ..] = self.ask.n;
        rows::factor(line, &self.public.rows.weights[self.public.rows.starts[i]..], lane)
    }

    /// The parties whose claims do not give their earlier terms.
    fn false_terms(&self, v: View, row: (&Line, usize), r: &Reads, claims: &Claims<T>, before: &[T]) -> Set {
        let (factor, mut bad) = (self.factor(row.0), 0);
        for j in 0..claims.len() {
            let term = row_term(v, row, r, &claims[j], &self.factors[j]).times(&factor);
            bad |= (!term.same(&before[j]) as Set) << self.all[j];
        }
        bad
    }

    /// The parties whose forms are not their earlier parts.
    fn false_parts(&self, base: Base, line: &Line, forms: &Claims<T>, parts: &[Pt]) -> Set {
        let (slot, mut bad) = (line.slot.unwrap_or(0), 0);
        for j in 0..forms.len() {
            bad |= (!agree(base, forms[j][slot].small, parts[j], bits(line.ring)) as Set) << self.all[j];
        }
        bad
    }

    /// The first lane of a row whose claims do not fit.
    fn unfit_lane(&self, plan: &Plan, r: &Reads, claims: &Claims<T>) -> Option<usize> {
        for k in 0..r.lanes.len() {
            if !self.fit(plan, Some(r.lanes[k].0), &column(claims, k)) {
                return Some(k);
            }
        }
        None
    }

    fn all_sent(&self, terms: &Terms, step: &Step, slot: usize, forms: &Claims<T>) -> Vec<Value<T>> {
        let mut out = Vec::new();
        for j in 0..forms.len() {
            out.push(sent(terms, step, self.all[j], slot, &forms[j]));
        }
        out
    }

    /// Goes on at the place of the row.
    fn after_row(&mut self, plan: &Plan, place: Option<usize>, forms: &Claims<T>) -> Next {
        let (Some(place), [at, lane, ..]) = (place, self.ask.n) else { return STUCK };
        let sent = self.all_sent(&plan.terms, &plan.steps[place], plan.lines[at].slot.unwrap_or(0), forms);
        self.pads(plan, place, lane, sent)
    }

    /// The answers on a row, which gives earlier terms, or else earlier parts of an element of a bundle.
    pub(super) fn row<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        (before, parts, term): (&[T], &[Pt], bool),
        answers: &Answers,
    ) -> Result<Next, Next> {
        let ([at, lane, ..], plan, base) = (self.ask.n, v.plan, Base::of(&v.plan.terms, T::RING));
        let line = &plan.lines[at];
        let r = rows::reads(plan, line, lane);
        let claims = self.read(base, answers, &vec![line.ring.whole(); r.lanes.len()])?;
        let forms = forms(v, cache, (at, lane), &r, &claims);
        named(if term {
            self.false_terms(v, (line, lane), &r, &claims, before)
        } else {
            self.false_parts(base, line, &forms, parts)
        })?;
        if let Some(k) = self.unfit_lane(plan, &r, &claims) {
            return Ok(self.descend(v, cache, outer, Read::Lane(r.lanes[k].0, r.lanes[k].1), (&claims, k)));
        }
        named(owner(plan, at))?;
        Ok(if term { self.after_row(plan, cache.places[at], &forms) } else { STUCK })
    }
}
