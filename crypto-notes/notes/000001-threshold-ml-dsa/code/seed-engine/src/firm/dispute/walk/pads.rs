//! Step 4: pads and covers under one lane.
use super::*;

fn indicator(terms: &Terms, base: Base, j: usize, slots: (usize, usize), s: usize) -> Pt {
    if base.class == Class::Wide {
        return vectors::wide_indicator(terms, j, slots, s);
    }
    pt(vectors::indicator(terms, base.class, j, slots, s))
}

fn zeros(terms: &Terms, base: Base, j: usize, slots: (usize, usize), outside: Set) -> Pt {
    if base.class == Class::Wide {
        return vectors::wide_zeros(terms, j as u8 + 1, slots, usize::MAX, outside);
    }
    pt(vectors::zeros(terms, base.class, j, slots, usize::MAX, outside))
}

/// All pairs among these holders.
fn pairs(asked: &[usize]) -> Vec<Set> {
    let mut out = Vec::new();
    for k in 0..asked.len() * asked.len() {
        if k / asked.len() < k % asked.len() {
            out.push(1 << asked[k / asked.len()] | 1 << asked[k % asked.len()]);
        }
    }
    out
}

/// A lane of a place, with the vector that carries it.
struct Under {
    place: usize,
    lane: usize,
    carrier: Carrier,
    /// Its element of the vector, and the places in this element if the vector is a bundle.
    element: usize,
    all: Vec<[usize; 4]>,
    /// The sets with a key there, rising.
    sets: Vec<Set>,
}

impl Under {
    fn new(plan: &Plan, place: usize, lane: usize, asked: &[usize]) -> Option<Under> {
        let carrier = carrier(plan, place)?;
        let (bundle, count) = (packed(&carrier.0[carrier.1]), carrier.0[carrier.1].ask.count);
        let element = if bundle { (carrier.2 + lane) % count } else { lane };
        let all = entries(plan, &carrier.0[carrier.1], element);
        let mut sets = if bundle { crew::covers(&plan.terms, plan.parties.preparers) } else { pairs(asked) };
        sets.sort_unstable();
        Some(Under { place, lane, carrier, element, all, sets })
    }

    fn load(&self) -> &Load {
        &self.carrier.0[self.carrier.1]
    }

    fn count(&self) -> usize {
        self.all.len()
    }

    fn keys(&self) -> usize {
        self.sets.len()
    }

    /// The entry of the lane itself.
    fn mine(&self) -> [usize; 4] {
        let mut out = [0; 4];
        for k in 0..self.all.len() {
            if self.all[k][2] == self.place && self.all[k][3] == self.lane {
                out = self.all[k];
            }
        }
        out
    }
}

/// A claim on a key: the holder, its rank among those asked, and the bytes from..to of its answer.
#[derive(Clone, Copy)]
struct Said {
    by: usize,
    rank: usize,
    from: usize,
    to: usize,
}

fn said(answers: &Answers, x: Said) -> &[u8] {
    &bytes(&answers[x.rank])[x.from..x.to]
}

/// The first claim on each key, and a second one that differs.
struct Heard {
    first: Vec<Option<Said>>,
    other: Option<(usize, Said, Said)>,
}

impl Heard {
    fn note(&mut self, answers: &Answers, k: usize, x: Said) {
        let first = self.first[k];
        match first {
            None => self.first[k] = Some(x),
            Some(one) if said(answers, one) != said(answers, x) => self.other = Some((k, one, x)),
            _ => {}
        }
    }
}

/// The weight of the value of a key in the message of holder me.
fn key_weight(plan: &Plan, base: Base, load: &Load, me: usize, set: Set) -> Pt {
    if packed(load) {
        zeros(&plan.terms, base, me, load.ask.slots, plan.parties.preparers & !set)
    } else if set & ((1 << me) - 1) != 0 {
        base.sub([0; 8], pt(1))
    } else {
        pt(1)
    }
}

/// The place of len bytes from at on in an answer, or of none after a fault.
fn place_of(good: bool, (by, rank): (usize, usize), at: usize, len: usize) -> Said {
    if good { Said { by, rank, from: at, to: at + len } } else { Said { by, rank, from: 0, to: 0 } }
}

/// Reads the value of key number k from place at on, if holder me has it, adds it to the sum under its weight, and
/// notes it. Gives the next place.
fn add_key<T: Whole>(
    (plan, under, base): (&Plan, &Under, Base),
    (me, rank): (usize, usize),
    (answers, k, at): (&Answers, usize, usize),
    r: &mut Reader,
    sum: &mut Value<T>,
    heard: &mut Heard,
) -> usize {
    let (set, load) = (under.sets[k], under.load());
    if (set >> me) & 1 == 0 {
        return at;
    }
    let spot = Spot::of(plan, &under.carrier, under.lane, set);
    let value = spot.take::<T>(base, load.ring, r, bytes(&answers[rank]));
    let weight = key_weight(plan, base, load, me, set);
    sum.small = base.add(sum.small, base.mul(weight, value.small));
    sum.whole = sum.whole.plus(&T::small(base, weight).times(&value.whole));
    heard.note(answers, k, place_of(r.good, (me, rank), at, spot.bytes()));
    at + spot.bytes()
}

/// The same for all keys.
fn add_keys<T: Whole>(
    (plan, under, base): (&Plan, &Under, Base),
    by: (usize, usize),
    answers: &Answers,
    r: &mut Reader,
    sum: &mut Value<T>,
    heard: &mut Heard,
) {
    let mut at = under.count() * base.bytes();
    for k in 0..under.keys() {
        at = add_key((plan, under, base), by, (answers, k, at), r, sum, heard);
    }
}

fn smalls(base: Base, count: usize, r: &mut Reader, answer: &[u8]) -> Vec<Pt> {
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(r.small(answer, base));
    }
    out
}

/// The bundle of the parts of holder me.
fn bundle(terms: &Terms, base: Base, under: &Under, me: usize, own: &[Pt]) -> Pt {
    let (mut sum, slots) = ([0; 8], under.load().ask.slots);
    for k in 0..own.len() {
        let factor = indicator(terms, base, me, slots, under.all[k][0]);
        sum = base.add(sum, base.mul(base.mul(factor, base.power(under.all[k][1])), own[k]));
    }
    sum
}

/// Whether the part on the lane itself is the earlier one.
fn repeats(base: Base, under: &Under, n: usize, own: &[Pt], before: Pt) -> bool {
    let mut good = true;
    for k in 0..own.len() {
        let other = (under.all[k][2] != under.place) | (under.all[k][3] != under.lane);
        good &= other | agree(base, own[k], before, n);
    }
    good
}

/// The vector that holder me has sent, and its count.
fn message(d: Desk, under: &Under, me: usize, rank: usize) -> Result<(Data, usize), Abort> {
    let (plan, load, step) = (d.v.plan, under.load(), &d.v.plan.steps[under.place]);
    let from = plan.load_at(&under.carrier.0, under.carrier.1, me);
    let message = &d.log[step.round][rank][from..from + load.bytes];
    if packed(load) {
        Ok((vectors::take(&plan.terms, load, message)?, load.ask.count))
    } else {
        Ok((Data::decode(step.ring, step.count, message)?, step.count))
    }
}

fn equal<T: Whole>(base: Base, ring: Ring, a: &Value<T>, b: &Value<T>) -> bool {
    if ring.whole() { a.whole.same(&b.whole) } else { agree(base, a.small, b.small, bits(ring)) }
}

/// The sum before pads or covers: the bundle of the parts, or the earlier term.
fn before<T: Whole>(terms: &Terms, under: &Under, me: usize, own: &[Pt], term: &Value<T>) -> Value<T> {
    if packed(under.load()) {
        Value { small: bundle(terms, Base::of(terms, T::RING), under, me, own), whole: T::default() }
    } else {
        *term
    }
}

/// The parts that holder me claims, and whether its claims give its message.
fn hear<T: Whole>(
    (d, under): (Desk, &Under),
    (me, j): (usize, usize),
    terms: &[Value<T>],
    answers: &Answers,
    heard: &mut Heard,
) -> Result<(Vec<Pt>, bool), Abort> {
    let (plan, base, ring) = (d.v.plan, Base::of(&d.v.plan.terms, T::RING), d.v.plan.steps[under.place].ring);
    let rank = (plan.parties.preparers & ((1 << me) - 1)).count_ones() as usize;
    let (mut r, answer) = (Reader::new(), bytes(&answers[j]));
    let own = smalls(base, under.all.len(), &mut r, answer);
    let mut sum = before(&plan.terms, under, me, &own, &terms[rank]);
    add_keys((plan, under, base), (me, j), answers, &mut r, &mut sum, heard);
    let (sent, count) = message(d, under, me, rank)?;
    let shown = Value::<T>::of(base, ring, &sent, count, under.element);
    let good = repeats(base, under, bits(ring), &own, terms[rank].small) & equal(base, ring, &shown, &sum);
    Ok((own, good & r.ends(answer)))
}

/// The parts of all that were asked.
fn hear_all<T: Whole>(
    (d, under): (Desk, &Under),
    asked: &[usize],
    terms: &[Value<T>],
    answers: &Answers,
    heard: &mut Heard,
) -> Result<Vec<Vec<Pt>>, Next> {
    let (mut parts, mut bad) = (Vec::new(), 0);
    for j in 0..asked.len() {
        let Ok((own, good)) = hear((d, under), (asked[j], j), terms, answers, heard) else {
            return Err(STUCK);
        };
        bad |= (!good as Set) << asked[j];
        parts.push(own);
    }
    named(bad)?;
    Ok(parts)
}

/// What the parts on entry k add to the element, read at a slot.
fn added(
    terms: &Terms,
    base: Base,
    under: &Under,
    panel: Set,
    parts: &[Vec<Pt>],
    (k, slot): (usize, usize),
) -> Pt {
    let (asked, mut sum, slots) = (members(panel), [0; 8], under.load().ask.slots);
    for j in 0..asked.len() {
        let factor = indicator(terms, base, asked[j], slots, under.all[k][0]);
        let weight = base.weight(panel, asked[j], base.slot(terms, slot));
        let part = base.mul(base.power(under.all[k][1]), parts[j][k]);
        sum = base.add(sum, base.mul(base.mul(weight, factor), part));
    }
    sum
}

/// The first other entry whose parts add to the coordinate of the lane.
fn spill(terms: &Terms, base: Base, under: &Under, panel: Set, parts: &[Vec<Pt>], n: usize) -> Option<usize> {
    let mine = under.mine();
    for k in 0..under.count() {
        let sum = added(terms, base, under, panel, parts, (k, mine[0]));
        if under.all[k] != mine && base.coordinate(sum, mine[1], n) != 0 {
            return Some(k);
        }
    }
    None
}

fn parts_on(parts: &[Vec<Pt>], k: usize) -> Vec<Pt> {
    let mut out = Vec::new();
    for j in 0..parts.len() {
        out.push(parts[j][k]);
    }
    out
}

impl<T: Whole> Walk<T> {
    /// Goes on with two members that differ on a key.
    fn differ(
        &mut self,
        v: View,
        under: &Under,
        other: Option<(usize, Said, Said)>,
        answers: &Answers,
    ) -> Next {
        let Some((k, a, b)) = other else { return STUCK };
        let values = (said(answers, a).to_vec(), said(answers, b).to_vec());
        self.quarrel(v, [under.place, under.lane, under.sets[k] as usize], 1 << a.by | 1 << b.by, values)
    }

    pub(super) fn padded(
        &mut self,
        d: Desk,
        cache: &Cache,
        terms: &[Value<T>],
        answers: &Answers,
    ) -> Result<Next, Next> {
        let ([place, lane, ..], plan, asked) = (self.ask.n, d.v.plan, members(self.asked));
        let under = Under::new(plan, place, lane, &asked).ok_or(STUCK)?;
        let mut heard = Heard { first: vec![None; under.sets.len()], other: None };
        let parts = hear_all((d, &under), &asked, terms, answers, &mut heard)?;
        let (base, n) = (Base::of(&plan.terms, T::RING), bits(plan.steps[place].ring));
        if let Some(k) = spill(&plan.terms, base, &under, self.asked, &parts, n) {
            let line = cache.lines[under.all[k][2]].ok_or(STUCK)?;
            let wait = Wait::Part(parts_on(&parts, k));
            // A packed place has all preparers as senders, so all were asked.
            return Ok(self.put(self.asked, ROW, [line, under.all[k][3], 0, 0, 0], wait));
        }
        Ok(self.differ(d.v, &under, heard.other, answers))
    }
}
