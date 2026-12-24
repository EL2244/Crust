//! Step 1: words, terms and blinds.
use super::*;

/// A blind with its tested wire, its slot, its place in the claims, and the place of the part that goes with it.
#[derive(Clone, Copy)]
struct Blind {
    wire: Wire,
    tested: usize,
    slot: usize,
    at: usize,
    part: Option<usize>,
}

/// The tested wires of a test.
fn tested(test: &Test) -> usize {
    test.lasts.len() + !test.rows.is_empty() as usize + !test.gap.is_empty() as usize
}

/// Appends a blind at place at, if there is one, and gives the next place.
fn add_blind(
    out: &mut Vec<Blind>,
    cell: Option<Wire>,
    (tested, slot): (usize, usize),
    parts: bool,
    at: usize,
) -> usize {
    let Some(wire) = cell else { return at };
    let part = if parts { Some(at + 1) } else { None };
    out.push(Blind { wire, tested, slot, at, part });
    at + 1 + parts as usize
}

/// The same for the blinds of one tested wire, slot by slot.
fn add_blinds(
    out: &mut Vec<Blind>,
    list: &[Option<Wire>],
    tested: usize,
    parts: bool,
    mut at: usize,
) -> usize {
    for slot in 0..list.len() {
        at = add_blind(out, list[slot], (tested, slot), parts, at);
    }
    at
}

/// All blinds, and the count of claims.
fn blinds(test: &Test) -> (Vec<Blind>, usize) {
    let (mut out, mut at, lasts) = (Vec::new(), 1 + tested(test), test.lasts.len());
    for i in 0..lasts {
        let (wire, slot) = (test.lasts[i].blind, test.lasts[i].slot);
        out.push(Blind { wire, tested: i, slot, at: at + 1, part: Some(at) });
        at += 2;
    }
    at = add_blinds(&mut out, &test.rows, lasts, !test.levels.is_empty(), at);
    at = add_blinds(&mut out, &test.gap, lasts + !test.rows.is_empty() as usize, true, at);
    (out, at)
}

/// A claimed part of tested wire i, less x at a place of Open.
fn less_x<T: Whole>(v: View, test: &Test, i: usize, part: T) -> T {
    if i < test.lasts.len() { part.minus(&opened(v.plan, v.store, &test.lasts[i])) } else { part }
}

/// The terms that a party's blinds and parts give.
fn terms_of<T: Whole>(v: View, test: &Test, blinds: &[Blind], factors: &[T], c: &[Value<T>]) -> Vec<T> {
    let mut terms = vec![T::default(); tested(test)];
    for k in 0..blinds.len() {
        let b = blinds[k];
        if let Some(part) = b.part {
            let x = less_x(v, test, b.tested, c[part].whole);
            terms[b.tested] = terms[b.tested].plus(&factors[b.slot].times(&c[b.at].whole).times(&x));
        }
    }
    terms
}

/// Whether the first claims sum to the value in these bytes.
fn sums_to<T: Whole>(c: &[Value<T>], entry: &[u8]) -> bool {
    let mut sum = T::default();
    for k in 0..c.len() {
        sum = sum.plus(&c[k].whole);
    }
    matches!(T::take(entry), Some(x) if x.same(&sum))
}

/// Whether the claimed terms are these. With no level the term of the rows is free.
fn same_terms<T: Whole>(test: &Test, terms: &[T], c: &[Value<T>]) -> bool {
    let (mut good, free) = (true, test.levels.is_empty() & !test.rows.is_empty());
    for i in 0..terms.len() {
        good &= (free & (i == 0)) | terms[i].same(&c[1 + i].whole);
    }
    good
}

/// The first tested wire whose terms do not cancel, or the count of all.
fn first_open<T: Whole>(claims: &Claims<T>, tested: usize) -> usize {
    for i in 0..tested {
        if !total(&column(claims, 1 + i)).is_zero() {
            return i;
        }
    }
    tested
}

fn words<T: Whole>(claims: &Claims<T>) -> Vec<Data> {
    let mut out = Vec::new();
    for j in 0..claims.len() {
        out.push(T::wrap(vec![claims[j][0].whole]));
    }
    out
}

/// The claims on X by place of Open.
fn lefts<T: Whole>(test: &Test, blinds: &[Blind], claims: &Claims<T>) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    for k in 0..blinds.len() {
        if let (Some(part), true) = (blinds[k].part, blinds[k].tested < test.lasts.len()) {
            out.push(column(claims, part));
        }
    }
    out
}

/// The claims on the parts of one tested wire by slot, and zeros where there is none.
fn by_slot<T: Whole>(slots: usize, blinds: &[Blind], claims: &Claims<T>, tested: usize) -> Vec<Vec<T>> {
    let mut out = vec![vec![T::default(); claims.len()]; slots];
    for k in 0..blinds.len() {
        if let (Some(part), true) = (blinds[k].part, blinds[k].tested == tested) {
            out[blinds[k].slot] = column(claims, part);
        }
    }
    out
}

/// The factors times the blinds of one tested wire, and zeros where there is none.
fn with_blinds<T: Whole>(blinds: &[Blind], tested: usize, factors: &[T], c: &[Value<T>]) -> Vec<T> {
    let mut with = vec![T::default(); factors.len()];
    for k in 0..blinds.len() {
        let b = blinds[k];
        if b.tested == tested {
            with[b.slot] = factors[b.slot].times(&c[b.at].whole);
        }
    }
    with
}

impl<T: Whole> Walk<T> {
    /// The parties whose word and terms do not give their entry, or whose terms do not follow from their parts.
    fn false_starts(&self, d: Desk, test: &Test, blinds: &[Blind], claims: &Claims<T>) -> Set {
        let (plan, round, mut bad) = (d.v.plan, d.v.plan.rounds(), 0);
        let (from, tail) = (Ring::elements(&plan.rings_of(0)[..self.ask.test]), plan.tails(round).0);
        for j in 0..claims.len() {
            let first = d.log[round][j].len() - tail + from;
            let entry = &d.log[round][j][first..first + T::RING.bytes(1)];
            let terms = terms_of(d.v, test, blinds, &self.factors[j], &claims[j]);
            let good = sums_to(&claims[j][..1 + terms.len()], entry) & same_terms(test, &terms, &claims[j]);
            bad |= (!good as Set) << self.all[j];
        }
        bad
    }

    /// The first blind of a tested wire whose claims do not fit.
    fn unfit_blind(&self, blinds: &[Blind], tested: usize, claims: &Claims<T>) -> Option<Blind> {
        for k in 0..blinds.len() {
            if blinds[k].tested == tested && !self.curve.fits(&column(claims, blinds[k].at)) {
                return Some(blinds[k]);
            }
        }
        None
    }

    /// Takes the blinds of a tested wire into the factors.
    fn blind(&mut self, blinds: &[Blind], tested: usize, claims: &Claims<T>) {
        for j in 0..claims.len() {
            self.factors[j] = with_blinds(blinds, tested, &self.factors[j], &claims[j]);
        }
    }

    pub(super) fn start<O: Outer>(
        &mut self,
        d: Desk,
        cache: &mut Cache,
        outer: &O,
        test: &Test,
        answers: &Answers,
    ) -> Result<Next, Next> {
        let ((blinds, count), tested, terms) = (blinds(test), tested(test), &d.v.plan.terms);
        let claims = self.read(Base::of(terms, T::RING), answers, &vec![true; count])?;
        named(self.false_starts(d, test, &blinds, &claims))?;
        if !total(&column(&claims, 0)).is_zero() {
            return Ok(self.accounts(Basic::Word(T::RING), words(&claims)));
        }
        let chosen = first_open(&claims, tested);
        if let Some(b) = self.unfit_blind(&blinds, chosen, &claims) {
            return Ok(self.descend(d.v, cache, outer, Read::Lane(b.wire, 0), (&claims, b.at)));
        }
        Ok(self.after_start(test, terms.slots, &blinds, chosen, &claims))
    }

    /// Goes on with a tested wire whose blinds fit.
    fn after_start(
        &mut self,
        test: &Test,
        slots: usize,
        blinds: &[Blind],
        chosen: usize,
        claims: &Claims<T>,
    ) -> Next {
        let tested = tested(test);
        if chosen == tested {
            return STUCK;
        }
        if !test.gap.is_empty() & (chosen == tested - 1) {
            let parts = by_slot(slots, blinds, claims, chosen);
            return self.put(self.everyone(), TIES, [0; 5], Wait::Ties(parts));
        }
        // A test with levels has blinds of rows, whose number follows the places of Open.
        if !test.levels.is_empty() {
            let (left, parts) =
                (lefts(test, blinds, claims), by_slot(slots, blinds, claims, test.lasts.len()));
            return self.put(self.everyone(), LEVELS, [0; 5], Wait::Levels(left, parts));
        }
        self.blind(blinds, chosen, claims);
        self.rows(0, self.public.rows.len(), column(claims, 1 + chosen))
    }
}
