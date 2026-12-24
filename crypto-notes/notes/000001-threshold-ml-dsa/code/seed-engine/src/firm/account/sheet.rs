//! The sheet of a statement.
use super::*;

/// The name of the set-up and the number of a holder.
pub(super) fn owner(keys: Option<&Keys>) -> Option<(Digest, usize)> {
    match keys {
        Some(keys) => Some((keys.name, keys.me)),
        None => None,
    }
}

/// The rows of a statement on holder j. new, check, closed, closed_at and word take the keys of j, or none
/// for a shadow. A holder's sheet holds points of secrets, so the holder drops it in the step that makes it.
pub struct Sheet {
    pub(super) terms: Terms,
    pub(super) j: usize,
    pub(super) owner: Option<(Digest, usize)>,
    pub(super) book: Book,
    /// What names its rows, call by call.
    pub(super) named: Vec<u8>,
    pub(super) without: u64,
    #[cfg(feature = "lab")]
    pub(super) lie: Option<usize>,
}

impl Sheet {
    /// A holder's sheet with its keys, or a shadow's with none.
    pub fn new(terms: &Terms, j: usize, keys: Option<&Keys>) -> Sheet {
        Sheet {
            terms: *terms,
            j,
            owner: owner(keys),
            book: Book::default(),
            named: Vec::new(),
            without: 0,
            #[cfg(feature = "lab")]
            lie: None,
        }
    }

    /// Whether it was made with keys of this name and number. A holder has one set of keys under a name.
    pub(super) fn fits(&self, keys: Option<&Keys>) -> bool {
        self.owner == owner(keys)
    }

    /// Leaves rules out. A prover may also change an input (0 to 3 and 5 to 7, by its ring) or fit x to theta (4).
    #[cfg(feature = "lab")]
    pub fn without(mut self, rules: u64, lie: Option<usize>) -> Sheet {
        (self.without, self.lie) = (rules, lie);
        self
    }

    /// The rows of a check that failed: all that j sent at the places under it, in its levels and Open, and its reveal.
    /// For an audit, the places are those of Sheet::closed. The mirror is on the plan as it stood when the run closed,
    /// with all given wires.
    pub fn check<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (names, record): Seen,
        sent: &S,
        check: Check,
    ) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            if !self.fits(keys) || check.0 >= mirror.plan.tallies().len() || names.len() > 255 {
                return Err(Abort::Order);
            }
            let lines = mirror.plan.under(check.0);
            self.name(1, check.0, names, record);
            self.rows(keys, mirror, (names, record), sent, &lines, Some(check.0))
        })
    }

    /// The rows of all that j sent at the places of an attempt that an audit covers.
    pub fn closed<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (names, record): Seen,
        sent: &S,
        attempt: usize,
    ) -> Result<(), Abort> {
        self.closed_at(keys, mirror, (names, record), sent, (attempt, record.done()))
    }

    /// The same for an attempt that closed after round done, where the record may go on.
    pub fn closed_at<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (names, record): Seen,
        sent: &S,
        (attempt, done): (usize, usize),
    ) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            if !self.fits(keys) || done > record.done() || attempt >> 16 != 0 || names.len() > 255 {
                return Err(Abort::Order);
            }
            let lines = mirror.plan.audited(done, attempt);
            self.name(2, attempt | done << 16, names, record);
            self.rows(keys, mirror, (names, record), sent, &lines, None)
        })
    }

    pub(super) fn name(&mut self, kind: u8, number: usize, names: &[Digest], record: &Record) {
        self.named.extend_from_slice(&[kind, names.len() as u8]);
        self.named.extend_from_slice(&(number as u32).to_le_bytes());
        self.named.extend_from_slice(names.as_flattened());
        self.named.extend_from_slice(&record.encode());
    }

    /// The digest of what names its rows.
    pub(super) fn form(&self) -> Digest {
        hash::digest("seed-engine/firm-rows", &[&self.named])
    }

    /// Whether a plan is a firm run on these terms in which j is online.
    pub(super) fn serves(&self, plan: &Plan) -> bool {
        let (j, online) = (self.j, plan.parties.preparers);
        plan.run && plan.is_firm() && plan.terms == self.terms && j < 32 && (online >> j) & 1 == 1
    }

    /// The vectors that have rows, up to round done, and the wires that the rows read.
    pub(super) fn course(
        &self,
        plan: Plan,
        lines: &[usize],
        check: Option<usize>,
        done: usize,
    ) -> Result<(Course, Vec<Wire>), Abort> {
        let mut wanted = Vec::new();
        let under = under(&plan, lines, &mut wanted);
        let (commit, whole) = checked(&plan, check, &mut wanted);
        let last = if done < plan.rounds() { done } else { plan.rounds() };
        if commit > last {
            return Err(Abort::Order);
        }
        let rounds = rounds(&plan, last, (&under, &whole), self.j, &mut wanted);
        let flat = flat(&plan);
        Ok((Course { plan, flat, check, commit, whole, rounds }, wanted))
    }

    pub(super) fn rows<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (names, record): Seen,
        sent: &S,
        lines: &[usize],
        check: Option<usize>,
    ) -> Result<(), Abort> {
        if !sent.closed() || !self.serves(&mirror.plan) {
            return Err(Abort::Order);
        }
        let (course, wanted) = self.course(mirror.plan.clone(), lines, check, record.done())?;
        if !mirror.form(keys, names, &wanted) {
            return Err(Abort::Order);
        }
        let mut left =
            Left { rest: probe::nothing(course.plan.steps.len()), inner: Vec::new(), ends: Vec::new() };
        self.rounds(keys, mirror, (&course, &record.views), sent, &mut left)?;
        let Some(c) = check else { return Ok(()) };
        let opened = record.replies(&course.plan, c)?;
        self.tests((&course.plan, &mirror.store), c, (&record.views, &opened), &mut left)
    }

    pub(super) fn rounds<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (course, views): (&Course, &[Digest]),
        sent: &S,
        left: &mut Left,
    ) -> Result<(), Abort> {
        for r in 1..course.rounds.len() + 1 {
            self.round(keys, mirror, (course, views), sent, left, r)?;
        }
        Ok(())
    }

    pub(super) fn round<S: Sent>(
        &mut self,
        keys: Option<&Keys>,
        mirror: &mut Mirror,
        (course, views): (&Course, &[Digest]),
        sent: &S,
        left: &mut Left,
        r: usize,
    ) -> Result<(), Abort> {
        let (asks, first) = course.plan.asks(r);
        let mut ask = vec![false; asks.len()];
        ask[first..].fill(r == course.commit);
        mark_words(&course.rounds[r - 1], &mut ask);
        let mut words = asked(keys, mirror, views, (r, self.j), (&asks, &ask));
        self.vectors((course, &mirror.store), sent, r, &mut words, left)?;
        self.ends(course, sent, (r, first), &mut words, left)
    }

    pub(super) fn vectors<S: Sent>(
        &mut self,
        (course, store): (&Course, &Store),
        sent: &S,
        r: usize,
        words: &mut [Data],
        left: &mut Left,
    ) -> Result<(), Abort> {
        for k in 0..course.rounds[r - 1].taken.len() {
            self.vector((course, store), sent, (r, course.rounds[r - 1].taken[k]), words, left)?;
        }
        Ok(())
    }

    /// The rows of vector at of round r.
    pub(super) fn vector<S: Sent>(
        &mut self,
        (course, store): (&Course, &Store),
        sent: &S,
        (r, at): (usize, usize),
        words: &mut [Data],
        left: &mut Left,
    ) -> Result<(), Abort> {
        let all = &course.rounds[r - 1].all;
        let mut other = self.other(&course.plan, sent, (r, at), all, words)?;
        let load = &all[at];
        if let Some(place) = whole_at(load) {
            if !course.whole.contains(&Place(place)) {
                return Err(Abort::Order);
            }
            left.rest[place] = other;
            return Ok(());
        }
        if let Ring::Z(_) = load.ring {
            return self.star((&course.plan, store), load, other);
        }
        linear(&course.flat, store, load, self.j, &mut other);
        self.load((&course.plan, store), load, &other, &mut left.inner)
    }

    /// In the round of the commit, the weighted words of the tally at a holder, or minus the reveal in a shadow.
    pub(super) fn ends<S: Sent>(
        &self,
        course: &Course,
        sent: &S,
        (r, first): (usize, usize),
        words: &mut [Data],
        left: &mut Left,
    ) -> Result<(), Abort> {
        let (Some(c), true) = (course.check, r == course.commit) else { return Ok(()) };
        let (plan, j) = (&course.plan, self.j);
        let rings = plan.rings_of(c);
        if self.owner.is_some() {
            end_words(&self.terms, &rings, (plan.parties.preparers, j), words, first, &mut left.ends);
            return Ok(());
        }
        let (next, message) = (plan.loads(r + 1), sent.message(r + 1, j));
        let (from, to) = within(plan, (j, r + 1), &next, next.len(), message.len())?;
        left.ends = tally::elements(&rings, &message[from..to])?;
        negate(&rings, &mut left.ends);
        Ok(())
    }

    /// The rows of the levels, of Open and of the tally in each ring.
    pub(super) fn tests(
        &mut self,
        (plan, store): (&Plan, &Store),
        c: usize,
        (views, opened): (&[Digest], &[Data]),
        left: &mut Left,
    ) -> Result<(), Abort> {
        let mut at = 0;
        for t in 0..plan.tallies()[c].tests.len() {
            at += self.test((plan, store), (c, t), views, &opened[at..], left)?;
        }
        Ok(())
    }

    /// It gives the count of replies that it took.
    pub(super) fn test(
        &mut self,
        (plan, store): (&Plan, &Store),
        (c, t): (usize, usize),
        views: &[Digest],
        opened: &[Data],
        left: &mut Left,
    ) -> Result<usize, Abort> {
        let test = &plan.tallies()[c].tests[t];
        let (these, len) = (left.of(test, t), test.lasts.len());
        self.book.told(Told {
            plan,
            store,
            test,
            check: c,
            j: self.j,
            views,
            opened: &opened[..len],
            shadow: self.owner.is_none(),
            rest: &these,
            without: self.without,
        })?;
        Ok(len)
    }

    /// The weighted word of a vector at a holder, or minus the message in a shadow.
    pub(super) fn other<S: Sent>(
        &self,
        plan: &Plan,
        sent: &S,
        (r, at): (usize, usize),
        all: &[Load],
        words: &mut [Data],
    ) -> Result<Data, Abort> {
        let (load, j) = (&all[at], self.j);
        let lanes = lanes(plan, load);
        if self.owner.is_some() {
            return Ok(worded(&self.terms, load, lanes, j, words));
        }
        let message = sent.message(r, j);
        let (from, to) = within(plan, (j, r), all, at, message.len())?;
        less(&self.terms, load, lanes, &message[from..to])
    }

    /// The weight of j on a place of a vector.
    pub(super) fn factor(&self, load: &Load, slot: usize) -> u32 {
        if let Carry::Packed(_) = load.carry {
            loads::indicator(&self.terms, load.ask.class, self.j, load.ask.slots, slot)
        } else {
            loads::weight(&self.terms, load.ask.class, load.senders, self.j, slot)
        }
    }

    /// The rows of a vector, from their linear parts. inner lists the dots that have inputs.
    pub(super) fn load(
        &mut self,
        (plan, store): (&Plan, &Store),
        load: &Load,
        lin: &Data,
        inner: &mut Vec<(Dot, usize)>,
    ) -> Result<(), Abort> {
        let (steps, count, first) = (places(plan, load), load.ask.count, self.book.p.lin.len());
        all_linear(plan, &steps)?;
        if load.ring == Ring::Bit {
            self.bits(plan, store, load, lin.words());
            return Ok(());
        }
        if load.ring == Ring::Residue {
            return self.add(Ring::Residue, count, lin);
        }
        let mut shorts = Shorts { row: vec![Some(0); count], later: Vec::new() };
        self.dots((plan, store), (load, &steps), lin.residues(), inner, &mut shorts);
        end_rows(&mut self.book.p, lin.residues(), &mut shorts.row);
        spend_all(&mut self.book.spent, &shorts, first);
        Ok(())
    }

    pub(super) fn dots(
        &mut self,
        (plan, store): (&Plan, &Store),
        (load, steps): (&Load, &[Spot]),
        lin: &[u32],
        inner: &mut Vec<(Dot, usize)>,
        shorts: &mut Shorts,
    ) {
        for k in 0..steps.len() {
            self.dot((plan, store), (load, steps[k]), lin, inner, shorts);
        }
    }

    /// The dot of a place modulo p: inputs if it shares its lanes or serves another dot, and else a grid of its own.
    pub(super) fn dot(
        &mut self,
        (plan, store): (&Plan, &Store),
        (load, (place, slot, at)): (&Load, Spot),
        lin: &[u32],
        inner: &mut Vec<(Dot, usize)>,
        shorts: &mut Shorts,
    ) {
        let (step, factor) = (&plan.steps[place], self.factor(load, slot));
        let Some(d) = step.dot else { return };
        if step.inner.is_none() && read_by(&plan.steps, d, load.ask.slots.1 > 1) {
            let from = self.inputs(store, &d, inner);
            shorts.later.push((at, step.count, from, factor));
        } else {
            let part = split(lin, at, step.count, fp::inverse(factor), &mut shorts.row);
            let reads = self.reads(store, step.inner, inner);
            self.grid(store, &d, part, (None, reads));
        }
    }

    /// The first input of the dot that stands for a right side, if there is one.
    pub(super) fn reads(
        &mut self,
        store: &Store,
        within: Option<Dot>,
        inner: &mut Vec<(Dot, usize)>,
    ) -> Option<usize> {
        match within {
            Some(d) => Some(self.inputs(store, &d, inner)),
            None => None,
        }
    }

    /// The rows of a bundle modulo 2^17, whose places have a star, a linear part or both, from the word or the message.
    pub(super) fn star(
        &mut self,
        (plan, store): (&Plan, &Store),
        load: &Load,
        other: Data,
    ) -> Result<(), Abort> {
        let (e, count) = (self.terms.small(), load.ask.count);
        let Carry::Packed(steps) = &load.carry else { return Err(Abort::Order) };
        let mut out = Star { e, lin: other.wide().to_vec(), lefts: Vec::new(), rights: Vec::new() };
        if load.ring != Ring::Z(17) || out.lin.len() != e.m * count {
            return Err(Abort::Order);
        }
        self.stars((plan, store), load.ask.slots, steps, &mut out)?;
        self.book.stars.push(out);
        Ok(())
    }

    pub(super) fn stars(
        &self,
        (plan, store): (&Plan, &Store),
        slots: (usize, usize),
        steps: &[Spot],
        out: &mut Star,
    ) -> Result<(), Abort> {
        let mut wires = Vec::new();
        for k in 0..steps.len() {
            self.star_at((plan, store), slots, steps[k], &mut wires, out)?;
        }
        Ok(())
    }

    pub(super) fn star_at(
        &self,
        (plan, store): (&Plan, &Store),
        slots: (usize, usize),
        (place, slot, at): Spot,
        wires: &mut Vec<Wire>,
        out: &mut Star,
    ) -> Result<(), Abort> {
        let (step, factor) = (&plan.steps[place], loads::wide_indicator(&self.terms, self.j, slots, slot));
        let Some(form) = &step.form else { return Err(Abort::Order) };
        if !form.products.is_empty() || step.mask.is_some() || !step.parts.is_empty() {
            return Err(Abort::Order);
        }
        star_linear(store, form.linear, step.count, &factor, at, out);
        let Some((left, right)) = form.star else { return Ok(()) };
        let (len, all) = (plan.count(right), plan.count(left));
        let number = star_right(store, right, wires, &mut out.rights);
        star_lefts(store.point(left).wide(), (all, len), &factor, (at, number), out);
        Ok(())
    }

    pub(super) fn grid(
        &mut self,
        store: &Store,
        d: &Dot,
        lin: Vec<u32>,
        (ends, reads): (Option<usize>, Option<usize>),
    ) {
        let left = dot::side(store.point(d.left.wire).residues(), &d.left, d.rows, d);
        let (right, sizes) = (right_side(store, d, reads.is_some()), [d.outer, d.rows, d.cols, d.inner]);
        self.book.grids.push(Grid { sizes, left: left.to_vec(), right, lin, ends, reads });
    }

    /// The first of the inputs for the lanes of a dot, which are made at their first use.
    pub(super) fn inputs(&mut self, store: &Store, d: &Dot, inner: &mut Vec<(Dot, usize)>) -> usize {
        if let Some(at) = find(inner, d) {
            return at;
        }
        let (at, count) = (self.book.shorts, d.rows * d.cols * d.outer);
        self.grid(store, d, vec![0; count], (Some(at), None));
        self.book.shorts += count;
        inner.push((*d, at));
        at
    }

    /// For each place its weight times 1, z, ..., z^(m - 1).
    pub(super) fn factors(&self, load: &Load, steps: &[Spot]) -> Vec<K> {
        let (e, mut out) = (self.terms.small(), Vec::new());
        for k in 0..steps.len() {
            doubles(e, self.factor(load, steps[k].1) as u8, &mut out);
        }
        out
    }

    /// One row in K for each element of E, with each product of its lanes.
    pub(super) fn bits(&mut self, plan: &Plan, store: &Store, load: &Load, lin: &[u64]) {
        let (e, steps, points) = (self.terms.small(), places(plan, load), load.ask.count);
        let (z, factors) = (K::powers(e), self.factors(load, &steps));
        bit_rows((plan, store), (&z, e.m), (&steps, &factors), points, lin, &mut self.book.k);
    }

    /// Rows with no product. A holder gives its points less their public terms, and a shadow these terms less the claims
    /// of j. Points of bits are m planes. An element over 2^22 is a whole value of the check ring of a batch.
    pub fn plain(&mut self, ring: Ring, count: usize, rows: &Data) -> Result<(), Abort> {
        self.named.extend_from_slice(&[3, mark(ring), ring.whole() as u8]);
        self.named.extend_from_slice(&(count as u32).to_le_bytes());
        self.add(ring, count, rows)
    }

    /// The same for points that are held modulo 2^held, in m planes. Each row stands in the ring over 2^bits, for 17 or
    /// 22 bits, times 2^(bits - held). Order if held passes bits.
    pub fn plain_in(&mut self, held: usize, bits: usize, count: usize, rows: &[u64]) -> Result<(), Abort> {
        ct::wiped!(1 << 16, {
            let e = self.terms.small();
            if held == 0 || held > bits || (bits != 17 && bits != 22) || rows.len() != e.m * count {
                return Err(Abort::Order);
            }
            self.named.extend_from_slice(&[5, held as u8, bits as u8]);
            self.named.extend_from_slice(&(count as u32).to_le_bytes());
            let (z, shift) =
                (Lam::powers(e, bits), if rule::off(self.without, POWER) { 0 } else { bits - held });
            if bits == 17 {
                wide_rows(&z, rows, [e.m, count, shift, bits], &mut self.book.a);
            } else {
                wide_rows(&z, rows, [e.m, count, shift, bits], &mut self.book.b);
            }
            Ok(())
        })
    }

    /// One row in a field of accounts: the inner product of two vectors plus one element. A holder gives its parts of
    /// all three, and a shadow the public parts. Order in the rings over 2^n, where plain_in knows the power.
    pub fn row(&mut self, ring: Ring, left: &Data, right: &Data, linear: &Data) -> Result<(), Abort> {
        ct::wiped!(1 << 14, {
            let count = len(left);
            let field = RINGS.contains(&ring) && !matches!(ring, Ring::L(_));
            if !field || len(right) != count || len(linear) != 1 {
                return Err(Abort::Order);
            }
            self.named.extend_from_slice(&[6, mark(ring)]);
            self.named.extend_from_slice(&(count as u32).to_le_bytes());
            if !sized(ring, 0, count, left) || !sized(ring, 0, count, right) || !sized(ring, 0, 1, linear) {
                return Err(Abort::Order);
            }
            self.products(ring, left, right, count)?;
            self.add(ring, 1, linear)
        })
    }

    pub(super) fn product(
        &mut self,
        ring: Ring,
        left: &Data,
        right: &Data,
        i: usize,
    ) -> Result<usize, Abort> {
        match (ring, left, right) {
            (Ring::K, Data::K(x), Data::K(y)) => Ok(self.book.k.product(x[i], y[i])),
            (Ring::F, Data::F(x), Data::F(y)) => Ok(self.book.f.product(x[i], y[i])),
            (Ring::P26, Data::P(x), Data::P(y)) => Ok(self.book.p.product(x[i], y[i])),
            (Ring::Large6, Data::Large(x), Data::Large(y)) => Ok(self.book.g.product(x[i], y[i])),
            _ => Err(Abort::Order),
        }
    }

    pub(super) fn products(
        &mut self,
        ring: Ring,
        left: &Data,
        right: &Data,
        count: usize,
    ) -> Result<(), Abort> {
        for i in 0..count {
            self.product(ring, left, right, i)?;
        }
        Ok(())
    }

    pub(super) fn add_one(
        &mut self,
        ring: Ring,
        rows: &Data,
        (z, m): (&[K; 8], usize),
        i: usize,
    ) -> Result<usize, Abort> {
        match (ring, rows) {
            (Ring::Bit, Data::Words(x)) => Ok(self.book.k.row(lift(z, m, x, i))),
            (Ring::Residue, Data::Residues(x)) => Ok(self.book.f.row(F::embed(x[i]))),
            (Ring::Short, Data::Residues(x)) => Ok(self.book.p.row(P::embed(x[i]))),
            (Ring::K, Data::K(x)) => Ok(self.book.k.row(x[i])),
            (Ring::F, Data::F(x)) => Ok(self.book.f.row(x[i])),
            (Ring::P26, Data::P(x)) => Ok(self.book.p.row(x[i])),
            (Ring::L(22), Data::L(x)) => Ok(self.book.b.row(x[i])),
            (Ring::Large, Data::Wide(x)) => Ok(self.book.g.row(Six::embed(x[i]))),
            (Ring::Large6, Data::Large(x)) => Ok(self.book.g.row(x[i])),
            _ => Err(Abort::Order),
        }
    }

    pub(super) fn add_all(
        &mut self,
        ring: Ring,
        count: usize,
        rows: &Data,
        (z, m): (&[K; 8], usize),
    ) -> Result<(), Abort> {
        for i in 0..count {
            self.add_one(ring, rows, (z, m), i)?;
        }
        Ok(())
    }

    pub(super) fn add(&mut self, ring: Ring, count: usize, rows: &Data) -> Result<(), Abort> {
        ct::wiped!(1 << 14, {
            let (m, z) = (self.terms.small().m, K::powers(self.terms.small()));
            if !sized(ring, m, count, rows) {
                return Err(Abort::Order);
            }
            self.add_all(ring, count, rows, (&z, m))
        })
    }

    /// The weighted word of j at a holder, or minus the claim in a shadow.
    pub(super) fn word_row(
        &self,
        (keys, claim): (Option<&Keys>, Option<&Data>),
        (rid, round, view): (&Digest, usize, &Digest),
        (senders, ring, at): (Set, Ring, usize),
        (asks, wanted): (&[Ask], &[bool]),
    ) -> Result<Data, Abort> {
        match (keys, claim) {
            (Some(keys), None) => {
                let mut all =
                    words::words(keys, &words::label(rid, round, view), senders, asks, wanted, self.j);
                let word = tally::whole(&self.terms, ring, 1, core::mem::replace(&mut all[at], Data::None));
                Ok(weighed(&self.terms, ring, &word, senders, self.j))
            }
            (None, Some(x)) if len(x) == 1 => Ok(minus(ring, &x_zero(x), x)),
            _ => Err(Abort::Order),
        }
    }

    /// The row which says that the claim is L w_j in one ring of a tally of a batch. rings lists the rings of the tally,
    /// and round and view are those under which it was sent. A shadow gives the claim.
    pub fn word(
        &mut self,
        keys: Option<&Keys>,
        (rid, round, view): (&Digest, usize, &Digest),
        (senders, rings, ring): (Set, &[Ring], Ring),
        claim: Option<&Data>,
    ) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let (terms, j) = (self.terms, self.j);
            let good = j < 32 && (senders >> j) & 1 == 1 && senders >> terms.n == 0 && rings.len() <= 3;
            let (asks, wanted, at, good) = listed(&terms, rings, ring, good);
            if !good || at == rings.len() || senders.count_ones() as usize <= 2 * terms.f || !self.fits(keys)
            {
                return Err(Abort::Order);
            }
            self.named.extend_from_slice(&[4, rings.len() as u8, at as u8]);
            self.named.extend_from_slice(rid);
            self.named.extend_from_slice(view);
            self.named.extend_from_slice(&senders.to_le_bytes());
            self.named.extend_from_slice(&(round as u32).to_le_bytes());
            put_marks(rings, &mut self.named);
            let row =
                self.word_row((keys, claim), (rid, round, view), (senders, ring, at), (&asks, &wanted))?;
            self.add(ring, 1, &row)
        })
    }
}
