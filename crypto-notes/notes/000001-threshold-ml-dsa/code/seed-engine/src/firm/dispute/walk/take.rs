//! The answers to a question, and step 6.
use super::*;

/// The holders whose answers are missing.
fn missing(from: Set, all: &Answers) -> Set {
    let (list, mut late) = (members(from), 0);
    for j in 0..all.len() {
        late |= (all[j].is_none() as Set) << list[j];
    }
    late
}

/// A member's claim with the signature in its answer, and whether the answer repeats the values and is signed.
fn sworn(
    (roster, setup): (&Roster, &Digest),
    q: &spot::Spot,
    (by, values): (usize, Vec<u8>),
    answer: &[u8],
) -> (Signed, bool) {
    let (len, mut claim) = (q.bytes(), Signed { by, values, signature: Vec::new() });
    if answer.len() > len && answer[..len] == claim.values {
        claim.signature = answer[len..].to_vec();
        let good = q.holds(roster, setup, &claim);
        return (claim, good);
    }
    (claim, false)
}

/// The points of the key, from any holders. They are public once the dispute opens.
fn keyed(on: (&Terms, &Digest), q: &spot::Spot, claims: &[Signed], from: Set, answers: &Answers) -> Next {
    let (list, mut points, mut held, mut bad, mut late) = (members(from), Vec::new(), 0, 0, 0);
    for j in 0..list.len() {
        match &answers[j] {
            Some(x) if x.len() == 32 => {
                held |= 1 << list[j];
                points.push(x.clone());
            }
            Some(_) => bad |= 1 << list[j],
            None => late |= 1 << list[j],
        }
    }
    match q.named(on, claims, held, &points) {
        Some(set) => Next::End(Fault::Named(set | bad)),
        None if bad != 0 => Next::End(Fault::Named(bad)),
        None if late != 0 => Next::End(Fault::Late(late)),
        None => STUCK,
    }
}

impl<T: Whole> Walk<T> {
    fn signed(
        &mut self,
        (roster, setup): (&Roster, &Digest),
        (q, (a, b)): (spot::Spot, Two),
        answers: &Answers,
    ) -> Result<Next, Next> {
        let two = members(self.asked);
        let (a, first) = sworn((roster, setup), &q, (two[0], a), bytes(&answers[0]));
        let (b, second) = sworn((roster, setup), &q, (two[1], b), bytes(&answers[1]));
        named((!first as Set) << two[0] | (!second as Set) << two[1])?;
        let claims = [a, b];
        let out = q.request(&claims);
        self.wait = Wait::Key(q, claims);
        Ok(Next::Key(out))
    }

    /// The step that these answers give, where none is missing.
    fn step<O: Outer>(
        &mut self,
        (d, roster): (Desk, &Roster),
        cache: &mut Cache,
        outer: &O,
        wait: Wait<T>,
        answers: &Answers,
    ) -> Result<Next, Next> {
        let test = &tests(d.v.plan)[self.ask.test];
        match wait {
            Wait::Start => self.start(d, cache, outer, test, answers),
            Wait::Levels(left, parts) => self.levels(d.v, cache, outer, (test, &left, &parts), answers),
            Wait::Sum(before) => self.parts(d.v, cache, outer, &before, answers),
            Wait::Term(before) => self.row(d.v, cache, outer, (&before, &[], true), answers),
            Wait::Part(parts) => self.row(d.v, cache, outer, (&[], &parts, false), answers),
            Wait::Pads(terms) => self.padded(d, cache, &terms, answers),
            Wait::Ties(gap) => self.ties(d, cache, outer, &gap, answers),
            Wait::Claim(q, values) => self.signed((roster, d.setup), (q, values), answers),
            _ => Err(STUCK),
        }
    }

    /// Takes the answers to the open question.
    pub fn take<O: Outer>(
        &mut self,
        (d, roster): (Desk, &Roster),
        cache: &mut Cache,
        outer: &O,
        from: Set,
        all: &Answers,
    ) -> Next {
        let wait = core::mem::replace(&mut self.wait, Wait::Over);
        if all.len() != from.count_ones() as usize || from >> d.v.plan.terms.n != 0 {
            return STUCK;
        }
        if let Wait::Key(q, claims) = &wait {
            return keyed((&d.v.plan.terms, d.setup), q, claims, from, all);
        }
        self.answered((d, roster), cache, outer, (wait, from), all)
    }

    /// The same for a question to preparers.
    fn answered<O: Outer>(
        &mut self,
        on: (Desk, &Roster),
        cache: &mut Cache,
        outer: &O,
        (wait, from): (Wait<T>, Set),
        all: &Answers,
    ) -> Next {
        let late = missing(from, all);
        if from != self.asked {
            return STUCK;
        }
        if late != 0 {
            return Next::End(Fault::Late(late));
        }
        match self.step(on, cache, outer, wait, all) {
            Ok(next) | Err(next) => next,
        }
    }
}
