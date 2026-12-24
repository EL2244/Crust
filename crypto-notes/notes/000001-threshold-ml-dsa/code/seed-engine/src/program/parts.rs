//! Parts of replies that some parties do not see.
use super::*;

impl Plan {
    /// For each part of round r, the targets that do not see it.
    pub(crate) fn parts_in(&self, r: usize) -> Vec<Set> {
        let mut out = Vec::new();
        for i in 0..self.rounds[r - 1].len() {
            let step = &self.steps[self.rounds[r - 1][i]];
            let (set, part) = (step.unseen, step.part);
            if set != 0 {
                out.resize(larger(out.len(), part + 1), 0);
                out[part] = set;
            }
        }
        out
    }
}

impl Program {
    /// Lets the kept places on bits lie in parts, but for outputs, places also held in further slots and
    /// those whose replies the caller reads. Runs, firm programs, outsiders and follow refuse it.
    pub fn in_parts(&mut self) {
        self.need(!self.plan.run & (self.plan.parties.outsiders == 0));
        #[cfg(feature = "firm")]
        self.need(!self.plan.is_firm());
        self.hides = true;
    }

    /// Whether a place may lie in a part.
    fn may_hide(&self, at: usize) -> bool {
        let step = &self.plan.steps[at];
        let gate = step.kind == Kind::Kept && step.ring == Ring::Bit && !step.read && step.also.is_empty();
        match step.out {
            Some(w) => gate && step.form.is_some() && !self.plan.nodes[w.0].output,
            None => false,
        }
    }

    /// The bytes of each part of round r, and the places with their parts. Each place in turn joins the part with the
    /// fewest bytes.
    fn picked(&self, r: usize, count: usize) -> (Vec<usize>, Vec<(usize, usize)>) {
        let (mut bytes, mut picked) = (vec![0; count], Vec::new());
        for i in 0..self.plan.rounds[r - 1].len() {
            let (at, part) = (self.plan.rounds[r - 1][i], lightest(&bytes));
            if self.may_hide(at) {
                bytes[part] += self.plan.steps[at].size();
                picked.push((at, part));
            }
        }
        (bytes, picked)
    }

    /// Cuts round r. Parts of up to 64 bytes end them all.
    fn cut_round(&mut self, r: usize) {
        let (all, d) = (members(self.plan.parties.preparers), self.plan.terms.f);
        let count = all.len() / d;
        let (bytes, picked) = self.picked(r, count);
        let used = if bytes[lightest(&bytes)] > 64 { picked.len() } else { 0 };
        for i in 0..used {
            let (at, part) = picked[i];
            self.plan.steps[at].unseen = arc(&all, (r * count + part) * d, d);
            self.plan.steps[at].part = part;
        }
    }

    /// Cuts the rounds up to this one, if gates lie in parts.
    pub(super) fn cut_rounds(&mut self, weighed: usize) {
        let rounds = if self.hides { weighed } else { 0 };
        for r in 0..rounds {
            self.cut_round(r + 1);
        }
    }
}

/// The first part with the fewest bytes.
fn lightest(bytes: &[usize]) -> usize {
    let mut part = 0;
    for k in 1..bytes.len() {
        part = if bytes[k] < bytes[part] { k } else { part };
    }
    part
}

/// The d members from rank first on, in a circle.
fn arc(all: &[usize], first: usize, d: usize) -> Set {
    let mut out = 0;
    for i in 0..d {
        out |= 1 << all[(first + i) % all.len()];
    }
    out
}
