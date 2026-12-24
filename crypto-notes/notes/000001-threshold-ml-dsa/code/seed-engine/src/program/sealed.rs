//! Guards, and the senders that seal a round (section 12).
use super::Kind;
use super::Plan;
use super::Program;
use super::Ring;
use super::Step;
use crate::Set;
use crate::keys::Keys;

/// What a program with guards adds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Seals {
    pub guards: Set,
    /// Whether packed places of a batch go with no seal.
    lean: bool,
    /// The places that are sealed by the program's word, and whether new ones join them.
    forced: Vec<usize>,
    on: bool,
}

impl Program {
    /// Names the guards, before the first place. A batch has f + 1 or more preparers as guards, and a run
    /// all online parties. lean needs a batch on slots, and all holders as guards. Firm programs take no guards.
    pub fn guard(&mut self, guards: Set, lean: bool) {
        let (all, terms) = (self.plan.parties.preparers, self.plan.terms);
        self.need(self.plan.steps.is_empty() & self.plan.seals.is_none());
        self.need((guards & !all == 0) & (guards.count_ones() as usize > terms.f));
        self.need((!self.plan.run & !lean) | (guards == all));
        self.need(!lean | ((terms.slots > 1) & !self.plan.run));
        #[cfg(feature = "firm")]
        self.need(!self.plan.is_firm());
        self.plan.seals = Some(Seals { guards, lean, forced: Vec::new(), on: false });
    }

    /// Whether the places that follow are sealed in any case. It needs guards.
    pub fn seal(&mut self, on: bool) {
        match &mut self.plan.seals {
            Some(seals) => seals.on = on,
            None => self.refused = true,
        }
    }

    /// Notes a new place.
    pub(super) fn enrol(&mut self) {
        if let Some(seals) = &mut self.plan.seals
            && seals.on
        {
            seals.forced.push(self.plan.steps.len());
        }
    }
}

impl Plan {
    /// The guards, or none if the program is plain.
    pub fn guards(&self) -> Set {
        if let Some(seals) = &self.seals { seals.guards } else { 0 }
    }

    /// The same plan of a batch under guards, with no test.
    #[cfg(feature = "lab")]
    pub fn guarded(mut self, guards: Set, lean: bool) -> Plan {
        self.seals = Some(Seals { guards, lean, forced: Vec::new(), on: false });
        self
    }

    /// The places of a round, with their senders, and whether each is packed.
    #[cfg(feature = "lab")]
    pub fn places(&self, r: usize) -> Vec<(super::Place, Set, bool)> {
        let one = |&i: &usize| (super::Place(i), self.steps[i].senders, self.steps[i].packed.is_some());
        self.rounds[r - 1].iter().map(one).collect()
    }

    /// Whether guards, with no covering and no part of a reply, meet sealed keys, or both are plain. A lean batch
    /// holds no value modulo 2^n or P. A program of sources alone with no guards passes on all keys.
    pub(super) fn guarded_as(&self, keys: &Keys) -> bool {
        let mut parts = self.covered;
        for i in 0..self.steps.len() {
            parts |= self.steps[i].unseen != 0;
        }
        let Some(seals) = &self.seals else {
            return !keys.sealed() || (self.steps.is_empty() && self.lines.is_empty() && !self.run);
        };
        for i in 0..if seals.lean { self.nodes.len() } else { 0 } {
            let ring = self.nodes[i].ring;
            parts |= !matches!(ring, Ring::Bit | Ring::K | Ring::Residue | Ring::F | Ring::Short | Ring::P26);
        }
        keys.sealed() && !parts
    }

    /// Whether the round before r has a Verdict and no kept place, which the builder of runs tests too.
    fn passed(&self, r: usize) -> bool {
        let mut good = r > 1 && self.verdict_in(r - 1).is_some();
        for i in 0..if good { self.rounds[r - 2].len() } else { 0 } {
            good &= self.steps[self.rounds[r - 2][i]].kind != Kind::Kept;
        }
        good
    }

    /// Whether a place needs no seal by the rule.
    fn free(&self, seals: &Seals, step: &Step) -> bool {
        let (padded, open) = (!listed(step), step.kind == Kind::Open);
        let whole = padded && step.packed.is_none() && seals.guards & !step.senders == 0;
        let lean = seals.lean && step.packed.is_some();
        if self.run { whole || (open && self.passed(step.round)) } else { whole || lean || step.round == 1 }
    }

    /// The senders of a place that is sealed, by the rule or by the program's word.
    fn sealers_at(&self, place: usize) -> Set {
        let Some(seals) = &self.seals else { return 0 };
        let step = &self.steps[place];
        if !self.free(seals, step) || seals.forced.contains(&place) { step.senders } else { 0 }
    }

    /// The senders of a place that takes lists.
    fn listers_at(&self, place: usize) -> Set {
        if listed(&self.steps[place]) { self.steps[place].senders } else { 0 }
    }

    /// For a round r of the plan, the parties that seal their message, and those of them whose message holds a list.
    pub fn sealers(&self, r: usize) -> (Set, Set) {
        if self.seals.is_none() { (0, 0) } else { self.sealers_among(&self.rounds[r - 1]) }
    }

    fn sealers_among(&self, places: &[usize]) -> (Set, Set) {
        let (mut all, mut lists) = (0, 0);
        for i in 0..places.len() {
            all |= self.sealers_at(places[i]);
            lists |= self.listers_at(places[i]);
        }
        (all, all & lists)
    }

    /// Bytes of tags that j appends to its message of round r.
    pub(crate) fn tags_sent(&self, r: usize, j: usize) -> usize {
        let others = self.sealers(r).0 & !(1 << j);
        32 * ((self.guards() >> j) & 1) as usize * others.count_ones() as usize
    }

    /// Bytes of the sum of tags at the end of the reply to v.
    pub(crate) fn sum_replied(&self, r: usize, v: usize) -> usize {
        32 * ((self.sealers(r).1 >> v) & 1) as usize
    }

    /// Whether guards and forced places of an earlier plan stand.
    pub(super) fn extends_seals(&self, old: &Plan) -> bool {
        match (&self.seals, &old.seals) {
            (Some(new), Some(old_seals)) => {
                let mut good = new.guards == old_seals.guards && new.lean == old_seals.lean;
                good &= new.forced.starts_with(&old_seals.forced);
                for i in old_seals.forced.len()..new.forced.len() {
                    good &= new.forced[i] >= old.steps.len();
                }
                good
            }
            (None, None) => true,
            _ => false,
        }
    }
}

/// Whether the senders of a place send lists.
fn listed(step: &Step) -> bool {
    matches!(step.kind, Kind::Input(_) | Kind::Note(_) | Kind::Cut(_))
}
