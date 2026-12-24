//! Checks that fold on slots, where each slot has its own claim and the levels keep the sum of all.
use super::*;

impl Program {
    /// Those of these lines that lie in a slot.
    pub(super) fn in_slot(&self, lines: &[usize], slot: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..lines.len() {
            if self.plan.lines[lines[i]].slot.unwrap_or(0) == slot {
                out.push(lines[i]);
            }
        }
        out
    }

    /// The greatest counts of groups and of whole products in a slot.
    pub(super) fn most_in_slots(
        &self,
        all: &[usize],
        (small, ring): (Ring, Ring),
        pack: usize,
    ) -> (usize, usize) {
        let (mut groups, mut single) = (0, 0);
        for s in 0..self.plan.terms.slots {
            let most = self.sorted(&self.in_slot(all, s), small, ring, pack);
            (groups, single) = (larger(groups, most.2), larger(single, most.3));
        }
        (groups, single)
    }

    /// Refuses parts after follow and, outside firm programs, folds on slots with a link or after follow.
    pub(super) fn fit_slots(&mut self) {
        let folds_on_slots = (self.plan.terms.slots > 1) & self.plan.parties.folds;
        #[cfg(feature = "firm")]
        let folds_on_slots = folds_on_slots & self.plan.firm.is_none();
        self.need(!folds_on_slots | (self.plan.ties.is_empty() & !self.follows));
        self.need(!(self.hides & self.follows));
    }

    /// Slot 0 and the slots that have one of these lines.
    fn slots_with(&self, small: &[usize], whole: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        for s in 0..self.plan.terms.slots {
            if (s == 0) | (self.in_slot(small, s).len() + self.in_slot(whole, s).len() > 0) {
                out.push(s);
            }
        }
        out
    }

    /// The claim of slot s, with x_0 and the place of Open. Its blinds follow.
    fn alone(&mut self, ring: Ring, (small, whole): (&[usize], &[usize]), s: usize, open: usize) -> Alone {
        let (small, whole) = (self.in_slot(small, s), self.in_slot(whole, s));
        let mask = self.apart(Use::Mask, ring, 1, s, None);
        let at = self.step(open, Kind::Open, ring, 1, self.plan.parties.narrow);
        self.plan.steps[at].public = Some(self.shown(ring, 1, open, false));
        self.plan.steps[at].slot = s;
        Alone { small, whole, mask, opens: Place(at), blinds: mask, common: mask }
    }

    /// Adds the check of a ring after its levels: for slot 0 and each slot with rows x_0 and the place of Open, then
    /// their blinds of X - x, and then the blind of the sum in these slots. It serves K, F and L alone.
    pub(super) fn spread(
        &mut self,
        ring: Ring,
        (small, whole, blocks, split): (Vec<usize>, Vec<usize>, Vec<usize>, bool),
        levels: Vec<Place>,
        (weighed, open): (usize, usize),
        targets: usize,
    ) {
        self.need(spreads(ring));
        let (mut by_slot, slots) = (Vec::new(), self.slots_with(&small, &whole));
        for i in 0..slots.len() {
            by_slot.push(self.alone(ring, (&small, &whole), slots[i], open));
        }
        for i in 0..by_slot.len() {
            by_slot[i].blinds = self.apart(Use::Blind, ring, targets, slots[i], None);
        }
        let first = self.plan.regions.len();
        for i in 0..by_slot.len() {
            let copy = if i > 0 { Some(first) } else { None };
            by_slot[i].common = self.apart(Use::Blind, ring, targets, slots[i], copy);
        }
        let (last, tested, blinds, further, alone) = (None, 1, by_slot[0].blinds, Vec::new(), false);
        self.plan.folds.push(Folds {
            ring,
            small,
            whole,
            weighed,
            blocks,
            levels,
            split,
            last,
            tested,
            blinds,
            further,
            by_slot,
            alone,
        });
    }
}

/// Whether checks in this ring fold on slots.
fn spreads(ring: Ring) -> bool {
    matches!(ring, Ring::K | Ring::F | Ring::L(_))
}

impl Folds {
    /// The check of the slot with number k among those that have a claim.
    pub(crate) fn of_slot(&self, k: usize) -> Folds {
        let alone = &self.by_slot[k];
        Folds {
            ring: self.ring,
            small: alone.small.clone(),
            whole: alone.whole.clone(),
            weighed: self.weighed,
            blocks: self.blocks.clone(),
            levels: self.levels.clone(),
            split: self.split,
            last: Some((alone.mask, alone.opens)),
            tested: 1,
            blinds: alone.blinds,
            further: vec![alone.common],
            by_slot: Vec::new(),
            alone: true,
        }
    }
}
