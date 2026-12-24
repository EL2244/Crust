//! A party's steps in checks that fold on slots.
use super::*;
use crate::program::Alone;

impl Run {
    /// The slot of a claim.
    fn slot_of(&self, claim: &Alone) -> usize {
        self.plan.steps[claim.opens.0].slot
    }

    /// Adds x, times the weight of this party over a panel at a slot, to sum. With over, the weight is divided by that
    /// at slot 0.
    fn add_at(&self, sum: &mut Data, x: &Data, (panel, slot): (Set, usize), over: bool, ring: Ring) {
        let point = self.plan.terms.slot(slot);
        match sum {
            Data::K(sum) => {
                let mut weight = self.small.lagrange_at(panel, self.me, point);
                if over {
                    weight = self.small.mul(weight, self.small.inverse(self.small.lagrange(panel, self.me)));
                }
                for i in 0..sum.len() {
                    sum[i] = sum[i].plus(&x.k()[i].times(&K::embed(self.small, weight)));
                }
            }
            Data::F(sum) => {
                let mut weight = fq::lagrange_at(panel, self.me, slot);
                if over {
                    weight = mldsa::ring::mul(weight, fq::inverse(fq::lagrange_at(panel, self.me, 0)));
                }
                for i in 0..sum.len() {
                    sum[i] = sum[i].plus(&x.f()[i].scale(weight));
                }
            }
            Data::L(sum) => {
                let (mut weight, n) = (
                    gr::lagrange(self.small, panel, self.me, point),
                    if let Ring::L(n) = ring { n } else { 0 },
                );
                if over {
                    let first = gr::lagrange(self.small, panel, self.me, 0);
                    weight = gr::mul(self.small, &weight, &gr::inverse(self.small, &first));
                }
                let weight = Lam::embed(&self.z, &weight, n);
                for i in 0..sum.len() {
                    sum[i] = sum[i].plus(&x.l()[i].times(&weight, n), n);
                }
            }
            _ => {}
        }
    }

    fn zeros(ring: Ring, count: usize) -> Data {
        match ring {
            Ring::K => Data::K(vec![K::ZERO; count]),
            Ring::F => Data::F(vec![F::ZERO; count]),
            _ => Data::L(vec![Lam::ZERO; count]),
        }
    }

    /// Hands in the sum over the slots at a level, and X of each slot at its Open.
    pub(super) fn hand_slots(&mut self, i: usize) {
        let (level, wide) = (self.done - self.plan.weighed, self.plan.parties.wide);
        if level < self.plan.folds[i].levels.len() && (wide >> self.me) & 1 == 1 {
            let sum = self.over_slots(i, level);
            self.store.handed[self.plan.folds[i].levels[level].0] = sum;
        }
        for k in 0..self.plan.folds[i].by_slot.len() {
            let place = self.plan.folds[i].by_slot[k].opens;
            if self.plan.round(place) == self.done + 1
                && (self.plan.steps[place.0].senders >> self.me) & 1 == 1
            {
                self.store.handed[place.0] = self.claims[i].left_in(k);
            }
        }
    }

    /// The sum over the slots at a level.
    fn over_slots(&self, i: usize, level: usize) -> Data {
        let (folds, wide) = (&self.plan.folds[i], self.plan.parties.wide);
        let mut sum = Run::zeros(folds.ring, 2 * folds.blocks[level] - 2);
        for k in 0..folds.by_slot.len() {
            let values = self.claims[i].values_in(k, &self.plan, folds, &self.store, level);
            self.add_at(&mut sum, &values, (wide, self.slot_of(&folds.by_slot[k])), true, folds.ring);
        }
        sum
    }

    /// The weighted sum of blinds times tested wires toward the target with this rank.
    pub(super) fn blinded_slots(&self, folds: &Folds, tested: &Data, rank: usize) -> Part {
        let (mut sum, mut out) = (Run::zeros(folds.ring, 1), Vec::with_capacity(32));
        for k in 0..folds.by_slot.len() {
            let claim = &folds.by_slot[k];
            let (own, all) = (self.store.point(claim.blinds), self.store.point(claim.common));
            let both = match folds.ring {
                Ring::K => {
                    let t = &tested.k()[2 * k..];
                    Data::K(vec![own.k()[rank].times(&t[0]).plus(&all.k()[rank].times(&t[1]))])
                }
                Ring::L(n) => {
                    let t = &tested.l()[2 * k..];
                    Data::L(vec![own.l()[rank].times(&t[0], n).plus(&all.l()[rank].times(&t[1], n), n)])
                }
                _ => {
                    let t = &tested.f()[2 * k..];
                    Data::F(vec![own.f()[rank].times(&t[0]).plus(&all.f()[rank].times(&t[1]))])
                }
            };
            let at = (self.plan.parties.preparers, self.slot_of(claim));
            self.add_at(&mut sum, &both, at, false, folds.ring);
        }
        match folds.ring {
            Ring::K => {
                sum.k()[0].encode(&mut out);
                Part::Bytes(out)
            }
            Ring::L(n) => Part::Wide(sum.l()[0].0.to_vec(), n),
            _ => Part::Values(sum.f()[0].0.to_vec()),
        }
    }
}
