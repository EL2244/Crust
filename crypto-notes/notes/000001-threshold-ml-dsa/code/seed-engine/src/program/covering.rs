//! Programs for keys on a covering.
use super::*;
use crate::keys::Keys;

impl Program {
    /// The plan runs on keys on a covering, and on no others. Runs and firm programs refuse it. So do values that a party or a set knows,
    /// inputs and links, since these need good members or a separating family.
    pub fn on_covering(&mut self) {
        self.need(!self.plan.run);
        #[cfg(feature = "firm")]
        self.need(!self.plan.is_firm());
        self.plan.covered = true;
    }

    /// Refuses these values.
    pub(super) fn fit_covering(&mut self) {
        let mut known = false;
        for i in 0..self.plan.regions.len() {
            known |= self.plan.regions[i].family != Family::All;
        }
        for i in 0..self.plan.nodes.len() {
            known |= !runs::taken(&self.plan.nodes[i]);
        }
        self.need(!(self.plan.covered & known));
    }
}

impl Plan {
    /// Whether the keys have its terms and its kind of family. No plan runs on a family for signers.
    pub(crate) fn serves(&self, keys: &Keys) -> bool {
        #[cfg(feature = "sealed")]
        if !self.guarded_as(keys) {
            return false;
        }
        let on_family = !keys.tag.digest.is_empty();
        self.terms == keys.terms && self.covered == on_family && keys.tag.signers == 0
    }
}
