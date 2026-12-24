//! Rules left out, and what a cheater reads of its own state.
use super::*;

impl Party {
    /// A party with rules left out. Order for fixed signers, and for 2T <= N + f unless SIZES is left out.
    pub fn without(share: Share, keys: Keys, rules: (u64, u64)) -> Result<Party, Abort> {
        let p = share.group.profile;
        if p.fixed() || 2 * p.t <= p.n + p.f && rule::holds(rules.0, rule::SIZES) {
            return Err(Abort::Order);
        }
        let mut out = Party::of(share, keys, None);
        out.signer.without = rules;
        Ok(out)
    }

    /// The same for fixed signers, with no test.
    pub fn fixed_without(mut share: Share, keys: (Keys, Keys), moved: Moved, rules: (u64, u64)) -> Party {
        share.group.profile.signers = moved.names.signers;
        let mut out = Party::of(share, keys.0, Some((keys.1, moved)));
        out.signer.without = rules;
        out
    }

    /// Leaves rules out from now on.
    pub fn leave_out(&mut self, rules: (u64, u64)) {
        self.signer.without = rules;
    }

    /// The share, the keys and the layer keys.
    pub fn secrets(&self) -> (&Share, &Keys, &[seed_engine::hash::Key]) {
        (&self.signer.share, &self.signer.keys, &self.signer.layer)
    }

    /// The keys whose seeds give all that no gate reads.
    pub fn seeds(&self) -> &Keys {
        self.signer.seeds()
    }

    /// The batch in work.
    pub fn batch(&mut self) -> Option<&mut Batch> {
        self.work.as_deref_mut()
    }

    /// The name of a held batch, the points of its steps, and an attempt with its kit and keys.
    #[allow(clippy::type_complexity)]
    pub fn attempt(
        &self,
        name: &Name,
    ) -> Option<(Digest, &[u32], &crate::items::Attempt, Option<&crate::items::Kit>, [Digest; 2])> {
        let (x, held) = self.stock.attempt(name)?;
        Some((held.rid, &held.steps, &x.data, x.kit.as_ref(), x.keys))
    }

    /// The name of a held batch, and a kit of it.
    pub fn kit(&self, name: &Name) -> Option<(Digest, &crate::items::Kit)> {
        self.stock.kit(name).map(|(x, held)| (held.rid, &x.0))
    }

    /// Whether an attempt and a kit are free.
    pub fn free(&self, attempt: &Name, kit: &Name) -> [bool; 2] {
        let kit = self.stock.kit(kit).is_some_and(|x| x.0.1 == Mark::Free);
        [self.stock.attempt(attempt).is_some_and(|x| x.0.mark == Mark::Free), kit]
    }

    /// Holds what an ideal batch has made, and gives Commit.
    pub fn hold(&mut self, made: Made, fresh: &[u8; 48]) -> Vec<u8> {
        self.used += made.order.attempts as u64;
        self.commit(made, fresh)
    }

    /// Names the signers of the next ideal batch.
    #[cfg(feature = "sealed")]
    pub fn name_signers(&mut self, signers: Set) {
        self.named = signers;
    }

    pub(super) fn keep_nonces(&mut self, made: &mut Made) {
        if !self.signer.holds(rule::COMMIT_ONCE) {
            self.again.push((made.digest, core::mem::take(&mut made.nonces)));
        }
    }

    /// Both parts of Commit once more. Used while Commit is sent once.
    pub fn commit_again(&mut self, batch: &Digest, fresh: &[u8; 48]) -> Result<Vec<u8>, Abort> {
        let (s, mut out) = (&self.signer, Vec::new());
        let kept = self.again.iter().find(|x| x.0 == *batch).ok_or(Abort::Used)?;
        commit::send(&s.share, &s.layer, (batch, &kept.1), fresh, &mut out);
        Ok(out)
    }
}
