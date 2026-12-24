//! Views of private state, and a batch on a task of the caller's choice, for tests alone.
use moulin_core::field::{Fp, Fq};
use moulin_core::hash::Digest;
use moulin_majority::committee::Task;
use moulin_majority::coordinator::Online;
use moulin_majority::sign::Batch;

use crate::coordinator::{FourRounds, Prepared};
use crate::deposit::{Long, Ready, deposit_context};
use crate::sealed::{KeyGen, Reshare};
use crate::short::Short;

impl Ready {
    /// The batch, open to change.
    pub fn batch_mut(&mut self) -> &mut Batch {
        &mut self.batch
    }

    /// The context that a deposit on this batch takes.
    pub fn deposit_context(&self) -> Digest {
        deposit_context(&self.batch)
    }

    /// The shares of phi_w and of the keys of the verdicts, for each attempt.
    pub fn verdict_keys(&self) -> Vec<Vec<Fq>> {
        self.guards.iter().flatten().map(|guard| guard.random.1.to_vec()).collect()
    }

    /// The size of the place that holds the MAC material of one attempt.
    pub fn guard_place(&self) -> usize {
        size_of_val(&self.guards[0])
    }

    /// The MAC values that the party holds: those of the batch, and the count of attempts with theirs.
    pub fn macs_held(&self) -> [usize; 2] {
        let batch = self.keys.0.len() + self.keys.1.len() + self.gram.len();
        [batch + self.batch.extra.0.len() + self.batch.extra.1.len(), self.guards.iter().flatten().count()]
    }
}

impl Short {
    /// Ends the attempt at this place of the request, as a build does that finds no pick for it.
    pub fn lose(&mut self, place: usize) {
        self.waiting[place] = None;
    }

    /// The size of the place of an attempt that waits for its challenge.
    pub fn waiting_place(&self) -> usize {
        size_of_val(&self.waiting[0])
    }

    /// The counts of attempts, of values of the last message and of bytes of pair keys that the phase holds.
    pub fn held(&self) -> [usize; 3] {
        [self.waiting.iter().flatten().count() + self.live(), self.state().1, self.ch.pair_keys.len()]
    }

    /// The transcript hash, and the count of values that the party holds from its last message.
    pub fn state(&self) -> (Digest, usize) {
        (self.ch.view, self.last.0.len() + self.last.1.len())
    }
}

impl Long {
    /// The count of attempts that the phase holds.
    pub fn held(&self) -> usize {
        self.0.live()
    }

    /// The count of bytes of pair keys that the phase holds.
    pub fn keys(self) -> usize {
        Online::on(self.0, &[]).channel().pair_keys.len()
    }
}

impl Prepared {
    /// A batch on a task that the test names.
    pub fn on(batch: Batch, task: &Task) -> Self {
        Self { batch, task: task.clone() }
    }
}

impl FourRounds {
    /// The coordinator's share mod P of the round whose messages come next.
    pub fn share(&self) -> &[Fp] {
        &self.follower.last.0
    }
}

impl KeyGen {
    /// The round, and the tag for this place that an echo on a stored share would carry now.
    pub fn stored_tag(&self, to: usize) -> (usize, [u8; 32]) {
        let ch = &self.inner.inner.ch;
        (ch.round, ch.tag(b"stored", ch.me, to, &[]))
    }

    /// The count of points of the key and of values for tags that are left beside the test.
    pub fn left(&self) -> usize {
        let inner = &self.inner.inner;
        let (held, tags) = (inner.held(), inner.extra.0.len() + inner.extra.1.len());
        held.0.len() + held.1.len() + tags + inner.more.0.len() + inner.more.1.len()
    }
}

impl Reshare {
    /// The size of the place of the tag test.
    pub fn test_place(&self) -> usize {
        size_of_val(&self.inner.test)
    }

    /// Counts of values left beside the test or in its dealt list, and of nonzero bytes in keys to be erased.
    pub fn left(&self) -> [usize; 2] {
        let (inner, ch) = (&self.inner, &self.inner.ch);
        let places = if ch.me < ch.group.old.len() { ch.group.size() } else { ch.group.old.len() };
        let keys = ch.session_keys().iter().chain(&ch.pair_keys[..64 * places]).filter(|&&x| x != 0).count();
        let dealt = inner.test.as_ref().map_or(0, |test| test.dealt());
        [inner.held.0.len() + inner.held.1.len() + inner.own.0.len() + inner.own.1.len() + dealt, keys]
    }
}
