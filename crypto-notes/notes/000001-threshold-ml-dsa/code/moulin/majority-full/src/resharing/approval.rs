//! Stores the approvals of resharings that the operators give a party, and the checks that `Test::TaskForm`
//! makes on a resharing task. Section 11 of specs/moulin-majority.md requires that each old and each new party
//! approve the pair of committees and the key.
use std::collections::BTreeMap;
use std::sync::Arc;

use crate::fips::PublicKey;
use crate::hash::Digest;
use crate::key_share::{Committee, Report, key_hash};
use crate::task::Task;

/// What the operators give a new party for a resharing, beside the name of the stored sharing: the old and
/// new committees and the public key.
#[derive(Clone)]
pub struct Joining {
    pub old: Committee,
    pub new: Committee,
    pub key: Arc<PublicKey>,
}

/// The name of a stored sharing and the hash of a new committee.
type Pair = (Digest, Digest);

/// Each approval covers one pair of a stored sharing and a new committee, for a number of runs. A member on
/// both committees runs two signers, each with its own host key and approval.
#[derive(Default)]
pub struct Approvals {
    old: BTreeMap<Pair, (Committee, u64)>,
    new: BTreeMap<Pair, (Joining, u64)>,
}

/// A later approval adds its runs to those that are left.
fn add<T>(approved: &mut BTreeMap<Pair, (T, u64)>, pair: Pair, values: T, runs: u64) {
    let left = runs_of(approved, &pair);
    approved.insert(pair, (values, left.saturating_add(runs)));
}

/// The runs left for a pair, or zero if it has no approval.
fn runs_of<T>(approved: &BTreeMap<Pair, (T, u64)>, pair: &Pair) -> u64 {
    match approved.get(pair) {
        Some(earlier) => earlier.1,
        None => 0,
    }
}

fn spend<T>(approved: &mut BTreeMap<Pair, (T, u64)>, pair: &Pair) {
    if let Some(earlier) = approved.get_mut(pair) {
        earlier.1 = earlier.1.saturating_sub(1);
    }
}

/// Whether an earlier approval stands on this old committee and this key.
fn same_file(first: &Joining, old: &Committee, key: &PublicKey) -> bool {
    first.old.hash() == old.hash() && key_hash(&first.key) == key_hash(key)
}

fn pair(task: &Task) -> Option<Pair> {
    Some((task.key_share?, task.new?))
}

impl Approvals {
    /// Takes an old party's approval to reshare the stored sharing `key_share` to the committee encoded in
    /// `new`, for `runs` runs, and returns whether it was taken. An unreadable committee or zero runs is
    /// refused.
    pub fn reshare(&mut self, key_share: &Digest, new: &[u8], runs: u64) -> bool {
        let Some(new) = Committee::read(new) else { return false };
        if runs == 0 {
            return false;
        }
        add(&mut self.old, (*key_share, new.hash()), new, runs);
        true
    }

    /// Takes a new party's approval, for `runs` runs, to receive the stored sharing that `report` names on
    /// the old committee, and returns whether it was taken. Both committees must read and share one title,
    /// and the report must stand on the old committee.
    pub fn join(&mut self, report: &[u8], old: &[u8], new: &[u8], runs: u64) -> bool {
        let Some(old) = Committee::read(old) else { return false };
        let Some(new) = Committee::read(new) else { return false };
        if !(runs > 0 && old.title() == new.title()) {
            return false;
        }
        let Some(Report { name, key, .. }) = Report::on(&old, report) else { return false };
        let pair = (name, new.hash());
        // Of two reports that differ under one name, one is false. So while runs of the first approval are
        // left, an approval toward the same new committee on another old committee or key is refused.
        if let Some(first) = self.new.get(&pair) {
            if !(first.1 == 0 || same_file(&first.0, &old, &key)) {
                return false;
            }
        }
        add(&mut self.new, pair, Joining { old, new, key: Arc::new(key) }, runs);
        true
    }

    /// The runs left to reshare this stored sharing to the committee of this hash, at the old party and at
    /// the new one.
    pub fn left(&self, key_share: &Digest, new: &Digest) -> [u64; 2] {
        let pair = (*key_share, *new);
        [runs_of(&self.old, &pair), runs_of(&self.new, &pair)]
    }

    /// The new committee to which an old party may reshare the task's stored sharing.
    pub fn reshared_to(&self, task: &Task) -> Option<Committee> {
        Some(self.old.get(&pair(task)?)?.0.clone())
    }

    /// What a new party holds for the task.
    pub fn joined(&self, task: &Task) -> Option<Joining> {
        Some(self.new.get(&pair(task)?)?.0.clone())
    }

    /// The runs left for the task, at the new party or at the old one.
    pub fn runs(&self, task: &Task, new: bool) -> u64 {
        match pair(task) {
            Some(pair) if new => runs_of(&self.new, &pair),
            Some(pair) => runs_of(&self.old, &pair),
            None => 0,
        }
    }

    /// Spends one run for the task, at the new party or at the old one.
    pub fn spend(&mut self, task: &Task, new: bool) {
        match pair(task) {
            Some(pair) if new => spend(&mut self.new, &pair),
            Some(pair) => spend(&mut self.old, &pair),
            None => {}
        }
    }
}

/// What `Test::TaskForm` checks at each party of a resharing beyond the checks of all runs: the task asks for
/// no attempts, the new committee has the higher order number and the same title, and the task names the key.
pub fn in_order(task: &Task, old: &Committee, new: &Committee, key: &PublicKey) -> bool {
    old.precedes(new) && task.attempts == 0 && task.names(&key_hash(key))
}
