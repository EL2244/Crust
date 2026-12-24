//! Three examples of a rule against reusing a presignature. The protocol does not depend on the rule,
//! but all signers must follow the same one for any one presignature.

use tf_net::{Error, Result};
use tf_threshold::potluck::{self, Order};
use tf_threshold::{KeyShare, PartySet, Sid, Store};

/// The names of the rules.
pub const RULES: [(&str, Rule); 3] =
    [("overlap", Rule::Overlap), ("allot", Rule::Allot), ("external", Rule::External)];

/// The complaint when no rule is configured. There is no default, since the choice is the deployment's.
pub const MISSING: &str = "reuse-rule is missing; see 'tfaest help'";

/// How the signers keep a presignature from being used for two messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// Quorums are so large that any two share an honest signer.
    Overlap,
    /// Each presignature is allotted to one set of `t` signers, which follows from its name.
    Allot,
    /// The operators see to it, for instance with a log. Any `t` signers can use any presignature.
    External,
}

impl Rule {
    /// The number of members of `pool` that sign together.
    pub fn quorum_size(self, pool: PartySet, threshold: usize) -> usize {
        if self == Self::Overlap { (pool.len() + threshold).div_ceil(2) } else { threshold }
    }

    /// The quorum that signs with `sid` if the operator names none.
    pub fn default_quorum(self, key: &KeyShare, store: &dyn Store, sid: Sid) -> Result<Option<PartySet>> {
        let pool = potluck::pool(key, store, sid)?;
        Ok(match self {
            Self::Overlap => Some(pool),
            Self::Allot => Some(allotted(&sid, pool, key.threshold())),
            Self::External => None,
        })
    }

    /// Fails unless this signer may answer round 1 for `order`.
    pub fn check(self, key: &KeyShare, store: &dyn Store, order: &Order) -> Result<()> {
        let pool = potluck::pool(key, store, order.sid)?;
        let allowed = match self {
            Self::Allot => order.quorum == allotted(&order.sid, pool, key.threshold()),
            _ => order.quorum.len() >= self.quorum_size(pool, key.threshold()),
        };
        allowed.then_some(()).ok_or(Error::Refused("the rule against reuse does not allow this quorum"))
    }
}

/// The quorum of presignature `sid` under [`Rule::Allot`]. All quorums get about the same number of
/// presignatures, unless a corrupt party steers the names by choosing its nonce last.
pub fn allotted(sid: &Sid, pool: PartySet, threshold: usize) -> PartySet {
    let binomial =
        |n: usize, k| (0..k).fold(1, |product, i| product * n.saturating_sub(i) as u64 / (i as u64 + 1));
    let mut rank = u64::from_le_bytes(sid.as_chunks().0[0]) % binomial(pool.len(), threshold);
    let mut members = Vec::new();
    for (position, member) in pool.iter().enumerate() {
        let Some(others) = threshold.checked_sub(members.len() + 1) else { break };
        // The quorums that contain this member come first.
        match rank.checked_sub(binomial(pool.len() - position - 1, others)) {
            Some(rest) => rank = rest,
            None => members.push(member),
        }
    }
    PartySet::new(members)
}

#[cfg(test)]
#[test]
fn every_quorum_is_allotted_its_part() {
    let pool = PartySet::new([1, 2, 4, 7, 9, 30, 31]);
    let quorums: Vec<_> = (0..35)
        .map(|rank| allotted(&std::array::from_fn(|i| if i == 0 { rank } else { 0 }), pool, 4))
        .collect();
    for (i, quorum) in quorums.iter().enumerate() {
        assert!(quorum.len() == 4 && quorum.is_subset(pool) && !quorums[..i].contains(quorum));
    }
    assert_eq!(quorums[1], PartySet::new([1, 2, 4, 9]));
    assert_eq!(allotted(&[255; 32], PartySet::all(32), 16).len(), 16);
}

#[cfg(test)]
#[test]
fn overlapping_quorums_are_the_smallest_that_always_share_an_honest_signer() {
    for (parties, threshold) in (2..=32).flat_map(|parties| (2..=parties).map(move |t| (parties, t))) {
        let common = |size: usize| (2 * size).saturating_sub(parties);
        let size = Rule::Overlap.quorum_size(PartySet::all(parties), threshold);
        assert!(common(size) >= threshold && common(size - 1) < threshold);
    }
}
