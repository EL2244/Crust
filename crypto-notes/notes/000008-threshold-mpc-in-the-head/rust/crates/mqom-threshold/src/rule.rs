//! The paper's three rules for single use.
//!
//! A batch is made under one rule. The parties compare it before presigning, each signer stores it
//! with its seed, and round 1 applies the stored rule. So it cannot differ between signers or
//! change later.

use crate::sharing::Sharing;
use crate::{MALFORMED, PartySet, Sid, members};
use tf_core::shake::tagged_hash;
use tf_net::{Error, Result};

const FORBIDDEN: Error = Error::Refused("the rule for single use does not allow this quorum");

/// What keeps two quorums from consenting to different messages with one presignature. Under every
/// rule a signer also binds the presignature durably to the first message that it consents to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// A quorum has at least `(m + t) / 2` of the `m` signers, so any two share an honest signer.
    Overlap,
    /// The name of the presignature determines the one quorum, of `t` signers, that can use it.
    Allot,
    /// Any `t` signers can sign. **Each caller must first get the message for this presignature
    /// from a log that all signers share and that never changes an entry.**
    External,
}

impl Rule {
    /// All rules, with their names.
    pub const ALL: [(&'static str, Self); 3] =
        [("overlap", Self::Overlap), ("allot", Self::Allot), ("external", Self::External)];

    pub(crate) fn from_byte(byte: u8) -> Result<Self> {
        match byte {
            0 => Ok(Self::Overlap),
            1 => Ok(Self::Allot),
            2 => Ok(Self::External),
            _ => Err(MALFORMED),
        }
    }

    /// Fails unless `quorum` may use presignature `sid`.
    pub(crate) fn check(self, sid: &Sid, sharing: Sharing, quorum: PartySet) -> Result<()> {
        sharing.check(quorum)?;
        if self.allows(sid, sharing, quorum) { Ok(()) } else { Err(FORBIDDEN) }
    }

    fn allows(self, sid: &Sid, sharing: Sharing, quorum: PartySet) -> bool {
        match self {
            Self::Overlap => 2 * quorum.len() >= sharing.holders.len() + sharing.threshold,
            Self::Allot => quorum == allotted(sid, sharing),
            Self::External => true,
        }
    }

    /// A quorum that the rule allows, unless it leaves the choice to the callers.
    pub(crate) fn quorum(self, sid: &Sid, sharing: Sharing) -> Option<PartySet> {
        match self {
            Self::Overlap => Some(sharing.holders),
            Self::Allot => Some(allotted(sid, sharing)),
            Self::External => None,
        }
    }
}

/// The `t` signers with the least hashes. A corrupt party can steer the choice through its nonce,
/// which does no harm: every quorum has an honest member.
fn allotted(sid: &Sid, sharing: Sharing) -> PartySet {
    let signers = members(sharing.holders);
    let mut hashes = Vec::with_capacity(signers.len());
    for i in 0..signers.len() {
        hashes.push(u128::from_be_bytes(tagged_hash("tmqom allotment", &[sid, &[signers[i]]]).bytes()));
    }
    let mut quorum = 0u32;
    for i in 0..signers.len() {
        if rank(&hashes, i) < sharing.threshold {
            quorum |= 1 << signers[i];
        }
    }
    PartySet::from_bytes(quorum.to_le_bytes())
}

/// The number of entries that precede entry `i` in a stable sort.
fn rank(hashes: &[u128], i: usize) -> usize {
    let mut rank = 0;
    for j in 0..hashes.len() {
        if hashes[j] < hashes[i] || (hashes[j] == hashes[i] && j < i) {
            rank += 1;
        }
    }
    rank
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Any two quorums that `Overlap` or `Allot` allows share `t` signers, and so an honest one.
    #[test]
    fn allowed_quorums_share_t_signers() {
        let set = |bits: u32| PartySet::from_bytes(bits.to_le_bytes());
        for (holders, threshold) in (0..128).flat_map(|bits| (2..=7).map(move |t| (set(bits), t))) {
            let sharing = Sharing { holders, threshold };
            for rule in [Rule::Overlap, Rule::Allot] {
                let sid = [holders.to_bytes()[0]; 32];
                let allowed: Vec<_> =
                    (0..128).filter(|&q| rule.check(&sid, sharing, set(q)).is_ok()).collect();
                assert_eq!(allowed.is_empty(), holders.len() < threshold);
                assert!(allowed.iter().all(|q| allowed.iter().all(|r| set(q & r).len() >= threshold)));
                assert!(
                    allowed.is_empty()
                        || rule.check(&sid, sharing, rule.quorum(&sid, sharing).unwrap()).is_ok()
                );
            }
        }
    }

    #[test]
    fn overlapping_quorums_are_as_small_as_possible() {
        for (m, threshold) in (2..=32).flat_map(|m| (2..=m).map(move |t| (m, t))) {
            let sharing = Sharing { holders: PartySet::all(m), threshold };
            let least = (0..=m).find(|&q| Rule::Overlap.check(&[0; 32], sharing, PartySet::all(q)).is_ok());
            assert_eq!(least, Some((m + threshold).div_ceil(2)));
        }
    }

    #[test]
    fn every_quorum_is_allotted_some_presignatures() {
        let sharing = Sharing { holders: PartySet::new([0, 2, 3, 7, 31]), threshold: 3 };
        let quorums = (0..=255).map(|i| allotted(&[i; 32], sharing).to_bytes());
        assert_eq!(quorums.collect::<std::collections::BTreeSet<_>>().len(), 10);
    }
}
