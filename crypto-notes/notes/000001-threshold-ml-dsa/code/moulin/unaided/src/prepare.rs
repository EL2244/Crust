//! The calls that expand what a session reads of the common reference string. Only parties that compute need them,
//! and a second call on the same values does nothing.
use crate::channel::Channel;
use crate::committee::Committee;
use crate::crs::Crs;
use crate::error::{Abort, check};
use crate::layout::Layout;
use crate::placement::Placement;
use crate::share::GroupKey;
use crate::task::batch_size;

/// Whether the signers are a quorum of the committee that holds the key. So a list from a task takes no more memory
/// than the committee as a whole.
pub fn quorum(committee: &Committee, key: &GroupKey, signers: &[u8]) -> bool {
    committee.is_quorum(signers) && key.committee == committee.hash()
}

/// Whether the caller's reference string still holds what this session reads. The coordinator reads none of it.
pub fn expanded(crs: &Crs, channel: &Channel, layout: &Layout) -> bool {
    !channel.is_party || crs.holds(channel.crs_seed, &channel.parties.signers, layout)
}

/// The expansions of the reference string that this crate's sessions read.
pub trait Prepare {
    /// Expands what a key generation on this committee reads.
    fn prepare_keygen(&mut self, committee: &Committee) -> Result<(), Abort>;

    /// Expands what a batch of this many attempts reads, if the signers are a quorum of the key's committee.
    fn prepare_batch(
        &mut self,
        committee: &Committee,
        key: &GroupKey,
        signers: &[u8],
        attempts: u8,
    ) -> Result<(), Abort>;

    /// Expands what a resharing reads, if the signers are a quorum of the key's committee.
    fn prepare_reshare(&mut self, committee: &Committee, key: &GroupKey, signers: &[u8])
    -> Result<(), Abort>;
}

impl Prepare for Crs {
    fn prepare_keygen(&mut self, committee: &Committee) -> Result<(), Abort> {
        let params = committee.key_params(committee.threshold())?;
        self.expand_for(None, &committee.indices(), Placement::keygen(params.key).layout());
        Ok(())
    }

    fn prepare_batch(
        &mut self,
        committee: &Committee,
        key: &GroupKey,
        signers: &[u8],
        attempts: u8,
    ) -> Result<(), Abort> {
        check(Abort::Task, quorum(committee, key, signers) && batch_size(attempts as usize))?;
        self.expand_for(Some(key.crs_seed), signers, Placement::batch(attempts as usize).layout());
        Ok(())
    }

    fn prepare_reshare(
        &mut self,
        committee: &Committee,
        key: &GroupKey,
        signers: &[u8],
    ) -> Result<(), Abort> {
        check(Abort::Task, quorum(committee, key, signers))?;
        self.expand_for(Some(key.crs_seed), signers, Placement::reshare().layout());
        Ok(())
    }
}
