//! The batch on the nonce of majority Moulin that follows a failed set. Beside blocks it has one form: unpacked, with four
//! attempts. No call counts these batches, so the caller counts each as one block.
#![allow(clippy::result_large_err)]
use moulin_majority::committee::{KEY, Share, Task};
use moulin_majority::prepare::Prepare;
use moulin_majority::{Abort, require};

/// The task that these bytes ask of a share, which must hold its pair keys.
pub fn admit(share: &Share, bytes: &[u8]) -> Result<Task, Abort> {
    let committee = &share.public.committee;
    require(committee.is_own() && share.pair_keys.len() == KEY * committee.n(), Abort::Task)?;
    let task = Task::read_batch(bytes, &share.public).ok_or(Abort::Task)?;
    require(task.group.k == 0 && task.attempts == 4, Abort::Task)?;
    Ok(task)
}

/// Starts the batch with the sealed layer off. The duties are those of batch::start_unsealed.
pub fn start_unsealed(share: &Share, task: &[u8], seed: &[u8; 64]) -> Result<(Prepare, Vec<u8>), Abort> {
    Prepare::start_on(share, admit(share, task)?, seed)
}
