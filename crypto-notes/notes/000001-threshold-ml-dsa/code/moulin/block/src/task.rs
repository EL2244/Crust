//! The task of a block. It has the parts of a batch's task with the kind 5, so the session's name fixes the program,
//! the engine's constants and the parameter set. moulin-mpc's Task knows kinds 1 to 3, and holds this one as a batch.
use moulin_mpc::channel::{Channel, Landed};
use moulin_mpc::error::{Abort, check};
use moulin_mpc::hash::{encode_owned, hash, hash_owned, spans};
use moulin_mpc::labels::{SID, VIEW};
use moulin_mpc::task::Task;
use moulin_unaided::NAME;

/// The kind byte of a block, and that of a batch.
const KIND: u8 = 5;
const BATCH: u8 = 2;
/// No task is longer: one on 128 signers has 410 bytes.
const LONGEST: usize = 512;

/// The parts that sid and the nonces hash.
pub fn parts(task: &Task) -> Vec<Vec<u8>> {
    let mut parts = task.parts();
    parts[1] = vec![KIND];
    parts
}

/// The bytes that the coordinator sends.
pub fn write(task: &Task) -> Vec<u8> {
    encode_owned(&parts(task)).to_vec()
}

/// C1: the task of these bytes, if they have the form of a batch's task and the kind 5. It gives the signers and the
/// name of the sharing, and holds the kind of a batch.
pub fn admit(bytes: &[u8]) -> Result<Task, Abort> {
    check(Abort::Task, bytes.len() <= LONGEST)?;
    let spans = match spans(bytes, 6) {
        Some(spans) => spans,
        None => return Err(Abort::Task),
    };
    check(Abort::Task, spans[1].of(bytes).len() == 1 && spans[1].of(bytes)[0] == KIND)?;
    let mut parts = Vec::with_capacity(6);
    for i in 0..6 {
        parts.push(spans[i].of(bytes).to_vec());
    }
    parts[1] = vec![BATCH];
    Task::admit(NAME, &encode_owned(&parts))
}

/// After round 0: sid on the task of kind 5 and the listed nonces, and the digest that takes in this reply. They replace
/// what the channel formed on the kind of a batch, which nothing has read.
pub fn name(channel: &mut Channel, task: &Task, nonces: &Landed) {
    let (mut all, listed) = (parts(task), nonces.common(0));
    for i in 0..listed.len() / 64 {
        all.push(listed[64 * i..64 * (i + 1)].to_vec());
    }
    channel.sid = hash_owned(SID, &all);
    channel.digest = hash(VIEW, &[&channel.sid, nonces.all_common()]);
}
