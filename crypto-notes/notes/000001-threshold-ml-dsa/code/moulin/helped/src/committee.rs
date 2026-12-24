//! Committees that name their own bound f, and batches that name their signers.
use moulin_core::hash::{spans, spans_most};
use moulin_majority::committee::{CONTEXT, Committee, Form, KEY, Share, Shared, Task, counted, sized};
use moulin_majority::prepare::place_of;
use moulin_majority::select::Selector;

use crate::deposit::guard_counts;
use crate::tags::{HELD, KEY_EXTRA};

/// The name that each task holds, as the Lean model fixes it.
const VERSION: &[u8] = b"moulin-h-1";
/// The third byte of a committee, which names the protocol and its parameter set.
const PARAMETERS: u8 = 72;

/// The committee of these bytes, if 1 <= f < T, max(T, 2f + 1) <= N <= 128 and its keys are distinct.
pub fn read(bytes: &[u8]) -> Option<Committee> {
    if bytes.len() < 4 || bytes[2] != PARAMETERS || bytes[3] < 1 || bytes[3] >= bytes[0] {
        return None;
    }
    let (f, version) = (bytes[3] as usize, VERSION.to_vec());
    Committee::with(bytes, Form { header: 4, f, version, held: HELD, key_extra: KEY_EXTRA, context: CONTEXT })
}

/// The committee with threshold T, bound f and these keys in the order of indices.
pub fn new(t: u8, f: u8, keys: &[Vec<u8>], context: &[u8; CONTEXT]) -> Option<Committee> {
    if !sized(keys) {
        return None;
    }
    let mut bytes = [t, keys.len() as u8, PARAMETERS, f].to_vec();
    for i in 0..keys.len() {
        bytes.extend_from_slice(&keys[i]);
    }
    bytes.extend_from_slice(context);
    read(&bytes)
}

/// The share of stored bytes, if each part has its form.
pub fn read_share(bytes: &[u8]) -> Option<Share> {
    Share::read_on(bytes, read(spans(&bytes[..Share::intact(bytes)?], 8)?[1].of(bytes))?)
}

/// Whether a committee is one of this protocol. A share serves one protocol alone.
pub(crate) fn ours(committee: &Committee) -> bool {
    committee.form().version == VERSION
}

/// Whether a share is one of this protocol, with all its parts.
pub(crate) fn whole(share: &Share) -> bool {
    let (committee, lengths) = (&share.public.committee, [share.mod_p.len(), share.mod_q.len()]);
    ours(committee) && lengths == HELD && share.pair_keys.len() == KEY * committee.n()
}

/// Whether a list holds an index.
pub(crate) fn lists(indices: &[u8], index: u8) -> bool {
    let mut found = false;
    for i in 0..indices.len() {
        found = found || indices[i] == index;
    }
    found
}

/// The places of the signers and of the least other parties, w in all.
fn holders(set: &[u8], signers: &[u8], w: usize) -> Vec<usize> {
    let (mut places, mut others) = (Vec::new(), 0);
    for i in 0..set.len() {
        if lists(signers, set[i]) {
            places.push(i);
        } else if signers.len() + others < w {
            places.push(i);
            others += 1;
        }
    }
    places
}

/// A batch on the set S, of which T parties are its signers. k and w are as in majority Moulin, and the w holders of a packed
/// batch are the signers and the least other parties.
pub fn batch(on: &Shared, set: &[u8], signers: &[u8], attempts: usize, k: usize, w: usize) -> Option<Task> {
    if !ours(&on.committee) {
        return None;
    }
    let mut task = Task::batch(on, set, attempts, k, w)?;
    let mut inside = signers.len() == on.committee.t() && on.committee.admits(signers);
    for i in 0..signers.len() {
        inside = inside && place_of(&task.group, signers[i]) < set.len();
    }
    if !inside {
        return None;
    }
    let mut parts = task.parts[..6].to_vec();
    parts.push(counted(signers));
    parts.extend_from_slice(&task.parts[6..]);
    if k > 0 {
        task.group.holders = holders(set, signers, w);
    }
    (task.parts, task.extra) = (parts, guard_counts(attempts, signers.len()));
    Some(task)
}

/// The batch that these bytes ask for on this sharing.
pub fn read_batch(bytes: &[u8], on: &Shared) -> Option<Task> {
    let parts = spans_most(bytes, 9)?;
    if parts.len() < 8 {
        return None;
    }
    let (attempts, set, signers) = (parts[2].of(bytes), parts[4].of(bytes), parts[6].of(bytes));
    let shape = if parts.len() == 9 { parts[7].of(bytes).to_vec() } else { [0, 0].to_vec() };
    if attempts.len() != 1 || set.is_empty() || signers.is_empty() || shape.len() != 2 {
        return None;
    }
    let task =
        batch(on, &set[1..], &signers[1..], attempts[0] as usize, shape[0] as usize, shape[1] as usize)?;
    if task.write() == bytes { Some(task) } else { None }
}

/// The indices of the signers of a batch.
pub fn signers(task: &Task) -> Vec<u8> {
    task.parts[6][1..].to_vec()
}

/// The hash of a committee and the name of a sharing.
pub(crate) type Named = (Vec<u8>, Vec<u8>);

/// Both as the task of a batch gives them.
pub(crate) fn named(task: &Task) -> Named {
    (task.parts[3].clone(), task.parts[5].clone())
}

/// T signers among the picked parties: first those not in the queue of silent parties, then from its front.
pub fn pick_signers(selector: &Selector, picked: &[u8], t: usize) -> Vec<u8> {
    let (queue, mut first, mut signers) = (selector.queue(), Vec::new(), Vec::new());
    for i in 0..picked.len() {
        if !lists(queue, picked[i]) {
            first.push(picked[i]);
        }
    }
    for i in 0..queue.len() {
        if lists(picked, queue[i]) {
            first.push(queue[i]);
        }
    }
    first.truncate(t);
    for i in 0..picked.len() {
        if lists(&first, picked[i]) {
            signers.push(picked[i]);
        }
    }
    signers
}
