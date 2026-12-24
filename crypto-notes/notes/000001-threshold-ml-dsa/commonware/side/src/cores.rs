//! The calls into the cores of the root that read or write their fields, and the disk.

use crate::ext::{Done, Work};
use moulin_core::fips::{LEN_K, Matrix, PublicKey};
use moulin_core::pack::{Vector, fits, len, read_values, write_values};
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Preparing, Turn};
use moulin_majority::group::Group;
use moulin_majority::prepare::Prepare;
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::Batch;
use moulin_majority::{Abort, Step};
use zeroize::Zeroizing;

/// The call that replaces a part's state on disk, whole or not at all, and leaves no older copy.
pub type Store = Box<dyn FnMut(&[u8]) + Send>;

pub struct Disk(Store);

impl Disk {
    pub fn new(store: Store) -> Self {
        Self(store)
    }

    pub fn put(&mut self, state: &[u8]) {
        (self.0)(state);
    }

    /// Each later write panics.
    pub fn close(&mut self) {
        self.0 = Box::new(|_| panic!("a part that refused its state must not overwrite it"));
    }
}

/// The seed of the matrix and the vector t.
pub fn write_key(key: &PublicKey) -> Vec<u8> {
    [&key.matrix().rho()[..], &write_values(key.t())].concat()
}

pub fn t_bytes() -> usize {
    len(&[Vector::values_q(LEN_K)])
}

pub fn t_fits(t: &[u8]) -> bool {
    fits(&[Vector::values_q(LEN_K)], t)
}

/// The key of a vector t that fits.
pub fn read_key(rho: &[u8; 32], t: &[u8]) -> PublicKey {
    PublicKey::new(Matrix::expand(rho), read_values(t))
}

pub fn public(share: &Share) -> &Shared {
    &share.public
}

pub fn index(share: &Share) -> u8 {
    share.index
}

pub fn write_share(share: &Share) -> Zeroizing<Vec<u8>> {
    share.write().to_vec().into()
}

pub fn group(task: &Task) -> &Group {
    &task.group
}

pub fn attempts(task: &Task) -> usize {
    task.attempts
}

/// The indices of the old parties.
pub fn olds(group: &Group) -> &[u8] {
    &group.old
}

/// The indices of the parties that hold the outputs.
pub fn holders(group: &Group) -> Vec<u8> {
    group.points(&group.holders)
}

pub fn silent(silent: Vec<u8>) -> Findings {
    Findings { silent, ..Findings::default() }
}

pub fn disputed(found: &Findings) -> bool {
    !found.disputes.is_empty()
}

/// The set of the next batch, with the shape of its packing if it packs. It may hold holders beyond `linked`.
pub fn pick(selector: &mut Selector, linked: &[u8], packs: bool) -> Option<(Vec<u8>, usize, usize)> {
    let pick = selector.pick(linked)?;
    Some(if packs { selector.widen(&pick) } else { (pick.parties, 0, 0) })
}

pub fn prepare(on: &Shared, task: Task, salts: [[u8; 64]; 2]) -> (Box<Preparing>, Vec<u8>) {
    let (desk, bytes) = Preparing::start_on(on, task, salts);
    (Box::new(desk), bytes)
}

pub fn desk_group(desk: &Preparing) -> &Group {
    desk.group()
}

#[allow(clippy::result_large_err)]
pub fn desk_round(desk: &mut Preparing, replies: &[Option<Vec<u8>>]) -> Result<Turn<Batch>, Failure> {
    desk.round(replies)
}

pub fn start(share: &Share, task: &[u8], seed: &[u8; 64]) -> Option<(Prepare, Vec<u8>)> {
    Prepare::start(share, task, seed).ok()
}

pub fn round(prepare: &mut Prepare, reply: &[u8]) -> Result<Step<Option<Box<Batch>>>, Abort> {
    Ok(match prepare.round(reply)? {
        Step::Send(message) => Step::Send(message),
        Step::Done(batch, message) => Step::Done(batch.map(Box::new), message),
    })
}

pub fn disclose(prepare: Prepare) -> Option<Vec<u8>> {
    prepare.disclose()
}

/// The replay of a failed batch, whose result names the step of the session.
pub fn replay(step: u64, desk: Box<Preparing>, replies: Vec<Option<Vec<u8>>>) -> Work {
    Work::new(move || (step, desk.identify(&replies)))
}

pub fn replayed(done: Done) -> Option<(u64, Findings)> {
    done.take().ok()
}

#[cfg(test)]
mod tests {
    /// The lengths that the models in Lean fix.
    #[test]
    fn lengths() {
        assert_eq!((super::t_bytes(), moulin_majority::committee::KEM_KEY), (4416, 1568));
    }
}
