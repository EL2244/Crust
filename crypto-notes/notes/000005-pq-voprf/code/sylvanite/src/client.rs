//! The recommended client: one server, one suite. It holds the first key of a list and keeps the limit on
//! failed sessions (SPEC.md 9.2, 10.4). The logic is in code/bridge/src/holder.rs; this file does its I/O.

use crate::scheme::{Dispatch, Entropy, Key, Source, State};
use crate::{Coins, Output, Suite, Validated};
use alloc::vec::Vec;
use core::{fmt, marker::PhantomData};
use sylvanite_bridge::holder::{self, Call, Holder, Reply, Turn, Why};
use sylvanite_core::error::Rand;
use sylvanite_ct::guard::guarded;
use zeroize::Zeroizing;

/// Holds the record of a server, for all its suites. Nobody else may read, write, roll back or erase it.
pub trait Store {
    /// Waits for other writers, and excludes them until `release`. False if that fails.
    fn lock(&mut self) -> bool;
    /// The record, empty if there is none yet. None if it cannot be read, or exists and is empty.
    fn read(&mut self) -> Option<Vec<u8>>;
    /// Replaces the record atomically if it is still `old`. True if that was done and is durable.
    fn swap(&mut self, old: &[u8], new: &[u8]) -> bool;
    /// Called only after a `lock` that returned true.
    fn release(&mut self);
}

/// Forgets the count with the process. For devices without storage.
#[derive(Default)]
pub struct MemoryStore(Vec<u8>);

impl Store for MemoryStore {
    fn lock(&mut self) -> bool {
        true
    }
    fn release(&mut self) {}
    fn read(&mut self) -> Option<Vec<u8>> {
        Some(self.0.clone())
    }
    fn swap(&mut self, old: &[u8], new: &[u8]) -> bool {
        let same = self.0 == old;
        if same {
            self.0 = new.to_vec();
        }
        same
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ClientError {
    /// The key was refused.
    Key,
    /// The key is not loaded, the list is not trusted, or the job is not open in this client.
    Unknown,
    /// The number or length of the inputs, or the tag, is not allowed.
    Input,
    /// Too many responses have failed in this period or client, or 64 jobs are open. A job stays open.
    Limit,
    /// The record could not be read or written. A job stays open.
    Store,
    /// Blinding or the generator failed.
    Blind,
    /// The response was refused, which counts.
    Verify,
}

impl fmt::Display for ClientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

impl core::error::Error for ClientError {}

impl From<Why> for ClientError {
    fn from(e: Why) -> Self {
        match e {
            Why::Key => ClientError::Key,
            Why::Unknown => ClientError::Unknown,
            Why::Input => ClientError::Input,
            Why::Limit => ClientError::Limit,
            Why::Store => ClientError::Store,
            Why::Blind => ClientError::Blind,
            Why::Verify => ClientError::Verify,
        }
    }
}

/// An open session of the client that made it. It keeps its place, one of 64, until it is finalized or cancelled.
#[must_use]
pub struct Job(u64);

/// No key or response has 2^20 bytes. A longer string is refused as an empty one.
fn bounded(b: &[u8]) -> Vec<u8> {
    if b.len() < 1 << 20 { b.to_vec() } else { Vec::new() }
}

/// For calls that draw nothing.
struct Dry;

impl Rand for Dry {
    fn draw(&mut self, _: usize) -> Option<Vec<u8>> {
        None
    }
}

/// At most `limit` responses (1024 or fewer) fail in a period of so many seconds, and `burst` in one client.
/// All clients must use the same values, with `burst` well below `limit`.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub limit: u64,
    pub burst: u64,
    pub period: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { limit: 8, burst: 2, period: 86400 }
    }
}

/// Of other clients on its record it shows only whether the limit is reached. It adds at most `burst` to the count in a
/// period, so k clients show a server whether the count was within k times `burst` of the limit.
pub struct Client<S: Suite, T: Store> {
    holder: Holder<Key, State>,
    store: T,
    suite: PhantomData<fn() -> S>,
}

impl<S: Suite, T: Store> Client<S, T> {
    fn new(store: T, l: Limits, trusted: bool, list: Vec<Vec<u8>>) -> Option<Self> {
        holder::new::<Dispatch>(S::ID, l.limit, l.burst, l.period, trusted, &list).map(|holder| Client { holder, store, suite: PhantomData })
    }

    /// `list` must be the same for all clients (SPEC.md 11); only its first reference is used. Each client validates
    /// the key. None if the limits are not allowed or the list is empty.
    pub fn open(store: T, limits: Limits, list: &[&[u8]]) -> Option<Self> {
        Self::new(store, limits, false, list.iter().map(|r| r.to_vec()).collect())
    }

    /// The same for a list whose maker has validated the keys, so that short forms load.
    pub fn open_trusted(store: T, limits: Limits, list: &[Validated<&[u8]>]) -> Option<Self> {
        Self::new(store, limits, true, list.iter().map(|r| r.0.to_vec()).collect())
    }

    /// The strings and outputs of the reply.
    fn run(&mut self, record: Option<Vec<u8>>, call: Call, rng: &mut impl Rand) -> Result<(Vec<u8>, Vec<Output>), ClientError> {
        let mut old = record.clone().unwrap_or_default();
        let mut turn = guarded(|| holder::begin::<Dispatch, _>(&mut self.holder, record, call, rng));
        let reply = loop {
            match turn {
                Turn::End(reply) => break reply,
                Turn::Save(record) => {
                    let saved = self.store.swap(&old, &record);
                    old = record;
                    turn = guarded(|| holder::resume::<Dispatch>(&mut self.holder, saved));
                }
            }
        };
        match reply {
            Reply::Key(short) => Ok((short.unwrap_or_default(), Vec::new())),
            Reply::Request(request) => Ok((request, Vec::new())),
            Reply::Outputs(all) => Ok((Vec::new(), guarded(|| Zeroizing::new(all).iter().map(|x| Output::new(*x)).collect()))),
            Reply::Done => Ok((Vec::new(), Vec::new())),
            Reply::Fail(e) => Err(e.into()),
        }
    }

    /// Checks the key. Returns its short form if the list is trusted and the key was not loaded, else nothing.
    pub fn validate(&mut self, pk: &[u8]) -> Result<Vec<u8>, ClientError> {
        self.run(None, Call::Validate(bounded(pk)), &mut Dry).map(|r| r.0)
    }

    /// Loads a short form, if the list is trusted.
    pub fn load(&mut self, short: &[u8]) -> Result<(), ClientError> {
        self.run(None, Call::Load(bounded(short)), &mut Dry).map(|_| ())
    }

    /// The request to send. `now` is the clock in seconds; each later period gives a new limit.
    pub fn blind<R: Coins>(&mut self, inputs: &[&[u8]], info: &[u8], now: u64, rng: &mut R) -> Result<(Vec<u8>, Job), ClientError> {
        // A random number names the job, so none repeats or serves another client.
        let job = guarded(|| {
            let mut job = [0; 8];
            rng.fill(&mut job).map(|()| {
                // Public: it names the job and says nothing of it.
                sylvanite_ct::public_slice(&job);
                u64::from_le_bytes(job)
            })
        });
        let job = job.map_err(|_| ClientError::Blind)?;
        let inputs = guarded(|| inputs.iter().map(|x| x.to_vec()).collect());
        let record = self.store.read();
        self.run(record, Call::Blind(job, info.to_vec(), inputs, now), &mut Source(rng)).map(|r| (r.0, Job(job)))
    }

    /// One output per input, in order.
    pub fn finalize(&mut self, job: &Job, response: &[u8], now: u64) -> Result<Vec<Output>, ClientError> {
        // The only call that writes.
        let locked = self.store.lock();
        let record = if locked { self.store.read() } else { None };
        let r = self.run(record, Call::Finalize(job.0, bounded(response), now), &mut Dry);
        if locked {
            self.store.release();
        }
        r.map(|r| r.1)
    }

    /// Gives up an open session.
    pub fn cancel(&mut self, job: Job) -> Result<(), ClientError> {
        self.run(None, Call::Cancel(job.0), &mut Dry).map(|_| ())
    }

    /// Ends the client and its open sessions.
    pub fn into_store(self) -> T {
        self.store
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_end_below_two_to_the_20() {
        assert_eq!([(1 << 20) - 1, 1 << 20].map(|n| bounded(&alloc::vec![0; n]).len()), [(1 << 20) - 1, 0]);
        assert_eq!(Dry.draw(0), None);
    }
}
