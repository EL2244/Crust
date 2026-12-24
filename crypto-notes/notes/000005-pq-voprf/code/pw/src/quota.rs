//! Two token buckets per name. Each is stored as the time at which it is full again.

use crate::fail::{Error, check};
use crate::hashing::frame;
use crate::gate::Budget;
use alloc::vec::Vec;

/// At most `burst` units at once, and one more every `every_ms` milliseconds.
#[derive(Clone, Copy, Debug)]
pub struct Rate {
    pub burst: u64,
    pub every_ms: u64,
}

fn times(a: u64, b: u64) -> u64 {
    match a.checked_mul(b) {
        Some(x) => x,
        None => u64::MAX,
    }
}

/// The time at which the bucket is full again after `n` more units, and the wait if they are not there.
fn bucket(r: Rate, old: u64, n: u64, now: u64) -> (u64, u64) {
    let from = if old > now { old } else { now };
    let new = from.saturating_add(times(n, r.every_ms));
    (new, new.saturating_sub(now.saturating_add(times(r.burst, r.every_ms))))
}

pub fn charge(r: [Rate; 2], old: [u64; 2], n: u64, now: u64) -> Result<[u64; 2], Error> {
    let (a, wa) = bucket(r[0], old[0], n, now);
    let (b, wb) = bucket(r[1], old[1], n, now);
    let wait = if wa > wb { wa } else { wb };
    if wait == 0 {
        Ok([a, b])
    } else {
        Err(Error::Limited(wait / 1000 + if wait % 1000 > 0 { 1 } else { 0 }))
    }
}

/// The buckets by name. A call of the service uses one name, and no other caller changes that entry until it ends.
pub trait Table {
    /// The entry, zero if there is none, and whether there is no room for it.
    fn read(&mut self, id: &[u8]) -> ([u64; 2], bool);
    /// Stores the entry durably if `commit`.
    fn write(&mut self, id: &[u8], new: [u64; 2], commit: bool) -> Result<(), Error>;
}

/// Asks for `n` units of the name's quota, and takes them if `commit`.
pub fn spend<T: Table>(
    t: &mut T,
    r: [Rate; 2],
    name: &[u8],
    now: u64,
    n: u64,
    commit: bool,
) -> Result<(), Error> {
    let id = frame(b"quota").put(name).hash(16);
    let (old, full) = t.read(&id);
    let new = charge(r, old, n, now)?;
    check(Error::Limited(60), !full)?;
    t.write(&id, new, commit)
}

/// The quota of one name at one time.
pub struct Allowance<T> {
    pub table: T,
    pub rates: [Rate; 2],
    pub name: Vec<u8>,
    pub now: u64,
}

impl<T: Table> Budget for Allowance<T> {
    fn take(&mut self, n: u64, commit: bool) -> Result<(), Error> {
        spend(&mut self.table, self.rates, &self.name, self.now, n, commit)
    }
}
