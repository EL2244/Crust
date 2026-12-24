//! The record of spent tokens.

use crate::error::Error;
use crate::table::{self, Table};
use alloc::vec::Vec;

/// Durable storage: a log of nonces for each expiry time, and marks. Each call returns true only once its effect
/// will survive a crash. After false the effect may or may not have taken place, and nothing else has changed.
pub trait Disk {
    /// Adds a record to the log.
    fn append(&mut self, expires: u64, nonce: &[u8; 32]) -> bool;
    /// Removes the log, if there is one.
    fn remove(&mut self, expires: u64) -> bool;
    fn mark(&mut self, t: u64) -> bool;
    fn unmark(&mut self, t: u64) -> bool;
}

/// Records outlive their expiry by this many seconds, so that a clock set back a little refuses no token.
pub const MARGIN: u64 = 3600;
/// The most expiry times at once.
pub const MAX_LOGS: usize = 4096;

/// A log with expiry time 0 is a free slot.
pub struct Log {
    pub expires: u64,
    pub nonces: Table,
}

pub struct Spent {
    pub key: [u8; 32],
    /// Records with this expiry time or an earlier one may have been dropped.
    pub dropped: u64,
    pub logs: Vec<Log>,
}

pub fn new(key: [u8; 32]) -> Spent {
    Spent { key, dropped: 0, logs: Vec::new() }
}

/// At start: once for each mark on the disk.
pub fn load_mark(s: &mut Spent, t: u64) {
    if t > s.dropped {
        s.dropped = t;
    }
}

/// At start: once for each log on the disk, with its bytes. A part of a record at the end is ignored.
/// After false the store must not be used.
pub fn load_log(s: &mut Spent, expires: u64, bytes: &[u8]) -> bool {
    if s.logs.len() >= MAX_LOGS {
        return false;
    }
    let mut nonces = table::new(s.key);
    let mut ok = true;
    let mut i = 0;
    while ok && i < bytes.len() / 32 {
        let mut x = [0; 32];
        x.copy_from_slice(&bytes[32 * i..32 * i + 32]);
        ok = table::push(&mut nonces, &x);
        i += 1;
    }
    s.logs.push(Log { expires, nonces });
    ok
}

/// The latest expiry time that lies MARGIN or more in the past, or 0.
fn latest_expired(logs: &[Log], now: u64) -> u64 {
    let mut top = 0;
    let mut i = 0;
    while i < logs.len() {
        let t = logs[i].expires;
        if t.saturating_add(MARGIN) <= now && t > top {
            top = t;
        }
        i += 1;
    }
    top
}

/// Frees the logs that the mark covers. One that cannot be removed stays for the next call.
fn sweep<D: Disk>(s: &mut Spent, disk: &mut D) {
    let mut i = 0;
    while i < s.logs.len() {
        let t = s.logs[i].expires;
        if t != 0 && t <= s.dropped {
            if disk.remove(t) {
                s.logs[i] = Log { expires: 0, nonces: table::new(s.key) };
            }
        }
        i += 1;
    }
}

/// The mark is durable before any log is removed.
fn drop_old<D: Disk>(s: &mut Spent, disk: &mut D, now: u64) -> bool {
    let top = latest_expired(&s.logs, now);
    let before = s.dropped;
    if top > before {
        if !disk.mark(top) {
            return false;
        }
        s.dropped = top;
        if before != 0 {
            disk.unmark(before);
        }
    }
    sweep(s, disk);
    true
}

fn holds(logs: &[Log], nonce: &[u8; 32]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < logs.len() {
        found = table::find(&logs[i].nonces, nonce).is_some();
        i += 1;
    }
    found
}

/// The index of the first log with this expiry time, or the number of logs.
fn position(logs: &[Log], expires: u64) -> usize {
    let mut i = 0;
    while i < logs.len() && logs[i].expires != expires {
        i += 1;
    }
    i
}

/// The index of a log for this expiry time, new if need be.
fn slot(s: &mut Spent, expires: u64) -> Option<usize> {
    let i = position(&s.logs, expires);
    if i < s.logs.len() {
        return Some(i);
    }
    let free = position(&s.logs, 0);
    if free < s.logs.len() {
        s.logs[free].expires = expires;
        Some(free)
    } else if free < MAX_LOGS {
        s.logs.push(Log { expires, nonces: table::new(s.key) });
        Some(free)
    } else {
        None
    }
}

/// Records the nonce until `expires`. Spent if it is there already, under any expiry time, or if records with this
/// expiry time may have been dropped; Store if the disk fails or a limit is reached.
pub fn insert<D: Disk>(s: &mut Spent, disk: &mut D, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error> {
    if !drop_old(s, disk, now) {
        return Err(Error::Store);
    }
    if expires <= s.dropped || holds(&s.logs, nonce) {
        return Err(Error::Spent);
    }
    match slot(s, expires) {
        None => Err(Error::Store),
        Some(i) => {
            if s.logs[i].nonces.items.len() >= table::MAX_ITEMS {
                Err(Error::Store)
            } else if !disk.append(expires, nonce) {
                Err(Error::Store)
            } else if table::push(&mut s.logs[i].nonces, nonce) {
                Ok(())
            } else {
                Err(Error::Store)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fails(u32);
    impl Fails {
        fn next(&mut self) -> bool {
            self.0 >>= 1;
            self.0 & 1 == 0
        }
    }
    impl Disk for Fails {
        fn append(&mut self, _: u64, _: &[u8; 32]) -> bool {
            self.next()
        }
        fn remove(&mut self, _: u64) -> bool {
            self.next()
        }
        fn mark(&mut self, _: u64) -> bool {
            self.next()
        }
        fn unmark(&mut self, _: u64) -> bool {
            self.next()
        }
    }

    #[test]
    fn spends_once() {
        let (mut s, d) = (new([7; 32]), &mut Fails(0));
        assert_eq!(insert(&mut s, d, &[1; 32], 100, 50), Ok(()));
        assert_eq!(insert(&mut s, d, &[1; 32], 100, 200), Err(Error::Spent));
        assert_eq!(insert(&mut s, d, &[1; 32], 90, 60), Err(Error::Spent));
        assert_eq!(insert(&mut s, d, &[3; 32], 150, 60), Ok(()));
        assert_eq!(insert(&mut s, &mut Fails(2), &[2; 32], 9000, 4000), Err(Error::Store));
        assert_eq!(insert(&mut s, d, &[2; 32], 9000, 4000), Ok(()));
        assert_eq!(insert(&mut s, d, &[1; 32], 100, 50), Err(Error::Spent));
        assert_eq!((s.dropped, s.logs.len()), (150, 2));
        assert_eq!(insert(&mut s, &mut Fails(2), &[4; 32], 9000, 4000), Err(Error::Store));
        assert_eq!(insert(&mut s, d, &[4; 32], 9000, 4000), Ok(()));
        let mut s = new([8; 32]);
        assert!(load_log(&mut s, 9000, &[5; 70]));
        load_mark(&mut s, 150);
        assert_eq!(insert(&mut s, d, &[5; 32], 8000, 0), Err(Error::Spent));
        assert_eq!(insert(&mut s, d, &[6; 32], 150, 0), Err(Error::Spent));
        assert_eq!(insert(&mut s, d, &[6; 32], 151, 0), Ok(()));
    }
}
