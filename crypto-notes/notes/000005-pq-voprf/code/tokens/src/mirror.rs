//! The rules that a mirror applies to the issuer's versions of the directory.

use crate::bytes::eq;
use crate::directory::{contains, early, far, gone, ordered, spaced, Directory, Entry, MAX_AGE, MAX_KEYS};
use crate::error::Error;
use alloc::vec::Vec;

/// What a mirror remembers, with no time limit.
#[derive(Clone, Debug)]
pub struct Mirror {
    /// The version that it serves to everyone, and since when.
    pub served: Directory,
    pub at: u64,
    /// Every entry that it has served.
    pub seen: Vec<Entry>,
    /// The entries dropped after their end.
    pub dropped: Vec<Entry>,
}

/// The most entries remembered. A version that would exceed it is refused.
pub const MAX_SEEN: usize = 4096;

/// The first version.
pub fn first(d: Directory, now: u64, window: u64) -> Result<Mirror, Error> {
    if d.keys.len() <= MAX_KEYS && ordered(&d.keys) && spaced(&d.keys, window) && !far(&d.keys, now) {
        let seen = d.keys.clone();
        Ok(Mirror { served: d, at: now, seen, dropped: Vec::new() })
    } else {
        Err(Error::Directory)
    }
}

fn absent(e: &Entry, list: &[Entry]) -> bool {
    !contains(list, e)
}

/// The list with the keys that it lacks.
fn merged(list: &[Entry], keys: &[Entry]) -> Vec<Entry> {
    let mut out = list.to_vec();
    let mut i = 0;
    while i < keys.len() {
        if absent(&keys[i], list) {
            out.push(keys[i].clone());
        }
        i += 1;
    }
    out
}

fn is_older(e: &Entry, x: &Entry) -> bool {
    e.kind == x.kind && e.not_before < x.not_before && e.not_after > x.not_before
}

/// Whether a key of x's type starts before x and ends after x's start.
fn older(keys: &[Entry], x: &Entry) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = is_older(&keys[i], x);
        i += 1;
    }
    found
}

fn behind(keys: &[Entry], dropped: &[Entry]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < dropped.len() {
        found = older(keys, &dropped[i]);
        i += 1;
    }
    found
}

fn in_range(m: &Mirror, d: &Directory, now: u64, window: u64) -> bool {
    m.at <= now
        && window <= u64::MAX - MAX_AGE
        && now <= u64::MAX - MAX_AGE - window
        && d.keys.len() <= MAX_KEYS
        && m.served.keys.len() <= MAX_KEYS
        && m.seen.len() <= MAX_SEEN
        && m.dropped.len() <= MAX_SEEN
}

/// Whether an entry is dropped before its end.
fn withdraws(m: &Mirror, d: &Directory, now: u64) -> bool {
    gone(&m.served.keys, &d.keys, now).len() != 0
}

fn is_spent(e: &Entry, seen: &[Entry], now: u64) -> bool {
    e.not_after <= now && absent(e, seen)
}

/// Whether an entry is new and has ended; such entries could fill the memory.
fn spent(keys: &[Entry], seen: &[Entry], now: u64) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = is_spent(&keys[i], seen, now);
        i += 1;
    }
    found
}

/// A later version. It is refused, and the old one stays in service, unless: the clock has not gone back; the limits MAX_KEYS and MAX_SEEN hold; the URI is
/// the same; it is `ordered`; all entries ever served, with the new ones, are `spaced`; none ends beyond HORIZON or
/// is new and has ended; each entry not in the version before starts at least window + MAX_AGE from now, unless no
/// entry of its type was ever served; it drops no entry before its end; and it lists no entry that starts before a
/// dropped one of its type and ends after that one's start.
pub fn next(m: &Mirror, d: Directory, now: u64, window: u64) -> Result<Mirror, Error> {
    if !in_range(m, &d, now, window) {
        return Err(Error::Directory);
    }
    let edge = now + window + MAX_AGE;
    if !eq(&m.served.uri, &d.uri) || spent(&d.keys, &m.seen, now) || withdraws(m, &d, now) {
        return Err(Error::Directory);
    }
    let seen = merged(&m.seen, &d.keys);
    let dropped = merged(&m.dropped, &gone(&m.served.keys, &d.keys, 0));
    let fits = seen.len() <= MAX_SEEN && dropped.len() <= MAX_SEEN && ordered(&d.keys) && spaced(&seen, window);
    if fits && !far(&d.keys, now) && !early(&d.keys, &m.seen, &m.served.keys, edge, 0) && !behind(&d.keys, &dropped) {
        Ok(Mirror { served: d, at: now, seen, dropped })
    } else {
        Err(Error::Directory)
    }
}

#[cfg(test)]
mod tests {
    use sylvanite_core::params::REF_LEN;
    use super::*;
    use alloc::vec;

    const D: u64 = 86400;

    fn dir(keys: &[(u8, u64, u64)]) -> Directory {
        let e = |&(id, a, b): &(u8, u64, u64)| Entry { kind: 0x5303, key: vec![id; REF_LEN], not_before: a * D, not_after: b * D };
        Directory { uri: Vec::new(), keys: keys.iter().map(e).collect() }
    }

    #[test]
    fn rules() {
        let (a, b, w) = ((1, 100, 150), (2, 120, 190), 7 * D);
        let m = first(dir(&[a]), 110 * D, w).unwrap();
        assert!(next(&m, dir(&[a]), 109 * D, w).is_err());
        assert!(next(&first(dir(&[]), 0, w).unwrap(), dir(&[a]), 150 * D, w).is_err());
        assert!(next(&m, Directory { uri: vec![47], ..dir(&[a]) }, 111 * D, w).is_err());
        assert!(next(&m, dir(&[b, a]), 112 * D + 1, w).is_err());
        let m = next(&m, dir(&[b, a]), 112 * D, w).unwrap();
        assert!(next(&m, dir(&[a]), 112 * D, w).is_err());
        assert!(next(&m, dir(&[]), 113 * D, w).is_err() && next(&m, dir(&[b]), 150 * D - 1, w).is_err());
        let m = next(&m, dir(&[b]), 150 * D, w).unwrap();
        assert!(next(&m, dir(&[b, a]), 151 * D, w).is_err());
        assert!(next(&m, dir(&[(1, 300, 400), b]), 151 * D, w).is_err());
        assert!(next(&m, dir(&[(3, 160, 400), b]), 151 * D, w).is_ok());
        assert!(next(&m, dir(&[(3, 159, 400), b]), 151 * D, w).is_err());
        // An ended key stays listed with an older one that outlasts its start.
        let m = first(dir(&[(2, 120, 130), a]), 110 * D, w).unwrap();
        assert!(next(&m, dir(&[a]), 130 * D, w).is_err() && next(&m, dir(&[]), 150 * D, w).is_ok());
    }

    #[test]
    fn limits_of_the_memory() {
        let list = |n| vec![dir(&[(1, 1, 2)]).keys[0].clone(); n];
        let ok = |a, b| in_range(&Mirror { served: dir(&[]), at: 0, seen: list(a), dropped: list(b) }, &dir(&[]), 0, 1);
        assert!(ok(MAX_SEEN, MAX_SEEN) && !ok(MAX_SEEN + 1, 0) && !ok(0, MAX_SEEN + 1));
    }
}
