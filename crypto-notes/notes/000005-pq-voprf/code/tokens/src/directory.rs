//! The issuer directory (RFC 9578 section 4) and the client's rules for accepting it.

use crate::bytes::{eq, hex, join};
use crate::error::Error;
use crate::kind::kind;
use crate::sha256::sha256;
use alloc::vec::Vec;

/// A listed key. It is used for issuance and redemption from `not_before` until just before `not_after`.
#[derive(Clone, Debug)]
pub struct Entry {
    pub kind: u16,
    /// kref, not the public key itself.
    pub key: Vec<u8>,
    pub not_before: u64,
    pub not_after: u64,
}

#[derive(Clone, Debug)]
pub struct Directory {
    pub uri: Vec<u8>,
    /// The keys of the types of `kind::kind`, in the order listed.
    pub keys: Vec<Entry>,
}

/// A directory that keeps the rules.
pub struct Consistent {
    pub listed: Directory,
}

/// How far ahead a listed key may end, in seconds (800 days).
pub const HORIZON: u64 = 69120000;
/// The notice for a new key beyond the window (SPEC.md 11.2, rule 4), in seconds. Also how far ahead a list may be dated.
pub const MAX_AGE: u64 = 86400;
/// How long a key may stay valid after a newer one of its type has started, in seconds (30 days).
pub const TAIL: u64 = 2592000;
/// A directory with more keys is refused.
pub const MAX_KEYS: usize = 1024;

/// A known type, a key of its length that starts with its suite id, and a window that is not empty.
pub fn entry_ok(e: &Entry) -> bool {
    match kind(e.kind) {
        Some(k) => e.key.len() == k.key_len && e.key[0] as u16 == e.kind % 16 && e.not_before < e.not_after,
        None => false,
    }
}

pub fn same_entry(a: &Entry, b: &Entry) -> bool {
    a.kind == b.kind && a.not_before == b.not_before && a.not_after == b.not_after && eq(&a.key, &b.key)
}

pub fn key_id(e: &Entry) -> [u8; 32] {
    sha256(&e.key)
}

pub fn valid_at(e: &Entry, now: u64) -> bool {
    e.not_before <= now && now < e.not_after
}

/// Where the public key is served.
pub fn key_path(e: &Entry) -> Vec<u8> {
    join(b"/.well-known/sylvanite/", &hex(&e.key))
}

pub fn contains(keys: &[Entry], e: &Entry) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = same_entry(&keys[i], e);
        i += 1;
    }
    found
}

fn of_kind(e: &Entry, ty: u16) -> bool {
    e.kind == ty
}

pub fn has_kind(keys: &[Entry], ty: u16) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = of_kind(&keys[i], ty);
        i += 1;
    }
    found
}

/// Whether the entries share a key, or are of one type and start less than `gap` apart.
fn clash(a: &Entry, b: &Entry, gap: u64) -> bool {
    let d = if a.not_before < b.not_before { b.not_before - a.not_before } else { a.not_before - b.not_before };
    eq(&a.key, &b.key) || (a.kind == b.kind && d < gap)
}

fn clash_one(keys: &[Entry], e: &Entry, gap: u64) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = clash(&keys[i], e, gap);
        i += 1;
    }
    found
}

fn clash_any(keys: &[Entry], gap: u64) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = clash_one(&keys[..i], &keys[i], gap);
        i += 1;
    }
    found
}

/// Whether two entries share a key.
pub fn repeats(keys: &[Entry]) -> bool {
    clash_any(keys, 0)
}

fn in_use(e: &Entry, ty: u16, t: u64) -> bool {
    e.kind == ty && valid_at(e, t)
}

/// The keys of the type that are valid at t.
fn together(keys: &[Entry], ty: u16, t: u64) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < keys.len() {
        if in_use(&keys[i], ty, t) {
            n += 1;
        }
        i += 1;
    }
    n
}

fn replaces(k: &Entry, e: &Entry) -> bool {
    k.kind == e.kind && e.not_before < k.not_before && e.not_after.saturating_sub(k.not_before) > TAIL
}

/// Whether e ends more than TAIL after the start of a newer key. Its tokens would be a small set for long.
fn lingers(keys: &[Entry], e: &Entry) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = replaces(&keys[i], e);
        i += 1;
    }
    found
}

fn lasts(keys: &[Entry], e: &Entry, window: u64) -> bool {
    e.not_after.saturating_sub(e.not_before) >= window && together(keys, e.kind, e.not_before) <= 2 && !lingers(keys, e)
}

fn lasting(keys: &[Entry], window: u64) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < keys.len() {
        ok = lasts(keys, &keys[i], window);
        i += 1;
    }
    ok
}

/// No key occurs twice (`repeats`) and each lasts at least a window. Keys of one type start at least a window
/// apart, at most two are valid at a time, and each ends at most TAIL after a newer one starts.
pub fn spaced(keys: &[Entry], window: u64) -> bool {
    let gap = if window < 1 { 1 } else { window };
    !clash_any(keys, gap) && lasting(keys, gap)
}

fn later(a: &Entry, b: &Entry) -> bool {
    a.kind != b.kind || a.not_before > b.not_before
}

/// Whether every key of e's type starts after e.
fn all_later(keys: &[Entry], e: &Entry) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < keys.len() {
        ok = later(&keys[i], e);
        i += 1;
    }
    ok
}

/// Whether the keys of each type are listed newest first.
pub fn ordered(keys: &[Entry]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < keys.len() {
        ok = all_later(&keys[..i], &keys[i]);
        i += 1;
    }
    ok
}

fn ends_after(e: &Entry, t: u64) -> bool {
    e.not_after > t
}

/// Whether a key ends beyond the horizon.
pub fn far(keys: &[Entry], now: u64) -> bool {
    let edge = now.saturating_add(HORIZON);
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = ends_after(&keys[i], edge);
        i += 1;
    }
    found
}

/// Checks a list of keys by itself. The rules across versions are those of mirror.rs.
pub fn shipped(d: Directory, window: u64) -> Result<Consistent, Error> {
    if d.keys.len() <= MAX_KEYS && spaced(&d.keys, window) && ordered(&d.keys) {
        Ok(Consistent { listed: d })
    } else {
        Err(Error::Directory)
    }
}

fn is_early(e: &Entry, seen: &[Entry], before: &[Entry], edge: u64, now: u64) -> bool {
    let known = has_kind(seen, e.kind) || has_kind(before, e.kind);
    known && !contains(before, e) && e.not_before < edge && e.not_after > now
}

/// Whether a key of a known type that is not in `before` starts before `edge` and ends after `now`.
pub fn early(keys: &[Entry], seen: &[Entry], before: &[Entry], edge: u64, now: u64) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = is_early(&keys[i], seen, before, edge, now);
        i += 1;
    }
    found
}

fn is_gone(e: &Entry, keys: &[Entry], t: u64) -> bool {
    !contains(keys, e) && e.not_after > t
}

/// The entries of `before` that `keys` lacks and that end after t.
pub fn gone(before: &[Entry], keys: &[Entry], t: u64) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < before.len() {
        if is_gone(&before[i], keys, t) {
            out.push(before[i].clone());
        }
        i += 1;
    }
    out
}

fn valid_in(keys: &[Entry], ty: u16, now: u64) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        if in_use(&keys[i], ty, now) {
            out.push(keys[i].clone());
        }
        i += 1;
    }
    out
}

/// The listed keys of the type that are valid now, in the order listed.
pub fn valid(c: &Consistent, ty: u16, now: u64) -> Vec<Entry> {
    valid_in(&c.listed.keys, ty, now)
}

fn is_newer(k: &Entry, e: &Entry, now: u64) -> bool {
    !same_entry(k, e) && e.not_before <= k.not_before && k.kind == e.kind && k.not_before <= now
}

/// Whether another key of e's type has started since e did.
fn newer(keys: &[Entry], e: &Entry, now: u64) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = is_newer(&keys[i], e, now);
        i += 1;
    }
    found
}

/// The key for new requests: the newest one that has started, if it is valid now. An older key does not come back.
pub fn current(c: &Consistent, ty: u16, now: u64) -> Option<Entry> {
    let keys = valid(c, ty, now);
    if keys.len() == 0 {
        None
    } else if newer(&c.listed.keys, &keys[0], now) {
        None
    } else {
        Some(keys[0].clone())
    }
}

#[cfg(test)]
mod tests {
    use sylvanite_core::params::REF_LEN;
    use super::*;
    use alloc::vec;

    const D: u64 = 86400;
    const W: u64 = 7 * D;

    fn e(id: u8, from: u64, to: u64) -> Entry {
        let mut key = vec![id; REF_LEN];
        key[0] = 3;
        Entry { kind: 0x5303, key, not_before: from * D, not_after: to * D }
    }

    fn dir(keys: &[Entry]) -> Option<Directory> {
        Some(Directory { uri: b"/r".to_vec(), keys: keys.to_vec() })
    }

    fn id(c: &Consistent, day: u64) -> u8 {
        current(c, 0x5303, day * D).map_or(0, |e| e.key[1])
    }

    #[test]
    fn rules() {
        let (a, b) = (e(1, 100, 150), e(2, 120, 160));
        assert!(entry_ok(&a) && !entry_ok(&e(1, 5, 5)));
        assert!(shipped(dir(&[b.clone(), a.clone()]).unwrap(), W).is_ok());
        assert!(shipped(dir(&[a.clone(), b.clone()]).unwrap(), W).is_err());
        assert!(shipped(dir(&[e(2, 106, 220), e(1, 100, 120)]).unwrap(), W).is_err());
        assert!(shipped(dir(&[e(2, 107, 220), e(1, 100, 120)]).unwrap(), W).is_ok());
        assert!(shipped(dir(&[e(1, 120, 220), a.clone()]).unwrap(), W).is_err());
        assert!(shipped(dir(&[e(3, 140, 220), b.clone(), a.clone()]).unwrap(), W).is_err());
        assert!(shipped(dir(&[b.clone(), e(1, 100, 151)]).unwrap(), W).is_err());
        let gap = shipped(dir(&[e(2, 120, 130), a.clone()]).unwrap(), W).unwrap();
        assert_eq!((id(&gap, 119), id(&gap, 129), id(&gap, 130)), (1, 2, 0));
        let both = shipped(dir(&[b.clone(), a.clone()]).unwrap(), W).unwrap();
        assert_eq!((id(&both, 119), id(&both, 120), valid(&both, 0x5303, 120 * D).len()), (1, 2, 2));
    }

    #[test]
    fn the_older_key_lingers() {
        let (old, new) = (e(1, 100, 151), e(2, 120, 160));
        let both = [new.clone(), old.clone()];
        assert!(lingers(&both, &old) && !lingers(&both, &new));
    }
}
