//! The server's only path to an evaluation: key, length, replay cache, budget, the host's evaluation, count, answer.

use crate::fail::{Error, check, need};
use crate::hashing::frame;
use crate::host::{Host, Named};
use crate::strings::{end, eq, field32};
use alloc::vec::Vec;
use sylvanite_core::params::DIGEST_BYTES;

/// Answers given before, by the hash of key reference, tag and request. It may forget.
pub trait Cache {
    fn get(&self, id: &[u8]) -> Option<Vec<u8>>;
}

/// `take(n, false)` asks for `n` units. `take(n, true)` takes them, durably and in one step.
pub trait Budget {
    fn take(&mut self, n: u64, commit: bool) -> Result<(), Error>;
}

/// A key reference and a request.
pub struct Ask {
    pub kref: Vec<u8>,
    pub request: Vec<u8>,
}

/// A new entry for the cache.
pub struct Entry {
    pub id: Vec<u8>,
    pub response: Vec<u8>,
}

struct Work {
    key: usize,
    len: usize,
    id: Vec<u8>,
    seen: Option<Vec<u8>>,
}

/// The place of the first key with this reference.
pub fn find<K>(keys: &[Named<K>], kref: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < keys.len() && !eq(&keys[i].kref, kref) {
        i += 1;
    }
    if i < keys.len() { Some(i) } else { None }
}

/// The one or two requests that end a message, under one reference.
pub fn requests(kref: &[u8], b: &[u8]) -> Result<Vec<Ask>, Error> {
    let mut all = Vec::new();
    let (a, b) = field32(b)?;
    all.push(Ask { kref: kref.to_vec(), request: a.to_vec() });
    if b.len() > 0 {
        let (a, b) = field32(b)?;
        end(b)?;
        all.push(Ask { kref: kref.to_vec(), request: a.to_vec() });
    }
    Ok(all)
}

fn sized(r: Option<Vec<u8>>, len: usize) -> Option<Vec<u8>> {
    match r {
        Some(r) => {
            if r.len() == len {
                Some(r)
            } else {
                None
            }
        }
        None => None,
    }
}

fn enter<H: Host, C: Cache>(
    h: &H,
    keys: &[Named<H::Secret>],
    cache: &C,
    tag: &[u8],
    a: &Ask,
    work: &mut Vec<Work>,
) -> Result<(), Error> {
    let key = need(Error::UnknownKey, find(keys, &a.kref))?;
    let s = need(Error::UnknownKey, h.shape(&a.kref))?;
    check(Error::Malformed, s.min_request <= a.request.len() && a.request.len() <= s.max_request)?;
    let id = frame(b"seen").put(&a.kref).put(tag).put(&a.request).hash(DIGEST_BYTES);
    let seen = sized(cache.get(&id), s.response);
    work.push(Work { key, len: s.response, id, seen });
    Ok(())
}

fn plan<H: Host, C: Cache>(
    h: &H,
    keys: &[Named<H::Secret>],
    cache: &C,
    tag: &[u8],
    asks: &[Ask],
) -> Result<Vec<Work>, Error> {
    let mut work = Vec::new();
    let mut status = Ok(());
    let mut i = 0;
    while status.is_ok() && i < asks.len() {
        status = enter(h, keys, cache, tag, &asks[i], &mut work);
        i += 1;
    }
    status?;
    Ok(work)
}

fn unseen(work: &[Work]) -> u64 {
    let mut n = 0u64;
    let mut i = 0;
    while i < work.len() {
        n += work[i].seen.is_none() as u64;
        i += 1;
    }
    n
}

/// Appends the response. False if the request is invalid or the response has the wrong length.
fn answer<H: Host>(
    h: &mut H,
    keys: &[Named<H::Secret>],
    tag: &[u8],
    a: &Ask,
    w: &Work,
    all: &mut Vec<u8>,
    fresh: &mut Vec<Entry>,
) -> bool {
    match &w.seen {
        Some(r) => {
            all.extend_from_slice(r);
            true
        }
        None => match h.evaluate(&keys[w.key].key, tag, &a.request) {
            Some(r) => {
                let fits = r.len() == w.len;
                if fits {
                    all.extend_from_slice(&r);
                }
                fresh.push(Entry { id: w.id.clone(), response: r });
                fits
            }
            None => false,
        },
    }
}

fn answers<H: Host>(
    h: &mut H,
    keys: &[Named<H::Secret>],
    tag: &[u8],
    asks: &[Ask],
    work: &[Work],
) -> (Option<Vec<u8>>, Vec<Entry>) {
    let mut all = Vec::new();
    let mut fresh = Vec::new();
    let mut valid = true;
    let mut i = 0;
    while valid && i < work.len() {
        valid = answer(h, keys, tag, &asks[i], &work[i], &mut all, &mut fresh);
        i += 1;
    }
    (if valid { Some(all) } else { None }, fresh)
}

fn spend<B: Budget>(budget: &mut B, n: u64, commit: bool) -> Result<(), Error> {
    if n > 0 { budget.take(n, commit) } else { Ok(()) }
}

/// Answers all the requests, or none if one fails. Each response that the host computed is counted all the same, and
/// returned as a new entry for the cache. Invalid requests and cached repeats cost nothing.
pub fn evaluate<H: Host, C: Cache, B: Budget>(
    h: &mut H,
    keys: &[Named<H::Secret>],
    cache: &C,
    tag: &[u8],
    asks: &[Ask],
    budget: &mut B,
) -> Result<(Option<Vec<u8>>, Vec<Entry>), Error> {
    let work = plan(h, keys, cache, tag, asks)?;
    spend(budget, unseen(&work), false)?;
    let (out, fresh) = answers(h, keys, tag, asks, &work);
    spend(budget, fresh.len() as u64, true)?;
    Ok((out, fresh))
}
