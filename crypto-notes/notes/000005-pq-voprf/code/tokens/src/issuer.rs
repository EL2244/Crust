//! The issuer. The caller authenticates the client, calls `plan`, charges the quota, evaluates each request that
//! has a key, and sends `reply`.

use crate::bytes::{eq, listed, lower};
use crate::directory::{entry_ok, key_id, repeats, valid_at, Entry};
use crate::error::Error;
use crate::kind::{form, request_media, AMORTIZED, GENERIC, LONGEST_REQUEST, MAX_BATCH, SINGLE};
use crate::message::{join_responses, read_request, split_requests, Request};
use alloc::vec::Vec;

pub fn all_ok(keys: &[Entry]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < keys.len() {
        ok = entry_ok(&keys[i]);
        i += 1;
    }
    ok
}

fn clash(a: &Entry, b: &Entry) -> bool {
    a.kind == b.kind && (valid_at(a, b.not_before) || valid_at(b, a.not_before)) && key_id(a)[31] == key_id(b)[31]
}

/// Whether key i clashes with an earlier one.
fn clashes(keys: &[Entry], i: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while !found && j < i {
        found = clash(&keys[i], &keys[j]);
        j += 1;
    }
    found
}

fn any_clash(keys: &[Entry]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < keys.len() {
        found = clashes(keys, i);
        i += 1;
    }
    found
}

/// Keys in the directory's order. Each is well formed, no key occurs twice, and keys of one type that are valid
/// together have different truncated ids.
pub fn keys_ok(keys: &[Entry]) -> bool {
    all_ok(keys) && !repeats(keys) && !any_clash(keys)
}

/// Tagged types need a listed value and other types none.
pub fn extensions_allowed(tagged: bool, allowed: &[Vec<u8>], extensions: &[u8]) -> bool {
    if tagged { listed(allowed, extensions) } else { extensions.len() == 0 }
}

fn serves(e: &Entry, kind: u16, truncated: u8, now: u64) -> bool {
    e.kind == kind && valid_at(e, now) && key_id(e)[31] == truncated
}

fn first_serving(keys: &[Entry], kind: u16, truncated: u8, now: u64) -> usize {
    let mut i = 0;
    while i < keys.len() && !serves(&keys[i], kind, truncated, now) {
        i += 1;
    }
    i
}

/// The index of the key for the request. `allowed` lists the extensions that are due to this client.
pub fn find(keys: &[Entry], allowed: &[Vec<u8>], r: &Request, now: u64) -> Result<usize, Error> {
    if !extensions_allowed(r.kind.tagged, allowed, &r.extensions) {
        return Err(Error::Extensions);
    }
    let i = first_serving(keys, r.kind.value, r.truncated, now);
    if i < keys.len() { Ok(i) } else { Err(Error::NoKey) }
}

/// The form named by the media type (any case) and the longest body allowed, or the status 415.
pub fn limit(media: &[u8]) -> Result<(u8, usize), u16> {
    let m = lower(media);
    if eq(&m, &request_media(SINGLE)) {
        Ok((SINGLE, LONGEST_REQUEST))
    } else if eq(&m, &request_media(AMORTIZED)) {
        Ok((AMORTIZED, LONGEST_REQUEST))
    } else if eq(&m, &request_media(GENERIC)) {
        Ok((GENERIC, 8 + MAX_BATCH * LONGEST_REQUEST))
    } else {
        Err(415)
    }
}

pub struct Plan {
    pub form: u8,
    pub requests: Vec<Request>,
    /// For each request the index of its key, or None if it is refused.
    pub keys: Vec<Option<usize>>,
    /// The tokens asked for by the requests that have a key. Charge them before evaluating, and do not refund them.
    pub charge: usize,
}

fn find_all(keys: &[Entry], allowed: &[Vec<u8>], requests: &[Request], now: u64) -> (Vec<Option<usize>>, usize) {
    let mut found = Vec::new();
    let mut charge = 0;
    let mut i = 0;
    while i < requests.len() {
        match find(keys, allowed, &requests[i], now) {
            Ok(k) => {
                found.push(Some(k));
                charge += requests[i].kind.outputs;
            }
            Err(_) => found.push(None),
        }
        i += 1;
    }
    (found, charge)
}

fn plan_one(keys: &[Entry], allowed: &[Vec<u8>], shape: u8, r: Request, now: u64) -> Result<Plan, u16> {
    if form(&r.kind) != shape {
        return Err(415);
    }
    match find(keys, allowed, &r, now) {
        Err(_) => Err(422),
        Ok(k) => {
            let charge = r.kind.outputs;
            let mut requests = Vec::new();
            requests.push(r);
            let mut found = Vec::new();
            found.push(Some(k));
            Ok(Plan { form: shape, requests, keys: found, charge })
        }
    }
}

/// The cheap checks. An error is an HTTP status.
pub fn plan(keys: &[Entry], allowed: &[Vec<u8>], shape: u8, body: &[u8], now: u64) -> Result<Plan, u16> {
    if shape == GENERIC {
        match split_requests(body) {
            Err(_) => Err(422),
            Ok(requests) => {
                let (found, charge) = find_all(keys, allowed, &requests, now);
                Ok(Plan { form: shape, requests, keys: found, charge })
            }
        }
    } else {
        match read_request(body) {
            Err(_) => Err(422),
            Ok(r) => plan_one(keys, allowed, shape, r, now),
        }
    }
}

pub enum Answer {
    Done(Vec<u8>),
    Refused,
    /// A failure of this machine.
    Broken,
}

/// The response to send for request i, if any; an error if this machine failed.
fn response(p: &Plan, answers: &[Answer], i: usize) -> Result<Option<Vec<u8>>, ()> {
    if p.keys[i].is_none() {
        return Ok(None);
    }
    match &answers[i] {
        Answer::Done(b) => {
            if b.len() == p.requests[i].kind.response { Ok(Some(b.clone())) } else { Err(()) }
        }
        Answer::Refused => Ok(None),
        Answer::Broken => Err(()),
    }
}

/// The types, the responses (None for a refusal) and the number of requests answered.
fn gather(p: &Plan, answers: &[Answer]) -> Option<(Vec<u16>, Vec<Option<Vec<u8>>>, usize)> {
    let mut kinds = Vec::new();
    let mut out = Vec::new();
    let mut issued = 0;
    let mut ok = true;
    let mut i = 0;
    while ok && i < answers.len() {
        match response(p, answers, i) {
            Ok(r) => {
                if r.is_some() {
                    issued += 1;
                }
                kinds.push(p.requests[i].kind.value);
                out.push(r);
            }
            Err(()) => ok = false,
        }
        i += 1;
    }
    if ok { Some((kinds, out, issued)) } else { None }
}

fn reply_one(p: &Plan, answers: &[Answer]) -> (u16, Vec<u8>) {
    match response(p, answers, 0) {
        Ok(Some(b)) => (200, b),
        Ok(None) => (422, Vec::new()),
        Err(()) => (500, Vec::new()),
    }
}

/// The status and the body, from one answer for each request. Answers to requests without a key are ignored.
pub fn reply(p: &Plan, answers: &[Answer]) -> (u16, Vec<u8>) {
    if answers.len() != p.requests.len() || answers.len() != p.keys.len() {
        return (500, Vec::new());
    }
    if p.form != GENERIC {
        return if answers.len() == 1 { reply_one(p, answers) } else { (500, Vec::new()) };
    }
    match gather(p, answers) {
        None => (500, Vec::new()),
        Some((kinds, out, issued)) => {
            if issued == 0 {
                (400, Vec::new())
            } else {
                (if issued == out.len() { 200 } else { 206 }, join_responses(&kinds, &out))
            }
        }
    }
}
