//! The origin. The caller calls `check`, compares the authenticator with Evaluate, and records the nonce.

use sylvanite_core::params::DIGEST_BYTES;
use crate::auth::{Credential, Offer};
use crate::bytes::{ct_eq, eq, join, put64};
use crate::directory::{key_id, repeats, valid_at, Entry};
use crate::error::Error;
use crate::issuer::{all_ok, extensions_allowed};
use crate::kind::Kind;
use crate::mac::mac;
use crate::message::{challenge_digest, challenge_ok, is_extensions, token_input, Challenge};
use alloc::vec::Vec;

pub struct Origin {
    pub kind: Kind,
    pub issuer: Vec<u8>,
    pub origin_info: Vec<u8>,
    /// In the directory's order. Keys of other types are ignored.
    pub keys: Vec<Entry>,
    /// The values accepted; the first is suggested to clients.
    pub extensions: Vec<Vec<u8>>,
    /// In seconds; 0 for challenges without a redemption context. A context is the same for all clients during a
    /// period, and is accepted in that period and the next.
    pub period: u64,
    pub secret: [u8; 32],
}

fn challenge(o: &Origin, context: Vec<u8>) -> Challenge {
    Challenge { kind: o.kind.value, issuer: o.issuer.clone(), context, origin_info: o.origin_info.clone() }
}

fn each_extensions(list: &[Vec<u8>]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < list.len() {
        ok = is_extensions(&list[i]);
        i += 1;
    }
    ok
}

/// The names form a challenge, the extensions and keys are well formed, and no key occurs twice.
pub fn origin_ok(o: &Origin) -> bool {
    challenge_ok(&challenge(o, Vec::new())) && each_extensions(&o.extensions) && all_ok(&o.keys) && !repeats(&o.keys)
}

fn context(secret: &[u8; 32], end: u64) -> Vec<u8> {
    let mut time = Vec::new();
    put64(&mut time, end);
    let tag = mac(secret, &join(&[2], &time));
    join(&time, &tag[..24])
}

/// The challenge of `back` periods ago, and the time at which it stops being accepted. The context starts with
/// that time, so that a challenge has one end; 24 bytes of a MAC of the time follow.
pub fn challenge_at(o: &Origin, now: u64, back: u64) -> (Challenge, u64) {
    if o.period == 0 {
        (challenge(o, Vec::new()), u64::MAX)
    } else {
        let i = (now / o.period).saturating_sub(back);
        let end = match i.saturating_add(2).checked_mul(o.period) {
            Some(t) => t,
            None => u64::MAX,
        };
        (challenge(o, context(&o.secret, end)), end)
    }
}

fn live(o: &Origin, i: usize, now: u64) -> bool {
    o.keys[i].kind == o.kind.value && valid_at(&o.keys[i], now)
}

fn first_live(o: &Origin, now: u64) -> usize {
    let mut i = 0;
    while i < o.keys.len() && !live(o, i, now) {
        i += 1;
    }
    i
}

pub fn offer(o: &Origin, now: u64) -> Result<Offer, Error> {
    let i = first_live(o, now);
    if i >= o.keys.len() {
        return Err(Error::NoKey);
    }
    let (c, end) = challenge_at(o, now, 0);
    let max_age = if o.period == 0 { None } else { Some(end.saturating_sub(now)) };
    let extensions = if o.kind.tagged && o.extensions.len() > 0 { o.extensions[0].clone() } else { Vec::new() };
    Ok(Offer { challenge: c, token_key: Some(o.keys[i].key.clone()), max_age, extensions })
}

fn named(o: &Origin, i: usize, id: &[u8; 32], now: u64) -> bool {
    live(o, i, now) && eq(&key_id(&o.keys[i]), id)
}

fn first_named(o: &Origin, id: &[u8; 32], now: u64) -> usize {
    let mut i = 0;
    while i < o.keys.len() && !named(o, i, id, now) {
        i += 1;
    }
    i
}

fn earlier(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The end of the open challenge with this digest.
fn open_end(o: &Origin, digest: &[u8; 32], now: u64) -> Option<u64> {
    let (c, end) = challenge_at(o, now, 0);
    if ct_eq(&challenge_digest(&c), digest) {
        return Some(end);
    }
    let (c, end) = challenge_at(o, now, 1);
    if ct_eq(&challenge_digest(&c), digest) { Some(end) } else { None }
}

/// What remains to be done: compare `auth` with Evaluate(keys[key], info, input), then record the nonce.
pub struct Claim {
    pub key: usize,
    pub info: Vec<u8>,
    pub input: Vec<u8>,
    pub auth: [u8; DIGEST_BYTES],
    pub nonce: [u8; 32],
    pub expires: u64,
}

pub fn check(o: &Origin, c: &Credential, now: u64) -> Result<Claim, Error> {
    let t = &c.token;
    if t.kind != o.kind.value {
        return Err(Error::Unsupported);
    }
    let key = first_named(o, &t.key_id, now);
    if key >= o.keys.len() {
        return Err(Error::NoKey);
    }
    if !extensions_allowed(o.kind.tagged, &o.extensions, &c.extensions) {
        return Err(Error::Extensions);
    }
    match open_end(o, &t.digest, now) {
        None => Err(Error::Challenge),
        Some(end) => {
            let expires = earlier(end, o.keys[key].not_after);
            Ok(Claim { key, info: c.extensions.clone(), input: token_input(t), auth: t.auth, nonce: t.nonce, expires })
        }
    }
}
