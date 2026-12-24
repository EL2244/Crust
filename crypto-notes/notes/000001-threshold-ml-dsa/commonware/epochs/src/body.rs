//! The computed fields of a header, and the payload of genesis.

use crate::ext::address;
use crate::rules::{Address, Id, Members, Params, REST_TAG, committee, names};
use bytes::Bytes;
use chain_core::bytes::{put_u64, same};
use chain_core::{Digest, NONE, hash, label};
use chain_scheme::VoteKey;

/// Bytes of genesis's payload, which every chain admits.
pub(crate) const GENESIS_PAYLOAD: usize = 96;

/// How many strings of extra bytes go with a block that names this committee, or none.
pub(crate) fn count<P>(params: &Params, named: Option<&Members<P>>) -> usize {
    match named {
        Some(members) if params.extra > 0 => names(members).len(),
        _ => 0,
    }
}

/// The field `next`, if the committee has an allowed size and the extra bytes fit it.
pub(crate) fn next<P: Id>(params: &Params, named: Option<&Members<P>>, extras: &[Bytes]) -> Option<Digest> {
    let mut fits = extras.len() == count(params, named);
    for at in 0..extras.len() {
        fits = fits && extras[at].len() == params.extra;
    }
    if !fits {
        return None;
    }
    match named {
        Some(members) => Some(committee(params, members)?.digest()),
        None => Some(NONE),
    }
}

/// The digest of all in the body but the label, from the encodings of items, committee and payload.
pub(crate) fn rest(items: &[u8], named: &[u8], extras: &[Bytes], payload: &[u8]) -> Digest {
    let mut data = vec![REST_TAG];
    data.extend_from_slice(items);
    data.extend_from_slice(named);
    for at in 0..extras.len() {
        data.extend_from_slice(&extras[at]);
    }
    data.extend_from_slice(payload);
    hash::data(&data)
}

/// The field `body` of a block with no label.
pub(crate) fn plain(rest: &Digest) -> Digest {
    let mut data = vec![label::TAG];
    data.extend_from_slice(rest);
    hash::data(&data)
}

/// The form and the three flags in one number. Four times the form lies below 2^34.
fn options(params: &Params) -> u64 {
    let low = 4 * u64::from(params.form) + 2 * u64::from(params.labelled) + u64::from(params.distinct);
    low + (1 << 34) * u64::from(params.addressed)
}

/// The constants as genesis holds them.
fn constants(params: &Params) -> Vec<u8> {
    let mut out = Vec::new();
    put_u64(&mut out, params.length);
    put_u64(&mut out, params.refresh);
    put_u64(&mut out, params.quiet);
    put_u64(&mut out, params.max_members as u64);
    put_u64(&mut out, params.max_items as u64);
    put_u64(&mut out, params.max_payload as u64);
    put_u64(&mut out, params.extra as u64);
    put_u64(&mut out, options(params));
    out
}

/// The payload of genesis, if the constants are in range.
pub(crate) fn launch(params: &Params, nonce: &[u8; 32]) -> Option<Vec<u8>> {
    if !params.valid() {
        return None;
    }
    let mut payload = nonce.to_vec();
    payload.extend_from_slice(&constants(params));
    Some(payload)
}

/// Whether a block at this height with this payload is a first block that holds these constants.
pub(crate) fn starts(params: &Params, height: u64, payload: &[u8]) -> bool {
    params.valid() && height == 0 && payload.len() >= 32 && same(&payload[32..], &constants(params))
}

/// Whether these bytes stand before place `at`.
fn earlier(extras: &[Bytes], at: usize) -> bool {
    let mut found = false;
    for before in 0..at {
        found = found || extras[before] == extras[at];
    }
    found
}

/// Whether no two members give the same extra bytes, where these must be distinct.
pub(crate) fn apart(params: &Params, extras: &[Bytes]) -> bool {
    let mut repeats = false;
    for at in 0..extras.len() {
        repeats = repeats || earlier(extras, at);
    }
    !params.distinct || !repeats
}

/// The addresses of these keys.
fn addresses(keys: &[VoteKey]) -> Vec<Address> {
    let mut out = Vec::new();
    for at in 0..keys.len() {
        out.push(address(keys[at].bytes()));
    }
    out
}

/// Whether this address stands before place `at`.
fn met(all: &[Address], at: usize) -> bool {
    let mut found = false;
    for before in 0..at {
        found = found || all[before] == all[at];
    }
    found
}

/// Whether no two keys have one address, where the flag asks for it. A label tests this by itself.
pub(crate) fn spread(params: &Params, keys: &[VoteKey]) -> bool {
    if !params.addressed {
        return true;
    }
    let (all, mut repeats) = (addresses(keys), false);
    for at in 0..all.len() {
        repeats = repeats || met(&all, at);
    }
    !repeats
}
