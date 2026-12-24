//! Derived methods, for which rustc has no counters.
use sylvanite_core::params::DIGEST_BYTES;
use crate::auth::Credential;
use crate::cosim::values::*;
use crate::error::Error;
use crate::message::Token;
use crate::mirror::Mirror;
use alloc::vec::Vec;

/// runs: 6
pub fn clones(x: &[u64; 16]) -> Vec<u64> {
    let mut s = src(&sylvanite_core::cosim::util::bytes(x[0], 90));
    let mut out = Vec::new();
    put_challenge(&challenge(&mut s).clone(), &mut out);
    put_entry(&entry(&mut s).clone(), &mut out);
    put_directory(&directory(&mut s).clone(), &mut out);
    let m = Mirror { served: directory(&mut s), at: x[1], seen: entries(&mut s), dropped: entries(&mut s) }.clone();
    put_directory(&m.served, &mut out);
    out.push(m.at);
    put_entries(&m.seen, &mut out);
    put_entries(&m.dropped, &mut out);
    let t = Token { kind: x[2] as u16, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    put_token(&t.clone(), &mut out);
    put_credential(&Credential { token: t.clone(), extensions: text(&mut s) }.clone(), &mut out);
    let h = crate::record::Held { token: t, extensions: text(&mut s), ends: x[3] }.clone();
    put_credential(&Credential { token: h.token, extensions: h.extensions }, &mut out);
    out.push(h.ends);
    out
}

const ALL: [Error; 15] = [
    Error::Malformed, Error::Unsupported, Error::Directory, Error::NoKey, Error::Extensions, Error::Challenge, Error::Forged, Error::Spent,
    Error::Store, Error::Budget, Error::Empty, Error::Refused, Error::Network, Error::Oprf(1), Error::Oprf(2),
];

/// runs: 15, counted
pub fn errors(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < 15 {
        out.push((ALL[x[0] as usize] == ALL[i]) as u64);
        i += 1;
    }
    out
}
