//! What the roots share: records of sharings, their proofs, and the framing of requests.

use crate::ext;
use crate::signer::{Said, Seed};
use chain_core::bytes::{get_digest, get_u64, put_u64};
use chain_core::{DIGEST, Digest, SIGNATURE};
use moulin_core::fips::{LEN_K, Matrix, PublicKey};
use moulin_core::pack::{Vector, fits, len, read_values, write_values};
use moulin_majority::committee::{Committee, KEM_KEY, Shared};
use std::collections::BTreeSet;

/// How a root describes the committee of a move, from its number, term, holders and their keys.
pub type Describe = fn(u64, &Digest, &[Digest], &[Vec<u8>]) -> Option<Committee>;

/// The public part of a sharing, with the number of its move, its term and its holders' identities.
#[derive(Clone)]
pub struct Record {
    pub order: u64,
    pub domain: Digest,
    pub holders: Vec<Digest>,
    pub shared: Shared,
}

impl Record {
    pub fn encode(&self) -> Vec<u8> {
        let (shared, mut out) = (&self.shared, Vec::new());
        put_u64(&mut out, self.order);
        out.extend_from_slice(&self.domain);
        out.extend_from_slice(&shared.name);
        out.extend_from_slice(shared.key.matrix().rho());
        out.extend_from_slice(&write_values(shared.key.t()));
        for (i, holder) in self.holders.iter().enumerate() {
            out.extend_from_slice(holder);
            out.extend_from_slice(shared.committee.key(i as u8 + 1));
        }
        out
    }

    pub fn decode(input: &[u8], committee: Describe) -> Option<Self> {
        let form = [Vector::values_q(LEN_K)];
        let (head, rest) = input.split_at_checked(8 + DIGEST + 64 + 32)?;
        let (t, rest) = rest.split_at_checked(len(&form))?;
        if !fits(&form, t) || !rest.len().is_multiple_of(DIGEST + KEM_KEY) {
            return None;
        }
        let (order, domain) = (get_u64(head, 0), get_digest(head, 8));
        let entries = rest.chunks(DIGEST + KEM_KEY);
        let (holders, keys): (Vec<Digest>, Vec<Vec<u8>>) =
            entries.map(|entry| (get_digest(entry, 0), entry[DIGEST..].to_vec())).unzip();
        let name = head[8 + DIGEST..8 + DIGEST + 64].try_into().ok()?;
        let key = PublicKey::new(Matrix::expand(head[8 + DIGEST + 64..].try_into().ok()?), read_values(t));
        let committee = committee(order, &domain, &holders, &keys)?;
        Some(Self { order, domain, holders, shared: Shared { name, committee, key } })
    }

    /// What the key signs to prove this record.
    pub fn claim(&self) -> Vec<u8> {
        [&b"side-signer/holds"[..], &ext::hash(b"side-signer/record", &self.encode())].concat()
    }
}

/// The newest sharing that is known to serve, with its proof once there is one.
pub type Serving = Option<(Record, Option<Vec<u8>>)>;

/// One more than the number of the serving record if it is proved, else 0.
pub fn proved(serving: &Serving) -> u64 {
    serving.as_ref().map_or(0, |(record, proof)| proof.as_ref().map_or(0, |_| record.order.saturating_add(1)))
}

/// Reads a notice. A greeting draws the whole record from a part that is ahead, and a greeting from one
/// behind. A holder also tells any other part that the same record serves with it, which that part
/// notes in `heard`. A newer record counts with its proof under `key`.
pub fn hear(
    serving: &Serving,
    key: &[u8],
    committee: Describe,
    heard: &mut BTreeSet<Digest>,
    [me, from]: [&Digest; 2],
    notice: &[u8],
) -> Result<(Record, Vec<u8>), Option<Said>> {
    let own = proved(serving);
    if let Ok(theirs) = <[u8; 8]>::try_from(notice).map(u64::from_be_bytes) {
        let named = |id| serving.as_ref().is_some_and(|(record, _)| record.holders.contains(id));
        heard.extend((named(from) && theirs >= own).then_some(*from));
        let whole =
            |(record, proof): &(Record, Option<Vec<u8>>)| Some([proof.clone()?, record.encode()].concat());
        let answer =
            if own > theirs { serving.as_ref().and_then(whole) } else { Some(own.to_be_bytes().to_vec()) };
        return Err(answer.filter(|_| own != theirs || named(me) && !named(from)).map(Said::Back));
    }
    let (proof, record) = notice.split_at_checked(SIGNATURE).ok_or(None)?;
    let record = Record::decode(record, committee).ok_or(None)?;
    let newer = record.order.saturating_add(1) > own && ext::verify(key, &record.claim(), proof);
    if newer { Ok((record, proof.to_vec())) } else { Err(None) }
}

/// The call that replaces a part's state on disk, whole or not at all, and leaves no older copy.
pub type Store = Box<dyn FnMut(&[u8]) + Send>;

/// A seed for the use `k` of one call.
pub fn derive(seed: &Seed, k: [u8; 2]) -> Seed {
    let mut out = [0; 64];
    mldsa::Xof::labelled(b"side-signer/seed").with(seed).with(&k).finish().squeeze(&mut out);
    out
}

/// The message of FIPS 204 for the empty context string.
pub fn framed(message: &[u8]) -> Vec<u8> {
    [&[0, 0][..], message].concat()
}

pub fn put_item(out: &mut Vec<u8>, tag: u8, bytes: &[u8]) {
    out.push(tag);
    put_u64(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

pub fn get_items(mut input: &[u8]) -> Option<Vec<(u8, &[u8])>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let (head, rest) = input.split_at_checked(9)?;
        let (item, rest) = rest.split_at_checked(usize::try_from(get_u64(head, 1)).ok()?)?;
        out.push((head[0], item));
        input = rest;
    }
    Some(out)
}
