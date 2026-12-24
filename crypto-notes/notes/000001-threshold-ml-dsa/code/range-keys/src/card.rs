//! The card of a key, and the verifier that holds the member list.
use crate::shape::Group;
use crate::wire::equal;
use crate::{Abort, PK_LEN, Terms};
use mldsa::{PublicKey, Set};

/// The context under which identity keys vouch.
pub const VOUCH: [u8; 16] = *b"range-keys/vouch";

/// The string that a party signs: the hash of the list, the key and the terms.
pub fn statement(group: &Group, pk: &[u8], terms: &Terms) -> Vec<u8> {
    let mut v = group.list.hash.to_vec();
    v.extend_from_slice(pk);
    v.extend_from_slice(&terms.encode());
    v
}

/// Whether a listed party signed the statement.
pub fn vouched(group: &Group, party: u8, v: &[u8], signature: &[u8]) -> bool {
    nilas::ext::verify(group.list.set, group.list.key(party), &VOUCH, v, signature)
}

/// A key whose card passed.
pub struct Carded {
    /// The encoded public key of ML-DSA-65.
    pub pk: Vec<u8>,
    /// The terms.
    pub terms: Terms,
    key: PublicKey,
}

/// Once for each key. A card is the key, the terms, f + 1 rising numbers of parties and their signatures.
pub fn check(group: &Group, card: &[u8]) -> Result<Carded, Abort> {
    if card.len() < PK_LEN {
        return Err(Abort::Malformed);
    }
    let (terms, at) = match Terms::decode(card, PK_LEN) {
        Ok(found) => found,
        Err(_) => return Err(Abort::Malformed),
    };
    let d = group.f + 1;
    let len = group.list.set.sig_len();
    if card.len() != at + d * (1 + len) || !group.list.rising(&card[at..at + d]) {
        return Err(Abort::Malformed);
    }
    if !terms.fit(&group.list) {
        return Err(Abort::Terms);
    }
    if !equal(&card[..32], group.rho()) {
        return Err(Abort::List);
    }
    let v = statement(group, &card[..PK_LEN], &terms);
    let mut good = true;
    for j in 0..d {
        let from = at + d + len * j;
        if !vouched(group, card[at + j], &v, &card[from..from + len]) {
            good = false;
        }
    }
    match PublicKey::expand(Set::MlDsa65, &card[..PK_LEN]) {
        Some(key) if good => Ok(Carded { pk: card[..PK_LEN].to_vec(), terms, key }),
        _ => Err(Abort::Vouch),
    }
}

impl Carded {
    /// For each message: now (the height, or on a list in seconds the verifier's own time) lies within the terms, and stock ML-DSA-65 verification passes.
    #[must_use]
    pub fn verify(&self, now: u64, ctx: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.terms.cover(now) && self.key.verify(ctx, message, signature)
    }
}
