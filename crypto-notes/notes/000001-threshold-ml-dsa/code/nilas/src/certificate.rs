//! Terms, vouches, certificates and the verifier.
use crate::list::{List, number_at, put_number};
use crate::suite::OTHER_VOUCH;
pub use crate::suite::VOUCH;
use crate::{Abort, Digest, PK_LEN, ext};
use mldsa::Set;
use zeroize::Zeroize;

/// The window in which a key is valid, in the application's unit of time, and up to 255 free bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The first date.
    pub not_before: u64,
    /// The last date.
    pub not_after: u64,
    /// What else the application binds to the key, such as its purpose.
    pub note: Vec<u8>,
}

impl Terms {
    /// The two dates, the length of the note and the note. The note has at most 255 bytes, which [Terms::fit] tests.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_number(&mut out, self.not_before);
        put_number(&mut out, self.not_after);
        out.push(self.note.len() as u8);
        out.extend_from_slice(&self.note);
        out
    }

    /// Reads terms from place at, and gives the place after them.
    pub fn decode(bytes: &[u8], at: usize) -> Result<(Terms, usize), Abort> {
        if bytes.len() < 17 || at > bytes.len() - 17 {
            return Err(Abort::Malformed);
        }
        let end = at + 17 + bytes[at + 16] as usize;
        if end > bytes.len() {
            return Err(Abort::Malformed);
        }
        let note = bytes[at + 17..end].to_vec();
        Ok((Terms { not_before: number_at(bytes, at), not_after: number_at(bytes, at + 8), note }, end))
    }

    /// Whether the dates are in order and end with the list at the latest, and the note is short enough.
    pub fn fit(&self, list: &List) -> bool {
        self.not_before <= self.not_after && self.not_after <= list.not_after && self.note.len() <= 255
    }

    /// Whether now lies in the window.
    pub fn cover(&self, now: u64) -> bool {
        self.not_before <= now && now <= self.not_after
    }
}

/// The string that each signer signs: the hash of the list, the signer set, the key and the terms.
pub fn statement(list: &List, signers: &[u8], pk: &[u8], terms: &Terms) -> Vec<u8> {
    let mut v = list.hash.to_vec();
    v.push(signers.len() as u8);
    v.extend_from_slice(signers);
    v.extend_from_slice(pk);
    v.extend_from_slice(&terms.encode());
    v
}

/// A party's lasting signing key.
pub struct Identity {
    set: Set,
    public: Vec<u8>,
    secret: Vec<u8>,
}

impl Drop for Identity {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl Identity {
    /// ML-DSA.KeyGen on a seed of 32 uniform bytes.
    pub fn from_seed(set: Set, seed: &[u8; 32]) -> Option<Identity> {
        match ext::keygen(set, seed) {
            Some((public, secret)) => Some(Identity { set, public, secret }),
            None => None,
        }
    }

    /// The public key, which the list holds.
    pub fn public_key(&self) -> &[u8] {
        &self.public
    }

    /// A stock signature, where rnd is 32 fresh bytes. It refuses the contexts of vouches, of both parameter sets,
    /// under which the key must sign only the statements that the party's own runs return.
    pub fn sign(&self, ctx: &[u8], message: &[u8], rnd: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        if *ctx == VOUCH[..] || *ctx == OTHER_VOUCH[..] {
            return Err(Abort::Identity);
        }
        self.sign_any(ctx, message, rnd)
    }

    /// A stock signature under any context.
    pub(crate) fn sign_any(&self, ctx: &[u8], message: &[u8], rnd: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        match ext::sign(self.set, &self.secret, ctx, message, rnd) {
            Some(sig) => Ok(sig),
            None => Err(Abort::Identity),
        }
    }
}

/// The part of a certificate before the vouches.
pub fn head(signers: &[u8], pk: &[u8], terms: &Terms) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(signers.len() as u8);
    out.extend_from_slice(signers);
    out.extend_from_slice(pk);
    out.extend_from_slice(&terms.encode());
    out
}

/// The place of the first vouch that fails. vouches holds one signature for each signer, one after the other, and
/// another length gives place 0.
pub fn false_vouch(ctx: &[u8], list: &List, signers: &[u8], v: &[u8], vouches: &[u8]) -> Option<usize> {
    let len = list.set.sig_len();
    if signers.len() > 255 || vouches.len() != len * signers.len() {
        return Some(0);
    }
    let mut bad = None;
    for j in 0..signers.len() {
        if bad.is_none()
            && !ext::verify(list.set, list.key(signers[j]), ctx, v, &vouches[len * j..len * (j + 1)])
        {
            bad = Some(j);
        }
    }
    bad
}

/// A key with its terms, as [check] or the like test of a related design returns it.
pub struct Certified {
    /// The hash of the list.
    pub list: Digest,
    /// The parties that made the key.
    pub signers: Vec<u8>,
    /// The encoded public key.
    pub pk: Vec<u8>,
    /// The terms.
    pub terms: Terms,
}

/// Once for each key: exactly T listed parties vouched for it, and no key stands twice in the list. It reads no clock.
pub fn check(list: &List, certificate: &[u8]) -> Result<Certified, Abort> {
    if !list.distinct() {
        return Err(Abort::Malformed);
    }
    let t = list.t;
    if certificate.len() < 1 + t + PK_LEN || certificate[0] as usize != t {
        return Err(Abort::Malformed);
    }
    let signers = &certificate[1..1 + t];
    let pk = &certificate[1 + t..1 + t + PK_LEN];
    let (terms, end) = Terms::decode(certificate, 1 + t + PK_LEN)?;
    if certificate.len() != end + t * list.set.sig_len() {
        return Err(Abort::Malformed);
    }
    if !list.rising(signers) {
        return Err(Abort::SignerSet);
    }
    if !terms.fit(list) {
        return Err(Abort::Terms);
    }
    let v = statement(list, signers, pk, &terms);
    match false_vouch(&VOUCH, list, signers, &v, &certificate[end..]) {
        Some(_) => Err(Abort::Vouch),
        None => Ok(Certified { list: list.hash, signers: signers.to_vec(), pk: pk.to_vec(), terms }),
    }
}

impl Certified {
    /// For each message: the time lies in the window, and stock verification passes.
    #[must_use]
    pub fn verify(&self, now: u64, ctx: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.terms.cover(now) && ext::verify_stock(&self.pk, ctx, message, signature)
    }
}
