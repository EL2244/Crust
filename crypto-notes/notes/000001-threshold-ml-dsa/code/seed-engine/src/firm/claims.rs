//! Signatures on claims, under one ML-DSA-87 key of each holder.
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use mldsa::Set::MlDsa87;
use mldsa::sign::SigningKey;
use mldsa::verify::PublicKey;
use zeroize::Zeroizing;

/// Bytes of a public key and of a signature.
pub const KEY_BYTES: usize = 2592;
/// See KEY_BYTES.
pub const SIGNATURE_BYTES: usize = 4627;
/// The context of signatures, unless a design names its own.
const CONTEXT: &[u8] = b"seed-engine/firm-claim";

/// The digest of the holders in the terms of a set-up, from the digests of their ML-KEM keys and of their keys for claims.
pub fn holders(kems: &Digest, claims: &Digest) -> Digest {
    hash::digest("seed-engine/firm-holders", &[kems, claims])
}

/// What a signature is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    /// The summary of an account, by its prover.
    Summary,
    /// A holder's value on an account.
    Value,
    /// A claim in a key dispute.
    Claim,
    /// A point of a key.
    Point,
    /// A sketch of the pads of a pair.
    Sketch,
}

/// The public keys of all holders, for one kid.
pub struct Roster {
    kid: Digest,
    keys: Vec<Box<PublicKey>>,
    context: Vec<u8>,
}

/// A holder's signing key, with its coins.
pub struct Signer {
    me: usize,
    key: Box<SigningKey>,
    context: Vec<u8>,
    /// The key of its coins, and 32 more secret bytes for their inputs. In boxes, so that a move leaves no copy.
    coins: Box<Zeroizing<Key>>,
    more: Box<Zeroizing<Key>>,
    used: u64,
}

fn message(kid: &Digest, tag: Tag, signer: usize, on: &Digest, values: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(130 + values.len());
    out.extend_from_slice(kid);
    out.extend_from_slice(&[tag as u8, signer as u8]);
    out.extend_from_slice(on);
    out.extend_from_slice(values);
    out
}

/// Key number i, unless it repeats an earlier one, is malformed, or is blank, so that anyone signs under it.
fn expand(keys: &[Vec<u8>], i: usize) -> Option<Box<PublicKey>> {
    if keys[..i].contains(&keys[i]) {
        return None;
    }
    if !mldsa::listed::filled(MlDsa87, &keys[i]) {
        return None;
    }
    Some(Box::new(PublicKey::expand(MlDsa87, &keys[i])?))
}

fn expanded(keys: &[Vec<u8>]) -> Option<Vec<Box<PublicKey>>> {
    let mut out = Vec::with_capacity(keys.len());
    for i in 0..keys.len() {
        out.push(expand(keys, i)?);
    }
    Some(out)
}

impl Roster {
    /// From the keys in order. None unless they are distinct, well formed and not blank.
    pub fn new(kid: &Digest, keys: &[Vec<u8>]) -> Option<Roster> {
        Some(Roster { kid: *kid, keys: expanded(keys)?, context: CONTEXT.to_vec() })
    }

    /// The same under another context. It panics on more than 255 bytes.
    pub fn under(mut self, context: &[u8]) -> Roster {
        assert!(context.len() < 256);
        self.context = context.to_vec();
        self
    }

    /// The name of the key that it serves.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// Whether the signature of a holder holds.
    pub fn holds(&self, tag: Tag, signer: usize, on: &Digest, values: &[u8], signature: &[u8]) -> bool {
        let bytes = message(&self.kid, tag, signer, on, values);
        signer < self.keys.len() && self.keys[signer].verify(&self.context, &bytes, signature)
    }
}

impl Signer {
    /// From the seed of the key and 64 fresh bytes, which give all coins of this party. It gives the public key too.
    /// None on fresh bytes that are all zero, and else with chance under 2^-252.
    pub fn new(seed: &[u8; 32], me: usize, fresh: &[u8; 64]) -> Option<(Signer, Vec<u8>)> {
        ct::wiped!(1 << 18, {
            if crate::keys::blank(fresh) {
                return None;
            }
            let (mut public, mut secret) = (vec![0; KEY_BYTES], Zeroizing::new(vec![0; MlDsa87.sk_len()]));
            if !mldsa::sign::keygen(MlDsa87, seed, &mut public, &mut secret) {
                return None;
            }
            let key = Box::new(SigningKey::expand(MlDsa87, &secret)?);
            let (mut coins, mut more) =
                (Box::new(Zeroizing::new([0; 32])), Box::new(Zeroizing::new([0; 32])));
            let mut stream = hash::oracle("seed-engine/firm-own", &[seed, fresh]);
            stream.squeeze(&mut coins[..]);
            stream.squeeze(&mut more[..]);
            Some((Signer { me, key, context: CONTEXT.to_vec(), coins, more, used: 0 }, public))
        })
    }

    /// The same under another context. It panics on more than 255 bytes.
    pub fn under(mut self, context: &[u8]) -> Signer {
        assert!(context.len() < 256);
        self.context = context.to_vec();
        self
    }

    /// Signs, hedged.
    pub fn sign(&mut self, kid: &Digest, tag: Tag, on: &Digest, values: &[u8]) -> Vec<u8> {
        ct::wiped!(1 << 12, {
            let (bytes, mut out, mut done) =
                (message(kid, tag, self.me, on, values), vec![0; SIGNATURE_BYTES], false);
            while !done {
                self.used += 1;
                let number = self.used.to_le_bytes();
                let hedge = hash::short(&self.coins, "seed-engine/firm-hedge", &[&self.more[..], &number]);
                done = self.key.sign(&self.context, &bytes, &hedge, &mut out);
            }
            out
        })
    }

    fn draw(&self, number: u64) -> [u8; 64] {
        ct::wiped!(1 << 12, {
            let mut out = [0; 64];
            hash::prf(&self.coins, "seed-engine/firm-draw", &[&self.more[..], &number.to_le_bytes()])
                .squeeze(&mut out);
            out
        })
    }

    /// The next 64 bytes of its coins.
    pub fn coins(&mut self) -> [u8; 64] {
        self.used += 1;
        self.draw(self.used)
    }

    /// The first 64 bytes, which may serve all batches, runs and audits with distinct names.
    pub fn lasting(&self) -> [u8; 64] {
        self.draw(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_claim_holds_under_its_own_context_alone() {
        let all: [Option<&[u8]>; 3] = [None, Some(b"a"), Some(&[7; 255])];
        for (i, k) in (0..9).map(|x| (x / 3, x % 3)) {
            let (signer, key) = Signer::new(&[1; 32], 0, &[2; 64]).unwrap();
            let mut signer = all[i].into_iter().fold(signer, Signer::under);
            let roster = all[k].into_iter().fold(Roster::new(&[3; 64], &[key]).unwrap(), Roster::under);
            let signature = signer.sign(&[3; 64], Tag::Claim, &[4; 64], b"x");
            assert_eq!(roster.holds(Tag::Claim, 0, &[4; 64], b"x", &signature), i == k);
        }
    }

    /// A move copies the bytes of the struct, which hold no part of the coins.
    #[test]
    fn the_coins_stay_in_place() {
        let signer = Signer::new(&[1; 32], 0, &[2; 64]).unwrap().0;
        let at = signer.coins.as_ptr();
        assert_eq!(Box::new(signer).coins.as_ptr(), at);
    }
}
