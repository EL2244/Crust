//! The calls into `chain-core` and `chain-scheme`.

use crate::alt::signer::Voter;
use chain_core::{DIGEST, Digest, committee::Committee, list};
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_utils::Participant;
use mldsa::Xof;

/// Whether `bytes` lists valid signatures on `body` by exactly `count` members.
pub fn check_list(committee: &Committee, domain: &Digest, body: &[u8], count: usize, bytes: &[u8]) -> bool {
    list::check(committee, domain, body, count, bytes)
}

/// cSHAKE256 of `data` under `label`, cut at 48 bytes.
pub fn hash(label: &[u8], data: &[u8]) -> Digest {
    let mut out = [0; DIGEST];
    Xof::labelled(label).with(data).finish().squeeze(&mut out);
    out
}

/// Stock verification under the empty context string.
pub fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    chain_core::ext::verify(key, message, signature)
}

impl<P: PublicKey, B: Backend> Voter for Party<P, B> {
    fn committee(&self) -> &Committee {
        self.voters().committee()
    }

    fn domain(&self) -> &Digest {
        self.voters().domain()
    }

    fn me(&self) -> Option<usize> {
        Some(Party::me(self)?.signer()?.into())
    }

    fn sign(&self, body: &[u8]) -> Option<Vec<u8>> {
        Some(Party::sign(self, body)?.1.as_ref().to_vec())
    }

    fn verify(&self, index: usize, body: &[u8], signature: &[u8]) -> bool {
        Party::verify(self, Participant::from_usize(index), body, signature)
    }

    fn mark(&self) -> &'static std::sync::atomic::AtomicBool {
        B::faulted()
    }
}
