//! A small chain for the tests: keys from fixed seeds, signed by a public ML-DSA crate.
#![allow(dead_code)]

use chain_core::{
    Digest, NONE,
    committee::{Committee, Member},
    hash,
    header::{Header, domain_after, epoch},
    list,
    vote::{self, Proposal, Subject},
};
use harness::{
    seed,
    stock::{Set, Signer},
};

pub const LENGTH: u64 = 10;

/// A committee with its secret keys.
pub struct Group {
    pub signers: Vec<Signer>,
    pub committee: Committee,
}

impl Group {
    /// Members `first` to `first + n - 1`, with the keys of this `term`.
    pub fn new(first: u64, n: u64, term: &str) -> Group {
        let signers: Vec<Signer> =
            (first..first + n).map(|i| Signer::from_seed(Set::MlDsa65, &seed::fixed(term, i))).collect();
        let members = (first..).zip(&signers).map(|(i, signer)| Member {
            id: hash::identity(&i.to_be_bytes()),
            key: signer.public_key().try_into().unwrap(),
        });
        Group { committee: Committee::new(members.collect()).unwrap(), signers }
    }

    pub fn digest(&self) -> Digest {
        self.committee.digest()
    }

    pub fn sign(&self, who: usize, domain: &Digest, body: &[u8]) -> Vec<u8> {
        self.signers[who].sign(b"", &vote::message(domain, who, body))
    }

    pub fn list(&self, who: &[usize], domain: &Digest, body: &[u8]) -> Vec<u8> {
        let mut out = list::encode_head(self.signers.len(), who).unwrap();
        for &i in who {
            out.extend(self.sign(i, domain, body));
        }
        out
    }

    /// Finalize votes on `header` in this view, under the domain that the header names.
    pub fn finalize(&self, who: &[usize], header: &Header, view: u64) -> Vec<u8> {
        let body = vote::body(&Subject::Finalize(proposal(header, view)));
        self.list(who, &header.domain, &body)
    }

    /// Attestations of `header`, under the domain that the header names.
    pub fn attest(&self, who: &[usize], header: &Header) -> Vec<u8> {
        let body = vote::attestation(header.height, &header.digest());
        self.list(who, &header.domain, &body)
    }
}

pub fn proposal(header: &Header, view: u64) -> Proposal {
    Proposal {
        epoch: epoch(LENGTH, header.height),
        view,
        parent: view - 1,
        payload: header.digest().to_vec(),
    }
}

pub fn genesis(first: &Group) -> Header {
    Header { height: 0, parent: NONE, domain: NONE, next: first.digest(), body: hash::data(b"launch") }
}

pub fn child(parent: &Header, next: Digest) -> Header {
    Header {
        height: parent.height + 1,
        parent: parent.digest(),
        domain: domain_after(parent),
        next,
        body: hash::data(&parent.height.to_be_bytes()),
    }
}

/// The headers from genesis to height `top`, with turns at the heights named.
pub fn chain(first: &Group, turns: &[(u64, &Group)], top: u64) -> Vec<Header> {
    let mut headers = vec![genesis(first)];
    for height in 1..=top {
        let next = turns.iter().find(|t| t.0 == height).map_or(NONE, |t| t.1.digest());
        headers.push(child(headers.last().unwrap(), next));
    }
    headers
}
