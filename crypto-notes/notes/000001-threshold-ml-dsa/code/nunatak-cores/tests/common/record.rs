//! What a caller knows of a set-up from its own record.
#![allow(dead_code)]
use harness::seed::{Seeds, fixed};
use seed_engine::keys::{Keys, Origin, Terms};
use seed_engine::setup;
use zeroize::Zeroizing;

/// The public key that authenticates the links of the dealer of set-ups.
pub const DEALER: &[u8] = &[5; 32];

/// Fresh bytes for one call of each of n holders, drawn before their step and erased after it.
pub fn drawn<const N: usize>(seeds: Seeds, purpose: &str, n: usize, counter: u64) -> Zeroizing<Vec<[u8; N]>> {
    Zeroizing::new((0..n).map(|j| seeds.get(purpose, j, counter)).collect())
}

pub struct Record {
    /// The public key of the dealer, or none for a run.
    pub dealer: Option<&'static [u8]>,
    /// The holders' ML-KEM keys.
    pub kems: Vec<Vec<u8>>,
}

impl Record {
    /// A run among the holders of these secret ML-KEM keys.
    pub fn run(secret: &[[u8; 64]]) -> Record {
        Record { dealer: None, kems: secret.iter().map(setup::kem_key).collect() }
    }

    /// A dealt set-up, for the same holders in all tests.
    pub fn dealt(n: usize) -> Record {
        let secret: Zeroizing<Vec<_>> = Zeroizing::new((0..n as u64).map(|j| fixed("holders", j)).collect());
        Record { dealer: Some(DEALER), ..Record::run(&secret) }
    }

    pub fn origin(&self) -> Origin {
        self.dealer.map_or(Origin::Run, Origin::of)
    }

    /// The digest of the dealer's key.
    pub fn digest(&self) -> [u8; 64] {
        self.origin().encode()[1..].try_into().unwrap()
    }

    /// These terms with the digest of the holders.
    pub fn named(&self, terms: &Terms) -> Terms {
        Terms { holders: setup::holders(&self.kems).unwrap(), ..*terms }
    }

    /// The dealer's keys for all holders.
    pub fn deal(&self, terms: &Terms, seed: &[u8; 64]) -> Vec<Keys> {
        seed_engine::keys::deal(&self.named(terms), &self.digest(), seed).expect("a set-up")
    }

    /// Dealer and holders.
    pub fn names(&self) -> (Option<&[u8]>, &[Vec<u8>]) {
        (self.dealer, &self.kems)
    }

    /// Keys beside this record.
    pub fn with<'a>(&'a self, keys: &'a Keys) -> (&'a Keys, Option<&'a [u8]>, &'a [Vec<u8>]) {
        (keys, self.dealer, &self.kems)
    }

    /// Terms and name of a set-up, if the reports of all holders agree and name the origin of this record.
    pub fn reported(&self, keys: &[Keys]) -> Option<(Terms, [u8; 64])> {
        let report = |k: &Keys| (k.terms, k.name, k.origin());
        let (terms, name, origin) = report(&keys[0]);
        let agree = keys.len() == terms.n && keys.iter().all(|k| report(k) == report(&keys[0]));
        (agree && origin == self.origin()).then_some((terms, name))
    }
}
