//! Signature schemes for shielded approvals.
use prime_ledger::word::Word;
use prime_rows::signer192::LEDGER;
use prime_signer::{Hedge, Key, Params};

pub trait Scheme: Send + Sync {
    /// The number `alg` that an account commits to.
    fn alg(&self) -> u8;
    fn public(&self, seed: &Word) -> Word;
    /// Signs, using `hedge` wherever this build mixes further randomness into its signatures.
    fn sign(&self, seed: &Word, m: &Word, hedge: &Word) -> Vec<u8>;
    fn verify(&self, key: &Word, m: &Word, signature: &[u8]) -> bool;
}

/// Where a build of the hash signer uses the hedging word.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Build {
    /// Nowhere: the signature is the specified one.
    Specified,
    /// In the randomizer of the message digest.
    HedgedDigest,
    /// In the start of each search for a counter.
    HedgedCounters,
    /// Nowhere, but each search for a counter starts at another fixed place.
    OtherStart(u32),
}

/// The design's signer, at any parameters.
pub struct HashSigner {
    pub alg: u8,
    pub params: Params,
    pub build: Build,
}

impl HashSigner {
    /// The 29 kB set, with the ledger identifier of the circuits.
    pub fn full() -> HashSigner {
        HashSigner { alg: 1, params: Params::full(LEDGER), build: Build::Specified }
    }

    /// A set with 21 chains and three layers, on which a forgery after two uses of a one-time key takes seconds.
    pub fn small(build: Build) -> HashSigner {
        HashSigner { alg: 3, params: Params::new(LEDGER, 21, 23, (4, 8), 4, &[3, 3, 3]), build }
    }
}

impl Scheme for HashSigner {
    fn alg(&self) -> u8 {
        self.alg
    }

    fn public(&self, seed: &Word) -> Word {
        Key::new(&self.params, seed).public
    }

    fn sign(&self, seed: &Word, m: &Word, hedge: &Word) -> Vec<u8> {
        let hedge = match self.build {
            Build::Specified => Hedge::default(),
            Build::HedgedDigest => Hedge { randomizer: [hedge[0], hedge[1], hedge[2]], first_counter: 0 },
            Build::HedgedCounters => Hedge { randomizer: [0; 3], first_counter: hedge[0] as u32 },
            Build::OtherStart(first_counter) => Hedge { randomizer: [0; 3], first_counter },
        };
        Key::new(&self.params, seed).sign_hedged(m, &hedge).map_or(vec![], |s| s.to_bytes())
    }

    fn verify(&self, key: &Word, m: &Word, signature: &[u8]) -> bool {
        prime_signer::verify(&self.params, key, m, signature)
    }
}
