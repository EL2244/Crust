//! Transparent coins: ids, policies, owner words and records (T1, T2 and T4 of the transparent rules).
use crate::b2::{self, B2};
use crate::check::{need, Checked};
use crate::word::{to_bytes, Word};

/// T1: the kind of the id of a transaction's output.
pub const OUTPUT: u8 = 1;
/// T1: the kind of the id that a coinbase takes as its input.
pub const COINBASE: u8 = 2;

pub fn output_id(txid: &Word, j: usize) -> Word {
    B2::new("id").int(OUTPUT as u64).word(txid).int(j as u64).finish()
}

pub fn coinbase_id(height: u32) -> Word {
    B2::new("id").int(COINBASE as u64).int(height as u64).finish()
}

/// Signature schemes for coins. The number fixes the lengths of a key and a signature on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    SlhDsa128f = 1,
    SlhDsa128s = 2,
    /// The shielded signer. The format has room for it, and this crate has no verifier, so its signatures fail.
    HashSigner = 3,
    MlDsa44 = 4,
    MlDsa65 = 5,
    MlDsa87 = 6,
}

macro_rules! slh {
    ($m:ident) => {
        mod $m {
            use fips205::traits::{KeyGen, SerDes, Signer, Verifier};
            use fips205::$m::*;
            fn keys(seed: &[u8; 48]) -> (PublicKey, PrivateKey) {
                let part = |i: usize| -> &[u8; 16] { seed[16 * i..16 * i + 16].try_into().unwrap() };
                KG::keygen_with_seeds(part(0), part(1), part(2))
            }
            pub fn public(seed: &[u8; 48]) -> Vec<u8> {
                keys(seed).0.into_bytes().to_vec()
            }
            pub fn sign(seed: &[u8; 48], m: &[u8]) -> Vec<u8> {
                keys(seed).1.try_sign(m, &[], false).unwrap().to_vec()
            }
            pub fn verify(key: &[u8], m: &[u8], sig: &[u8]) -> bool {
                let (Ok(key), Ok(sig)) = (key.try_into(), sig.try_into()) else { return false };
                PublicKey::try_from_bytes(key).is_ok_and(|k| k.verify(m, sig, &[]))
            }
        }
    };
}

macro_rules! ml {
    ($m:ident) => {
        mod $m {
            use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
            use fips204::$m::*;
            fn keys(seed: &[u8; 48]) -> (PublicKey, PrivateKey) {
                KG::keygen_from_seed(seed[..32].try_into().unwrap())
            }
            pub fn public(seed: &[u8; 48]) -> Vec<u8> {
                keys(seed).0.into_bytes().to_vec()
            }
            pub fn sign(seed: &[u8; 48], m: &[u8]) -> Vec<u8> {
                keys(seed).1.try_sign_with_seed(&[0; 32], m, &[]).unwrap().to_vec()
            }
            pub fn verify(key: &[u8], m: &[u8], sig: &[u8]) -> bool {
                let (Ok(key), Ok(sig)) = (key.try_into(), sig.try_into()) else { return false };
                PublicKey::try_from_bytes(key).is_ok_and(|k| k.verify(m, sig, &[]))
            }
        }
    };
}

slh!(slh_dsa_sha2_128f);
slh!(slh_dsa_sha2_128s);
ml!(ml_dsa_44);
ml!(ml_dsa_65);
ml!(ml_dsa_87);

impl Scheme {
    pub const ALL: [Scheme; 6] =
        [Scheme::SlhDsa128f, Scheme::SlhDsa128s, Scheme::HashSigner, Scheme::MlDsa44, Scheme::MlDsa65, Scheme::MlDsa87];

    pub fn from_number(n: u8) -> Option<Scheme> {
        Scheme::ALL.into_iter().find(|s| *s as u8 == n)
    }

    pub fn name(self) -> &'static str {
        ["SLH-DSA-128f", "SLH-DSA-128s", "hash signer", "ML-DSA-44", "ML-DSA-65", "ML-DSA-87"][self as usize - 1]
    }

    pub fn key_len(self) -> usize {
        use fips204::{ml_dsa_44, ml_dsa_65, ml_dsa_87};
        use fips205::{slh_dsa_sha2_128f as f, slh_dsa_sha2_128s as s};
        [f::PK_LEN, s::PK_LEN, 32, ml_dsa_44::PK_LEN, ml_dsa_65::PK_LEN, ml_dsa_87::PK_LEN][self as usize - 1]
    }

    pub fn signature_len(self) -> usize {
        use fips204::{ml_dsa_44, ml_dsa_65, ml_dsa_87};
        use fips205::{slh_dsa_sha2_128f as f, slh_dsa_sha2_128s as s};
        [f::SIG_LEN, s::SIG_LEN, 29_436, ml_dsa_44::SIG_LEN, ml_dsa_65::SIG_LEN, ml_dsa_87::SIG_LEN][self as usize - 1]
    }

    /// Verifies a signature on the 32 bytes of `m`, with an empty context string.
    pub fn verify(self, key: &[u8], m: &Word, sig: &[u8]) -> bool {
        let m = &to_bytes(m);
        match self {
            Scheme::SlhDsa128f => slh_dsa_sha2_128f::verify(key, m, sig),
            Scheme::SlhDsa128s => slh_dsa_sha2_128s::verify(key, m, sig),
            Scheme::HashSigner => false,
            Scheme::MlDsa44 => ml_dsa_44::verify(key, m, sig),
            Scheme::MlDsa65 => ml_dsa_65::verify(key, m, sig),
            Scheme::MlDsa87 => ml_dsa_87::verify(key, m, sig),
        }
    }
}

/// A signing key for coins, expanded from its seed at each use. Signing is deterministic.
#[derive(Clone)]
pub struct CoinKey {
    pub scheme: Scheme,
    seed: [u8; 48],
    pub public: Vec<u8>,
}

impl CoinKey {
    /// SLH-DSA reads the 48 bytes as its three seeds, and ML-DSA reads the first 32.
    pub fn new(scheme: Scheme, seed: [u8; 48]) -> CoinKey {
        let public = match scheme {
            Scheme::SlhDsa128f => slh_dsa_sha2_128f::public(&seed),
            Scheme::SlhDsa128s => slh_dsa_sha2_128s::public(&seed),
            Scheme::HashSigner => seed[..32].to_vec(),
            Scheme::MlDsa44 => ml_dsa_44::public(&seed),
            Scheme::MlDsa65 => ml_dsa_65::public(&seed),
            Scheme::MlDsa87 => ml_dsa_87::public(&seed),
        };
        CoinKey { scheme, seed, public }
    }

    pub fn digest(&self) -> Word {
        key_digest(&self.public)
    }

    pub fn sign(&self, m: &Word) -> Vec<u8> {
        let (seed, m) = (&self.seed, &to_bytes(m));
        match self.scheme {
            Scheme::SlhDsa128f => slh_dsa_sha2_128f::sign(seed, m),
            Scheme::SlhDsa128s => slh_dsa_sha2_128s::sign(seed, m),
            Scheme::HashSigner => vec![0; self.scheme.signature_len()],
            Scheme::MlDsa44 => ml_dsa_44::sign(seed, m),
            Scheme::MlDsa65 => ml_dsa_65::sign(seed, m),
            Scheme::MlDsa87 => ml_dsa_87::sign(seed, m),
        }
    }
}

pub fn key_digest(key: &[u8]) -> Word {
    B2::new("key").bytes(key).finish()
}

/// T2: `t` of the keys must sign, at or above the least height.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub scheme: Scheme,
    pub t: u8,
    pub least_height: u32,
    pub digests: Vec<Word>,
}

impl Policy {
    pub fn single(key: &CoinKey) -> Policy {
        Policy { scheme: key.scheme, t: 1, least_height: 0, digests: vec![key.digest()] }
    }

    pub fn word(&self) -> Word {
        let mut h = B2::new("policy");
        h.int(self.scheme as u64).int(self.t as u64).int(self.digests.len() as u64).int(self.least_height as u64);
        h.word(&b2::words("keys", &self.digests)).finish()
    }
}

/// T2: the owner word over a salt, a policy and an upgrade word.
pub fn owner_word(salt: &Word, policy: &Word, uw: &Word) -> Word {
    B2::new("owner").word(salt).word(policy).word(uw).finish()
}

/// T4: what the owners of the input `id` sign.
pub fn record_message(m: &Word, id: &Word) -> Word {
    B2::new("record").word(m).word(id).finish()
}

/// One signature in a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signer {
    pub seat: u8,
    pub key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// T4: the amount, the opening of the owner word, and the signatures. On the wire a seat that signs shows its key,
/// and any other seat shows its digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub amount: u64,
    pub salt: Word,
    pub uw: Word,
    pub policy: Policy,
    pub signers: Vec<Signer>,
}

impl Record {
    /// The owner word that the record opens.
    pub fn owner(&self) -> Word {
        owner_word(&self.salt, &self.policy.word(), &self.uw)
    }

    /// The tests on a parsed record that need no state but the height and the admitted schemes. The parser reads `t`
    /// signers, and hashes the key of each to get the digest at its seat.
    pub fn check(&self, m: &Word, id: &Word, height: u32, admitted: &[Scheme]) -> Checked<()> {
        let p = &self.policy;
        need("T2.threshold", 1 <= p.t && p.t as usize <= p.digests.len())?;
        need("T2.keys", p.digests.len() <= 16)?;
        need("C1.least-height", p.least_height <= height)?;
        need("T4.scheme", admitted.contains(&p.scheme))?;
        need("T4.seats", self.signers.windows(2).all(|s| s[0].seat < s[1].seat))?;
        let message = record_message(m, id);
        need("T4.signature", self.signers.iter().all(|s| p.scheme.verify(&s.key, &message, &s.signature)))
    }
}
