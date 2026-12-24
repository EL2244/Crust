//! A party's identity, and the committee that holds a key.
use crate::binding;
use crate::channel::same;
use crate::classes::Params;
use crate::error::{Abort, check};
use crate::ext::{KEM_KEY, kem_public};
use crate::hash::{Digest, hash};
use crate::labels;
use crate::secret::{Secret, erase};

/// A party's secrets for one committee: an ML-KEM-1024 key for its pair keys, and the secret of its coins. A party
/// draws a fresh identity for each committee that it joins, and keeps it beside its share.
pub struct Identity {
    pub(crate) kem: Secret<Vec<u8>>,
    pub(crate) coins: Secret<Vec<u8>>,
    public: Vec<u8>,
}

impl Identity {
    /// The identity of a secret seed of 64 uniform bytes.
    pub fn new(mut seed: [u8; 64]) -> Self {
        let identity = Self::of(&seed);
        erase(&mut seed);
        identity
    }

    fn of(seed: &[u8; 64]) -> Self {
        ct::wiped!(1 << 18, {
            let (kem, coins) = binding::identity_keys(seed);
            Self { public: kem_public(&kem), kem, coins }
        })
    }

    /// The public key, which a committee lists.
    pub fn public_key(&self) -> &[u8] {
        &self.public
    }
}

/// Hidden accessors for the crates built on this one (feature internals). They read secrets.
#[cfg(feature = "internals")]
#[doc(hidden)]
impl Identity {
    /// The secret of the identity's coins.
    pub fn coin_secret(&self) -> &Secret<Vec<u8>> {
        &self.coins
    }
}

/// The bytes before the keys, and after them: a label of 32 bytes and an order number of 8.
const HEAD: usize = 3;
const TRAILER: usize = 40;

/// A threshold T, a key set, the public keys of N parties, a label and an order number. Party i holds the i-th key.
#[derive(Clone, Debug)]
pub struct Committee(Vec<u8>);

impl Committee {
    /// The committee of these public keys. Key set 0 is FIPS 204's distribution of keys, sets 1 and 2 are the lopsided
    /// key for up to 32 and up to 128 signers, set 3 is FIPS 204's key with the narrower dithers, and sets 5 and 6 are
    /// FIPS 204's key for blocks.
    pub fn new(threshold: u8, set: u8, keys: &[Vec<u8>], label: [u8; 32], order: u64) -> Option<Self> {
        let (mut bytes, mut formed) = (vec![threshold, keys.len() as u8, set], keys.len() <= 128);
        for i in 0..keys.len() {
            formed &= keys[i].len() == KEM_KEY;
            bytes.extend_from_slice(&keys[i]);
        }
        bytes.extend_from_slice(&label);
        bytes.extend_from_slice(&order.to_le_bytes());
        if formed { Self::read(&bytes) } else { None }
    }

    /// The committee of these bytes, if 2 <= T <= N <= 128, its key set serves T signers, and its keys differ.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < HEAD || bytes.len() != HEAD + KEM_KEY * bytes[1] as usize + TRAILER {
            return None;
        }
        let committee = Self(bytes.to_vec());
        let (t, n) = (committee.threshold(), committee.size());
        if t < 2 || t > n || n > 128 || committee.key_params(t).is_err() {
            return None;
        }
        let mut distinct = true;
        for i in 0..n {
            distinct &= committee.first_place(committee.key(i as u8 + 1)) == i;
        }
        if distinct { Some(committee) } else { None }
    }

    /// The bytes that read takes.
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }

    /// The hash by which tasks name the committee.
    pub fn hash(&self) -> Digest {
        hash(labels::COMMITTEE, &[&self.0])
    }

    /// T.
    pub fn threshold(&self) -> usize {
        self.0[0] as usize
    }

    /// N.
    pub fn size(&self) -> usize {
        self.0[1] as usize
    }

    /// The key set.
    pub fn set(&self) -> u8 {
        self.0[2]
    }

    /// The order number. A resharing goes only to a committee with a greater one.
    pub fn order(&self) -> u64 {
        let (at, mut bytes) = (HEAD + KEM_KEY * self.size() + 32, [0; 8]);
        bytes.copy_from_slice(&self.0[at..at + 8]);
        u64::from_le_bytes(bytes)
    }

    /// C1: the parameters under which this many parties sign, if the key set serves so many.
    pub fn params(&self, signers: usize) -> Result<Params, Abort> {
        match binding::params(self.set(), signers) {
            Some(params) => Ok(params),
            None => Err(Abort::Task),
        }
    }

    inner! {
        /// The public key of the party with this index, from 1 to N.
        pub(crate) fn key(&self, index: u8) -> &[u8] {
            let start = HEAD + KEM_KEY * (index as usize - 1);
            &self.0[start..start + KEM_KEY]
        }
    }

    /// The indices 1 to N.
    pub fn indices(&self) -> Vec<u8> {
        let mut indices = Vec::with_capacity(self.size());
        for i in 0..self.size() {
            indices.push(i as u8 + 1);
        }
        indices
    }

    /// The first place, from 0, that holds this key, or N if none does.
    fn first_place(&self, key: &[u8]) -> usize {
        let mut found = self.size();
        for i in 0..self.size() {
            if found == self.size() && same(self.key(i as u8 + 1), key) {
                found = i;
            }
        }
        found
    }

    /// C1: the place of this identity, from 0.
    pub fn place_of(&self, identity: &Identity) -> Result<usize, Abort> {
        let place = self.first_place(&identity.public);
        check(Abort::Task, place < self.size())?;
        Ok(place)
    }

    /// Whether no key is listed in both committees.
    pub fn shares_no_key(&self, other: &Committee) -> bool {
        let mut apart = true;
        for i in 0..self.size() {
            apart &= other.first_place(self.key(i as u8 + 1)) == other.size();
        }
        apart
    }

    /// Whether these indices rise and name T or more parties of the committee.
    pub fn is_quorum(&self, signers: &[u8]) -> bool {
        let (mut holds, mut last) = (signers.len() >= self.threshold(), 0);
        for i in 0..signers.len() {
            holds &= last < signers[i] && signers[i] as usize <= self.size();
            last = signers[i];
        }
        holds
    }
}

/// The key sets of FIPS 204's key for blocks, of up to 40 and up to 128 signers. params refuses them, so no batch runs on
/// such a key.
pub const BLOCKS: u8 = 5;
pub const WIDE_BLOCKS: u8 = 6;

impl Committee {
    /// C1 of key generation and resharing: the parameters of the key set. Both sets for blocks take those of set 0.
    pub(crate) fn key_params(&self, signers: usize) -> Result<Params, Abort> {
        let blocks = self.set() == WIDE_BLOCKS || self.set() == BLOCKS && signers <= 40;
        match binding::params(if blocks { 0 } else { self.set() }, signers) {
            Some(params) => Ok(params),
            None => Err(Abort::Task),
        }
    }
}

#[cfg(test)]
mod tests;
