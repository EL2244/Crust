//! One party's long-term state.

use crate::codec::{MALFORMED, Reader, SecretBytes};
use crate::sharing::weight;
use crate::{MAX_PARTIES, PartyId, PartySet};
use faest::{PublicKey, Scheme};
use tf_core::guard::guarded;
use tf_core::shake::{Xof, tagged_hash};
use tf_core::{Gf128, ct};
use tf_net::Result;

/// Who can use a key. It is chosen when the key is shared, and stored with every share.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    /// The number of key holders that sign together.
    pub threshold: usize,
    /// The number of parties, numbered last, that take part in the MPC but hold no share and never sign.
    ///
    /// One helper lets a 2-of-2 key use an honest-majority MPC. **Helpers count as corruptions**: any
    /// `threshold` parties, helpers or not, that pool what they saw of one run of the MPC can learn the key.
    pub helpers: usize,
}

tf_core::spare!(Access { threshold, helpers });

/// A threshold with no helpers.
impl From<usize> for Access {
    fn from(threshold: usize) -> Self {
        Self { threshold, helpers: 0 }
    }
}

impl Access {
    /// Whether this suits a group of `parties`, helpers included.
    pub(crate) fn fits(self, parties: usize) -> bool {
        parties <= MAX_PARTIES && (2..=parties.saturating_sub(self.helpers)).contains(&self.threshold)
    }

    pub(crate) fn to_bytes(self) -> [u8; 2] {
        [self.threshold as u8, self.helpers as u8]
    }
}

/// A share of a signing key.
///
/// The secrets are Shamir shares, over GF(2^128), of the key `k`, a random `xi` and the tag
/// `xi k + xi^3`. The tag lets the MPC detect a party that inputs anything but its real share.
/// A helper's secrets are zero.
#[derive(Clone)]
pub struct KeyShare {
    pub(crate) public_key: PublicKey,
    /// Names the run of key generation, since one key can be split more than once.
    pub(crate) group: [u8; 32],
    pub(crate) parties: usize,
    pub(crate) access: Access,
    /// A whole word, since padding could carry bytes from the stack out of a guarded call.
    pub(crate) me: usize,
    /// The shares of `k`, `xi` and the tag.
    pub(crate) secrets: Box<[Gf128; 3]>,
    /// Entry `j` is known to this party and to party `j` alone (and, after `keygen::split`, to the dealer until it erases it).
    pub(crate) pair_keys: Vec<[u8; 32]>,
}

tf_core::spare!(KeyShare { public_key, group, parties, access, me, secrets, pair_keys });

const _: () = assert!(size_of::<KeyShare>() == size_of::<PublicKey>() + 32 + size_of::<[usize; 8]>());
const _: fn(&KeyShare) -> usize = |share| share.me;
impl KeyShare {
    /// The group's public key, an ordinary FAEST′ or FAEST v3 key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public_key
    }

    /// The identity of this share's holder.
    pub fn me(&self) -> PartyId {
        self.me as PartyId
    }

    /// The fewest parties that can sign.
    pub fn threshold(&self) -> usize {
        self.access.threshold
    }

    /// The parties that hold a share, as opposed to helpers.
    pub fn holders(&self) -> PartySet {
        PartySet::all(self.parties - self.access.helpers)
    }

    /// All key holders and helpers.
    pub fn parties(&self) -> PartySet {
        PartySet::all(self.parties)
    }

    /// The encoding, which is secret and not encrypted.
    pub fn to_bytes(&self) -> SecretBytes {
        guarded(|| self.to_bytes_inner())
    }

    fn to_bytes_inner(&self) -> SecretBytes {
        let mut bytes = Vec::with_capacity(160 + 32 * self.parties);
        bytes.extend(self.public_key.scheme.id());
        bytes.extend(self.public_key.to_bytes());
        bytes.extend(self.group);
        bytes.extend([self.parties as u8, self.me()]);
        bytes.extend(self.access.to_bytes());
        self.secrets.iter().for_each(|secret| bytes.extend(secret.to_bytes()));
        bytes.extend(self.pair_keys.as_flattened());
        bytes.extend(checksum(&bytes));
        SecretBytes(bytes)
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        guarded(|| Self::from_bytes_inner(bytes))
    }

    fn from_bytes_inner(bytes: &[u8]) -> Result<Self> {
        let (body, sum) = bytes.split_last_chunk::<32>().ok_or(MALFORMED)?;
        let mut reader = Reader::new(body);
        let scheme = Scheme::from_id(reader.array()?).ok_or(MALFORMED)?;
        let public_key = PublicKey::from_bytes(scheme, &reader.array()?);
        let group = reader.array()?;
        let [parties, me, threshold, helpers] = reader.array()?.map(usize::from);
        let access = Access { threshold, helpers };
        if !ct::eq(sum, &checksum(body)) || !access.fits(parties) || me >= parties {
            return Err(MALFORMED);
        }
        let (secrets, pair_keys) = (reader.element_array()?, reader.bytes(32 * parties)?);
        let share = Self {
            public_key,
            group,
            parties,
            access,
            me,
            secrets: Box::new(secrets),
            pair_keys: pair_keys.as_chunks().0.to_vec(),
        };
        reader.finish().map(|()| share)
    }

    /// Names the key and the way it is shared; the same at every party.
    pub(crate) fn group_digest(&self) -> [u8; 32] {
        let shape = [&[self.parties as u8][..], &self.access.to_bytes()].concat();
        tagged_hash("threshold-faest group", &[&self.public_key.label(), &self.group, &shape]).bytes()
    }

    /// Names this share without depending on its secrets.
    pub fn fingerprint(&self) -> [u8; 32] {
        tagged_hash("threshold-faest share", &[&self.group_digest(), &[self.me()]]).bytes()
    }

    /// This party's summands of `k`, `xi` and the tag when exactly `signers` take part.
    pub(crate) fn summands(&self, signers: PartySet) -> [Gf128; 3] {
        let weight = weight(signers, self.me());
        self.secrets.map(|share| weight * share)
    }

    /// A pseudorandom function of `fields` that only this party and `other` can compute.
    pub(crate) fn pair_prf(&self, other: PartyId, fields: &[&[u8]]) -> Xof<136> {
        let (key, pair) = (&self.pair_keys[usize::from(other)], [self.me().min(other), self.me().max(other)]);
        tagged_hash("tfaest pair PRF", &[&[&key[..], &self.public_key.label(), &pair], fields].concat())
    }
}

impl Drop for KeyShare {
    fn drop(&mut self) {
        ct::wipe(&mut *self.secrets);
        ct::wipe(&mut self.pair_keys);
    }
}

/// The non-zero point at which `party` holds each sharing polynomial.
pub(crate) fn shamir_point(party: PartyId) -> Gf128 {
    Gf128::new(u128::from(party) + 1)
}

fn checksum(body: &[u8]) -> [u8; 32] {
    tagged_hash("threshold-faest key file", &[body]).bytes()
}
