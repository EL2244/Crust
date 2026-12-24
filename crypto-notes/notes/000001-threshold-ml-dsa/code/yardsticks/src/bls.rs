//! Threshold and aggregate BLS on BLS12-381, by the primitives of commonware-cryptography.
//!
//! The variant MinSig has signatures of 48 bytes and keys of 96, and MinPk the reverse. Sums of keys and
//! of signatures are formed by blst, the engine under that library, with no subgroup check of each
//! summand. The sum alone is checked, as in the aggregate verification of the BLS signature draft, and
//! summands are checked one by one only to name a cheater. With one message for each signer, blst also
//! forms the product of pairings.

use crate::{Error, bitmap, derive};
use blst::blst_fp12;
use commonware_codec::{Copying, DecodeExt, Encode};
use commonware_cryptography::bls12381::dkg::feldman_desmedt::deal_anonymous;
use commonware_cryptography::bls12381::primitives::group::{G1, G2, Private, Scalar, Share};
use commonware_cryptography::bls12381::primitives::ops::{self, aggregate, threshold};
use commonware_cryptography::bls12381::primitives::sharing::{Mode, Sharing};
use commonware_cryptography::bls12381::primitives::variant::PartialSignature;
pub use commonware_cryptography::bls12381::primitives::variant::{MinPk, MinSig, Variant};
use commonware_math::algebra::{Additive, CryptoGroup, Field, Ring};
use commonware_parallel::Sequential;
use commonware_utils::iter::NonEmpty;
use commonware_utils::{Faults, N3f1, Participant};
use num_traits::ToPrimitive;
use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::SeedableRng;
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use std::num::NonZeroU32;

/// The library signs the length of this namespace, the namespace and then the message.
pub const NAMESPACE: &[u8] = b"yardsticks/bls";

/// The threshold of a simple majority, for 2 of 3 and 3 of 5.
#[derive(Clone)]
pub(crate) struct Majority;

impl Faults for Majority {
    fn max_faults(n: impl ToPrimitive) -> u32 {
        n.to_u32().unwrap_or(0).saturating_sub(1) / 2
    }
}

/// What blst forms for a variant: sums of encoded points, with no subgroup check of each summand, and
/// products of pairings.
pub trait Sums: Variant {
    /// Adds encoded keys. The error gives the place of the first key that does not decode.
    fn add_keys(keys: &[&[u8]]) -> Result<Vec<u8>, usize>;

    /// Adds encoded signatures, each times its weight when weights are given (32 bytes for each, least
    /// significant first). The error gives the place of the first signature that does not decode.
    fn add_signatures(signatures: &[&[u8]], weights: &[u8]) -> Result<Vec<u8>, usize>;

    /// Checks that the pairings of each key with its hashed message multiply to the pairing of the
    /// generator with the signature. The lists are equally long and not empty, and hold no identity.
    fn pairings_match(keys: &[Self::Public], hashes: &[Self::Signature], signed: Self::Signature) -> bool;
}

/// The product of the Miller loops of the pairs, before the final exponentiation.
fn miller(first: &[G1], second: &[G2]) -> blst_fp12 {
    blst_fp12::miller_loop_n(&G2::batch_to_affine(second), &G1::batch_to_affine(first))
}

macro_rules! sums {
    ($variant:ty, $engine:ident, $miller:expr) => {
        impl Sums for $variant {
            fn add_keys(keys: &[&[u8]]) -> Result<Vec<u8>, usize> {
                let mut decoded = Vec::with_capacity(keys.len());
                for (place, key) in keys.iter().enumerate() {
                    decoded.push(blst::$engine::PublicKey::uncompress(key).map_err(|_| place)?);
                }
                let all: Vec<&blst::$engine::PublicKey> = decoded.iter().collect();
                let sum = blst::$engine::AggregatePublicKey::aggregate(&all, false).map_err(|_| 0usize)?;
                Ok(sum.to_public_key().compress().to_vec())
            }

            fn add_signatures(signatures: &[&[u8]], weights: &[u8]) -> Result<Vec<u8>, usize> {
                let mut decoded = Vec::with_capacity(signatures.len());
                for (place, signature) in signatures.iter().enumerate() {
                    decoded.push(blst::$engine::Signature::uncompress(signature).map_err(|_| place)?);
                }
                let sum = if weights.is_empty() {
                    let all: Vec<&blst::$engine::Signature> = decoded.iter().collect();
                    blst::$engine::AggregateSignature::aggregate(&all, false)
                } else {
                    blst::$engine::AggregateSignature::aggregate_with_randomness(
                        &decoded, weights, 255, false,
                    )
                };
                Ok(sum.map_err(|_| 0usize)?.to_signature().compress().to_vec())
            }

            fn pairings_match(
                keys: &[Self::Public],
                hashes: &[Self::Signature],
                signed: Self::Signature,
            ) -> bool {
                let right = $miller(&[Self::Public::generator()], &[signed]);
                blst_fp12::finalverify(&$miller(keys, hashes), &right)
            }
        }
    };
}

sums!(MinSig, min_sig, |keys, signatures| miller(signatures, keys));
sums!(MinPk, min_pk, miller);

fn signature<V: Variant>(bytes: &[u8]) -> Result<V::Signature, Error> {
    V::Signature::decode(Copying(bytes)).map_err(|_| Error::Malformed)
}

fn public<V: Variant>(bytes: &[u8]) -> Result<V::Public, Error> {
    V::Public::decode(Copying(bytes)).map_err(|_| Error::Malformed)
}

/// Verifies one signature under one key: a group key, a sum of keys or a party's own. Decoding checks
/// that the key and the signature lie in their groups and are not the identity.
pub fn verify<V: Variant>(key: &[u8], message: &[u8], signed: &[u8]) -> Result<(), Error> {
    ops::verify_message::<V>(&public::<V>(key)?, NAMESPACE, message, &signature::<V>(signed)?)
        .map_err(|_| Error::Invalid)
}

/// CoreAggregateVerify of the draft (version 06, section 2.9) on keys that were checked. Keys that share a
/// message are added first, and a sum must not be the identity, or keys that cancel would seem to have signed.
fn verify_pairs<V: Sums>(pairs: &[(V::Public, &[u8])], signed: &[u8]) -> Result<(), Error> {
    if pairs.is_empty() {
        return Err(Error::Threshold);
    }
    let signed = signature::<V>(signed)?;
    let (mut places, mut keys, mut hashes) = (HashMap::new(), Vec::new(), Vec::new());
    for (key, message) in pairs {
        let place = *places.entry(*message).or_insert(keys.len());
        if place < keys.len() {
            keys[place] += key;
        } else {
            keys.push(*key);
            hashes.push(ops::hash_with_namespace::<V>(V::MESSAGE, NAMESPACE, message));
        }
    }
    if keys.contains(&V::Public::zero()) || !V::pairings_match(&keys, &hashes, signed) {
        return Err(Error::Invalid);
    }
    Ok(())
}

/// AggregateVerify of the scheme with proofs of possession: one signature over pairs of a key and its
/// message, where messages may repeat. Each key is checked as in `verify`. The caller admitted each key
/// with its proof of possession, or trusts whoever did.
pub fn aggregate_verify<V: Sums>(pairs: &[(&[u8], &[u8])], signed: &[u8]) -> Result<(), Error> {
    let mut decoded = Vec::with_capacity(pairs.len());
    for (key, message) in pairs {
        decoded.push((public::<V>(key)?, *message));
    }
    verify_pairs::<V>(&decoded, signed)
}

/// Checks that identifiers ascend and lie between 1 and the number of parties.
fn ascending(ids: impl Iterator<Item = u16>, parties: usize) -> Result<(), Error> {
    let mut last = 0;
    for id in ids {
        if id <= last || usize::from(id) > parties {
            return Err(Error::Malformed);
        }
        last = id;
    }
    Ok(())
}

/// The Lagrange weights at zero of the signers with these identifiers, as blst takes them. Party i holds
/// the value of the polynomial at i.
fn lagrange(ids: &[u16]) -> Vec<u8> {
    let mut weights = Vec::with_capacity(32 * ids.len());
    for (i, own) in ids.iter().enumerate() {
        let x = Scalar::from_u64(u64::from(*own));
        let (mut numerator, mut denominator) = (Scalar::one(), Scalar::one());
        for (j, other) in ids.iter().enumerate() {
            if j != i {
                let y = Scalar::from_u64(u64::from(*other));
                denominator *= &(y.clone() - &x);
                numerator *= &y;
            }
        }
        let mut bytes = (numerator * &denominator.inv()).encode().to_vec();
        // The library writes the most significant byte first.
        bytes.reverse();
        weights.extend_from_slice(&bytes);
    }
    weights
}

/// The public polynomial of a threshold key.
pub struct Group<V: Variant>(Sharing<V>);

/// One party's share of a threshold key.
pub struct KeyShare<V: Variant>(Box<Share>, PhantomData<V>);

/// A trusted dealer shares a fresh key. The library ties the threshold to a model of faults, so for N
/// parties it is either N - floor((N - 1) / 3) or N - floor((N - 1) / 2). The seed is hashed with both
/// numbers first.
pub fn deal<V: Variant>(
    seed: &[u8; 32],
    threshold: u16,
    parties: u16,
) -> Result<(Group<V>, Vec<KeyShare<V>>), Error> {
    let n = NonZeroU32::new(u32::from(parties)).ok_or(Error::Threshold)?;
    let rng = ChaCha20Rng::from_seed(derive(b"yardsticks/bls-deal", seed, &[threshold, parties]));
    let (sharing, shares) = if u32::from(threshold) == N3f1::quorum(parties) {
        deal_anonymous::<V, N3f1>(rng, Mode::NonZeroCounter, n)
    } else if u32::from(threshold) == Majority::quorum(parties) {
        deal_anonymous::<V, Majority>(rng, Mode::NonZeroCounter, n)
    } else {
        return Err(Error::Threshold);
    };
    // The list is read in place, so that it wipes each share when it goes.
    Ok((Group::new(sharing), shares.iter().cloned().map(KeyShare::new).collect()))
}

impl<V: Variant> Group<V> {
    /// Derives the public image of each share, by which a false part names its sender.
    pub(crate) fn new(sharing: Sharing<V>) -> Group<V> {
        sharing.precompute_partial_publics();
        Group(sharing)
    }
}

impl<V: Variant> KeyShare<V> {
    pub(crate) fn new(share: Share) -> KeyShare<V> {
        KeyShare(Box::new(share), PhantomData)
    }

    /// The identifier of the party, from 1.
    pub fn id(&self) -> u16 {
        self.0.index.get() as u16 + 1
    }

    /// Signs alone, with no nonce and no state.
    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        threshold::sign_message::<V>(&self.0, NAMESPACE, message).value.encode().to_vec()
    }
}

impl<V: Sums> Group<V> {
    /// The group key.
    pub fn key(&self) -> Vec<u8> {
        let key = self.0.public().encode().to_vec();
        ct::open_slice(&key);
        key
    }

    /// Interpolates the first T partial signatures into the group's signature, and checks it. If it
    /// fails, each of those parts is checked alone and the first false one is named. The identifiers
    /// ascend.
    pub fn recover(&self, message: &[u8], parts: &[(u16, Vec<u8>)]) -> Result<Vec<u8>, Error> {
        ascending(parts.iter().map(|(id, _)| *id), self.0.total().get() as usize)?;
        let t = self.0.required() as usize;
        if parts.len() < t {
            return Err(Error::Threshold);
        }
        let used = &parts[..t];
        let ids: Vec<u16> = used.iter().map(|(id, _)| *id).collect();
        let bytes: Vec<&[u8]> = used.iter().map(|(_, part)| &part[..]).collect();
        if let Ok(sum) = V::add_signatures(&bytes, &lagrange(&ids))
            && verify::<V>(&self.key(), message, &sum).is_ok()
        {
            return Ok(sum);
        }
        for (id, part) in used {
            let value = signature::<V>(part).map_err(|_| Error::Cheater(*id))?;
            let part = PartialSignature::<V> { index: Participant::new(u32::from(*id) - 1), value };
            if threshold::verify_message(&self.0, NAMESPACE, message, &part).is_err() {
                return Err(Error::Cheater(*id));
            }
        }
        Err(Error::Invalid)
    }
}

/// One party's own key, for aggregation.
pub struct Signer<V: Variant>(Box<Private>, V::Public);

impl<V: Variant> Signer<V> {
    /// Derives a key pair from a seed, which is hashed with a label first.
    pub fn new(seed: &[u8; 32]) -> Signer<V> {
        let seed = derive(b"yardsticks/bls-key", seed, &[]);
        let (private, public) = ops::keypair::<_, V>(&mut ChaCha20Rng::from_seed(seed));
        Signer(Box::new(private), public)
    }

    /// The public key and its proof of possession, which bars rogue keys.
    pub fn registration(&self) -> (Vec<u8>, Vec<u8>) {
        let proof = ops::sign_proof_of_possession::<V>(&self.0, NAMESPACE);
        (self.1.encode().to_vec(), proof.encode().to_vec())
    }

    /// Signs a message.
    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        ops::sign_message::<V>(&self.0, NAMESPACE, message).encode().to_vec()
    }
}

/// The decoded keys of all parties, each admitted with its proof of possession.
pub struct Registry<V: Variant>(Vec<V::Public>);

impl<V: Sums> Registry<V> {
    /// Checks all registrations in one batch, with weights drawn from the seed, and names a false one.
    /// It then refuses a key that was registered twice and names nobody, since either place may hold
    /// the copy.
    pub fn new(registrations: &[(Vec<u8>, Vec<u8>)], seed: &[u8; 32]) -> Result<Registry<V>, Error> {
        if registrations.is_empty() || registrations.len() > usize::from(u16::MAX) {
            return Err(Error::Threshold);
        }
        let (mut keys, mut proofs, mut hashes) = (Vec::new(), Vec::new(), Vec::new());
        for (i, (key, proof)) in registrations.iter().enumerate() {
            let cheater = Error::Cheater(i as u16 + 1);
            let decoded = public::<V>(key).map_err(|_| cheater)?;
            proofs.push(signature::<V>(proof).map_err(|_| cheater)?);
            hashes.push(ops::hash_with_namespace::<V>(V::PROOF_OF_POSSESSION, NAMESPACE, key));
            keys.push(decoded);
        }
        let mut rng = ChaCha20Rng::from_seed(*seed);
        if V::batch_verify(&mut rng, &keys, &hashes, &proofs, &Sequential).is_err() {
            for (i, (key, proof)) in keys.iter().zip(&proofs).enumerate() {
                if ops::verify_proof_of_possession::<V>(key, NAMESPACE, proof).is_err() {
                    return Err(Error::Cheater(i as u16 + 1));
                }
            }
            return Err(Error::Invalid);
        }
        let mut seen = HashSet::new();
        if !registrations.iter().all(|(key, _)| seen.insert(key)) {
            return Err(Error::Malformed);
        }
        Ok(Registry(keys))
    }

    /// Adds signatures on one message into a certificate: a bitmap and one group element. If the sum
    /// fails, each signature is checked alone and the first false one is named.
    pub fn certify(&self, message: &[u8], signatures: &[(u16, Vec<u8>)]) -> Result<Vec<u8>, Error> {
        if signatures.is_empty() {
            return Err(Error::Threshold);
        }
        let mut certificate = bitmap::encode(signatures.iter().map(|(id, _)| *id), self.0.len())?;
        let bytes: Vec<&[u8]> = signatures.iter().map(|(_, signature)| &signature[..]).collect();
        if let Ok(sum) = V::add_signatures(&bytes, &[]) {
            certificate.extend_from_slice(&sum);
            if self.verify(signatures.len(), message, &certificate).is_ok() {
                return Ok(certificate);
            }
        }
        for (id, bytes) in signatures {
            let value = signature::<V>(bytes).map_err(|_| Error::Cheater(*id))?;
            let key = &self.0[usize::from(*id) - 1];
            if ops::verify_message::<V>(key, NAMESPACE, message, &value).is_err() {
                return Err(Error::Cheater(*id));
            }
        }
        Err(Error::Invalid)
    }

    /// Checks that at least the threshold of listed parties signed the message.
    pub fn verify(&self, threshold: usize, message: &[u8], certificate: &[u8]) -> Result<(), Error> {
        let (signers, signed) = bitmap::decode(certificate, threshold, self.0.len())?;
        let signed = aggregate::Signature::<V>::decode(Copying(signed)).map_err(|_| Error::Malformed)?;
        let keys = NonEmpty::try_new(signers.iter().map(|i| &self.0[*i])).ok_or(Error::Threshold)?;
        let key = aggregate::combine_public_keys::<V, _>(keys);
        aggregate::verify_same_message::<V>(&key, NAMESPACE, message, &signed).map_err(|_| Error::Invalid)
    }

    /// Adds one signature for each pair of a signer and its message into one group element. If the sum
    /// fails, each signature is checked alone and the first false one is named.
    pub fn aggregate_each(&self, pairs: &[(u16, &[u8])], signatures: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
        ascending(pairs.iter().map(|(id, _)| *id), self.0.len())?;
        if pairs.is_empty() {
            return Err(Error::Threshold);
        }
        if signatures.len() != pairs.len() {
            return Err(Error::Malformed);
        }
        let bytes: Vec<&[u8]> = signatures.iter().map(|signature| &signature[..]).collect();
        if let Ok(sum) = V::add_signatures(&bytes, &[])
            && self.verify_each(pairs, &sum).is_ok()
        {
            return Ok(sum);
        }
        for ((id, message), bytes) in pairs.iter().zip(bytes) {
            let value = signature::<V>(bytes).map_err(|_| Error::Cheater(*id))?;
            let key = &self.0[usize::from(*id) - 1];
            if ops::verify_message::<V>(key, NAMESPACE, message, &value).is_err() {
                return Err(Error::Cheater(*id));
            }
        }
        Err(Error::Invalid)
    }

    /// Checks that each listed party signed the message beside it, as `aggregate_verify` does on keys
    /// that need no further check. The identifiers ascend.
    pub fn verify_each(&self, pairs: &[(u16, &[u8])], signed: &[u8]) -> Result<(), Error> {
        ascending(pairs.iter().map(|(id, _)| *id), self.0.len())?;
        let chosen: Vec<_> =
            pairs.iter().map(|(id, message)| (self.0[usize::from(*id) - 1], *message)).collect();
        verify_pairs::<V>(&chosen, signed)
    }
}

/// The same check by a verifier that stores the admitted keys as bytes. It adds the signers' keys and
/// checks the sum alone. The caller admitted each key with its proof of possession, or trusts whoever
/// did, and admitted no key twice.
pub fn verify_certificate<V: Sums>(
    keys: &[Vec<u8>],
    threshold: usize,
    message: &[u8],
    certificate: &[u8],
) -> Result<(), Error> {
    let (signers, signed) = bitmap::decode(certificate, threshold, keys.len())?;
    let chosen: Vec<&[u8]> = signers.iter().map(|i| &keys[*i][..]).collect();
    let sum = V::add_keys(&chosen).map_err(|_| Error::Malformed)?;
    verify::<V>(&sum, message, signed)
}
