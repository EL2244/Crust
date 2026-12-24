//! What ties values to their session: each share of zero with its label and input, the hashes of derived public
//! values that enter digests, and the keys that outlive a session. Parties that disagree on such an input get pads
//! that do not cancel, or tags that fail, before a secret shows.
use crate::channel::{Channel, PAIR_KEY};
use crate::classes::{KeyDist, Params, for_signers, named, narrow_for_signers};
use crate::committee::Committee;
use crate::convert::Weights;
use crate::field::{Fp, Fq};
use crate::hash::{Digest, g, hash, hash_owned, prf};
use crate::labels;
use crate::secret::Secret;
use crate::wire::write_values;

pub use crate::pads::pad_reveal;

/// The parameters of a key set when this many parties compute. Set 0 is FIPS 204's key, whose parameters follow the
/// number of signers. Sets 1 and 2 are the lopsided key, for up to 32 and up to 128 signers. Set 3 is FIPS 204's key with
/// the narrower dithers, whose parameters follow the number of signers too.
pub fn params(set: u8, signers: usize) -> Option<Params> {
    if set == 0 {
        for_signers(KeyDist::Fips204, signers)
    } else if set == 1 && signers <= 32 {
        named(32)
    } else if set == 2 && signers <= 128 {
        named(128)
    } else if set == 3 {
        narrow_for_signers(signers)
    } else {
        None
    }
}

/// The ML-KEM seed and the coin secret hk of an identity.
pub fn identity_keys(seed: &[u8; 64]) -> (Secret<Vec<u8>>, Secret<Vec<u8>>) {
    let (mut kem, mut coins) = (Secret::new(vec![0; 64]), Secret::new(vec![0; 64]));
    let mut stream = g(labels::IDENTITY, &[seed]);
    stream.fill(&mut kem);
    stream.fill(&mut coins);
    (kem, coins)
}

/// Whether a key may move from one committee to another: the order number rises, and no key is listed in both.
pub fn may_follow(old: &Committee, new: &Committee) -> bool {
    new.order() > old.order() && old.shares_no_key(new)
}

/// The key that a share keeps for the party at this place, in place of the pair key of the session that writes it.
pub fn stored_key(channel: &Channel, other: usize) -> Secret<[u8; PAIR_KEY]> {
    let (low, high) = channel.pair_numbers(other);
    Secret::new(prf(channel.key(other), labels::STORED, &[&low, &high, &channel.sid]).bytes())
}

/// lw, the hash of the signers' Lagrange weights mod P and mod q.
pub fn lagrange_hash(channel: &Channel) -> Digest {
    let (mut mod_p, mut mod_q) = (Vec::new(), Vec::new());
    for place in 0..channel.parties.signers.len() {
        mod_p.push(channel.parties.lagrange::<Fp>(place));
        mod_q.push(channel.parties.lagrange::<Fq>(place));
    }
    hash(labels::LAGRANGE, &[&write_values(&mod_p), &write_values(&mod_q)])
}

/// The pad on key generation's conversion, right after the final check.
pub fn pad_conversion(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(labels::LOAD, &[channel.digest.to_vec()], values);
}

/// The pad on the loading of the key, right after the final check.
pub fn pad_loading(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(labels::LOAD, &[channel.digest.to_vec(), lagrange_hash(channel).to_vec()], values);
}

/// The share of zero in the additive share of s1, right after the final check.
pub fn pad_key_share(channel: &Channel, values: &mut [Fq]) {
    channel.add_zero(labels::SHARE, &[channel.digest.to_vec(), lagrange_hash(channel).to_vec()], values);
}

/// The share of zero that re-randomises the shares of the nonces, right after the final check.
pub fn pad_nonces(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(labels::NONCE_PAD, &[channel.digest.to_vec(), lagrange_hash(channel).to_vec()], values);
}

/// The pad on a message of online round 1 to 4.
pub fn pad_online(channel: &Channel, round: u8, values: &mut [Fp]) {
    channel.add_zero(labels::ONLINE, &[vec![round], channel.digest.to_vec()], values);
}

/// Takes the picks into the digest: for each attempt its offset and commitment hash, or an empty part.
pub fn bind_picks(channel: &mut Channel, picks: &[Vec<u8>]) {
    let mut parts = vec![channel.digest.to_vec()];
    for i in 0..picks.len() {
        parts.push(picks[i].to_vec());
    }
    channel.digest = hash_owned(labels::PICK, &parts);
}

/// Takes the vectors of toss 4 into the digest, so parties that derive other vectors fail the next echo between them. No
/// two lists of words have the same bytes, since write_values refuses a word of over 44 bits.
pub fn bind_vectors(channel: &mut Channel, vectors: &[Vec<Fp>]) {
    let mut parts = vec![channel.digest.to_vec()];
    for l in 0..vectors.len() {
        parts.push(write_values(&vectors[l]));
    }
    channel.digest = hash_owned(labels::VECTORS, &parts);
}

/// Takes the weights in use into the digest, each plus 128 as one byte, so parties with other weights fail the next
/// echo. A weight outside [-128, 128) would share its byte with another, so it stops the call.
pub fn bind_weights(channel: &mut Channel, weights: &Weights) {
    let mut parts = vec![channel.digest.to_vec()];
    for j in 0..weights.len() {
        let mut bytes = Vec::with_capacity(weights[j].len());
        for k in 0..weights[j].len() {
            let byte = (weights[j][k] + 128) as u16;
            assert!(byte < 256, "a weight lies in [-128, 128)");
            bytes.push(byte as u8);
        }
        parts.push(bytes);
    }
    channel.digest = hash_owned(labels::WEIGHTS, &parts);
}

#[cfg(test)]
mod tests;
