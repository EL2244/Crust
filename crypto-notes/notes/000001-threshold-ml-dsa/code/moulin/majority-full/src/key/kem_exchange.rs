//! Pairwise keys (section 2 of specs/moulin-majority.md): each party encapsulates ML-KEM secrets to the parties with
//! which it shares a pairwise key, and forms the pairwise keys from the ciphertexts that it sent and
//! received. Key generation and resharing both open with this exchange in round 1.
use std::sync::Arc;

use crate::hash::{Digest, FOR_KEM, FOR_NONCE, Stream, prf};
use crate::key_share::Committee;
use crate::link::{Line, Link, PAIR_KEY, PairKeys, Received};
use crate::participant::host::kem_valid;
use crate::prep;
use crate::quorum::{Quorum, Side};
use crate::rounds::CIPHERTEXT;
use crate::secret::Secret;
use crate::task::Task;
use crate::wire::Field;
use crate::{End, Test, check};

/// Round 1 of key generation or resharing. Every field after the first carries the ciphertexts after the
/// nonce. The reply fixes the run identifier, and the party then forms the pairwise keys under `context` and
/// the run keys.
pub async fn exchange_keys(
    link: &mut Link,
    task: &Task,
    (committees, context): ([&Committee; 2], &Digest),
    fields: Vec<Field>,
    keys: Secret<Vec<u8>>,
) -> Result<(), End> {
    let (sent, secrets, data) = k1_data(link, committees, fields.len())?;
    let received = link.open(task, fields, data).await?;
    k1_keys(link, &received, context, (&sent, &secrets), keys);
    Ok(())
}

/// The ciphertexts, their secrets and the data of round 1: the nonce in the first field, then the party's
/// ciphertexts in each field that follows.
fn k1_data(
    link: &mut Link,
    committees: [&Committee; 2],
    count: usize,
) -> Result<(Secret<Vec<u8>>, Secret<Vec<u8>>, Vec<Vec<u8>>), End> {
    let (sent, secrets) = encapsulate_fresh(&mut link.line, &link.quorum, link.place, committees)?;
    let nonce = prep::nonce(&mut link.line.fresh(FOR_NONCE)?);
    let mut data = Vec::with_capacity(count);
    data.push(nonce);
    for _ in 1..count {
        data.push(sent.to_vec());
    }
    Ok((sent, secrets, data))
}

/// Forms the pairwise keys from the ciphertexts that the party sent and received, then derives the run keys.
fn k1_keys(
    link: &mut Link,
    received: &Received,
    context: &Digest,
    (sent, secrets): (&[u8], &[u8]),
    keys: Secret<Vec<u8>>,
) {
    let mut got = Vec::new();
    for i in 1..received.count() {
        got.extend_from_slice(received.private(i));
    }
    link.keys = pair_keys(link, context, (sent, secrets, &got), keys);
    link.key_run();
}

/// Encapsulates on fresh randomness for round 1, and returns the ciphertexts and their secrets.
fn encapsulate_fresh(
    line: &mut Line,
    quorum: &Quorum,
    place: usize,
    committees: [&Committee; 2],
) -> Result<(Secret<Vec<u8>>, Secret<Vec<u8>>), End> {
    let mut fresh = line.fresh(FOR_KEM)?;
    encapsulate(quorum, place, (committees[0], committees[1]), &mut fresh)
}

/// Passes if the ML-KEM encapsulation key of a party passes the input check of FIPS 203 and is not blank.
pub fn host(committee: &Committee, party: u8) -> Result<(), End> {
    check(Test::KemInput, kem_valid(committee.key(party)))
}

/// One ciphertext for each place with which this party makes a pairwise key, in rising order, and the secrets
/// in them, each encapsulated on 32 bytes of the stream. The committees are those of S and of the new
/// parties.
pub fn encapsulate(
    quorum: &Quorum,
    place: usize,
    (old, new): (&Committee, &Committee),
    fresh: &mut Stream,
) -> Result<(Secret<Vec<u8>>, Secret<Vec<u8>>), End> {
    let (mut ciphertexts, mut secrets) = (Secret::new(Vec::new()), Secret::new(Vec::new()));
    let all = quorum.places(Side::All);
    for other in all.start..all.end {
        if other != place && quorum.made(place, other) {
            let (committee, party) = (if quorum.is_new(other) { new } else { old }, quorum.point(other));
            host(committee, party)?;
            let made = clearing!(encapsulate_to(committee.key(party), fresh, &mut ciphertexts, &mut secrets));
            // The key passed the input check just above, and encapsulation fails on no other key.
            crate::guard::hold(made);
        }
    }
    Ok((ciphertexts, secrets))
}

/// Appends a ciphertext to this encapsulation key, made on 32 bytes of the stream, and appends its secret.
/// Returns false if encapsulation fails.
fn encapsulate_to(
    key: &[u8],
    fresh: &mut Stream,
    ciphertexts: &mut Secret<Vec<u8>>,
    secrets: &mut Secret<Vec<u8>>,
) -> bool {
    let coins: Secret<[u8; 32]> = Secret::new(fresh.bytes::<32>());
    match crate::participant::host::encapsulate(key, &coins) {
        Some((ciphertext, secret)) => {
            ciphertexts.extend_from_slice(&ciphertext);
            secrets.extend_from_slice(&*secret);
            true
        }
        None => false,
    }
}

/// Puts `k_ij` at each place with which this party makes a pairwise key, from the ciphertexts that the party
/// sent, their secrets and the ciphertexts that it received, whose lengths `Test::Encoding` has checked. The
/// context is the hash of the committee, or of the task in a resharing.
pub fn pair_keys(
    link: &mut Link,
    context: &Digest,
    made: (&[u8], &[u8], &[u8]),
    mut keys: Secret<Vec<u8>>,
) -> PairKeys {
    let all = link.quorum.places(Side::All);
    let mut k = 0;
    for j in all.start..all.end {
        if j != link.place && link.quorum.made(link.place, j) {
            clearing!(pair_key_at(link, context, made, (j, k), &mut keys));
            k += 1;
        }
    }
    Arc::new(keys)
}

/// Puts `k_ij` at place `j`, the `k`-th place with which this party makes a pairwise key, from the `k`-th
/// ciphertext sent and received and the `k`-th secret.
fn pair_key_at(
    link: &mut Link,
    context: &Digest,
    (sent, secrets, got): (&[u8], &[u8], &[u8]),
    (j, k): (usize, usize),
    keys: &mut [u8],
) {
    let from = &got[CIPHERTEXT * k..][..CIPHERTEXT];
    let secret = link.line.decapsulate(from);
    let i = link.place;
    let (own, other) = (link.quorum.part(i), link.quorum.part(j));
    let ciphertexts = (&sent[CIPHERTEXT * k..][..CIPHERTEXT], from);
    let key = pair_key((&own, &other), i < j, context, ciphertexts, (&secrets[32 * k..][..32], &secret[..]));
    keys[PAIR_KEY * j..][..PAIR_KEY].copy_from_slice(&*key);
}

/// `k_ij` at party i: the XOR of the two halves made from the ciphertexts ct_ij and ct_ji and their secrets
/// K_ij and K_ji. The parties are encoded as the run writes them.
pub fn pair_key(
    parties: (&[u8], &[u8]),
    lower: bool,
    context: &Digest,
    sent: (&[u8], &[u8]),
    secrets: (&[u8], &[u8]),
) -> Secret<[u8; PAIR_KEY]> {
    let ciphertexts = if lower { sent } else { (sent.1, sent.0) };
    let mut key = half(secrets.0, parties, context, ciphertexts);
    let other = half(secrets.1, (parties.1, parties.0), context, ciphertexts);
    for b in 0..PAIR_KEY {
        key[b] ^= other[b];
    }
    key
}

/// One party's half of `k_ij`: the PRF on the secret that it encapsulated, over the two parties in its order,
/// the context and the ciphertexts, the lower party's first.
fn half(
    secret: &[u8],
    parties: (&[u8], &[u8]),
    context: &Digest,
    ciphertexts: (&[u8], &[u8]),
) -> Secret<[u8; PAIR_KEY]> {
    Secret::new(
        prf(secret, "pair", &[parties.0, parties.1, context, ciphertexts.0, ciphertexts.1])
            .bytes::<PAIR_KEY>(),
    )
}
