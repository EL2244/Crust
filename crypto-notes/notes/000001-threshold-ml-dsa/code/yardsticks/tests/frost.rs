//! FROST against a stock Ed25519 verifier, cheaters and malformed input.

mod common;

use common::ed25519_verifies;
use curve25519_dalek::constants::ED25519_BASEPOINT_COMPRESSED;
use curve25519_dalek::edwards::CompressedEdwardsY;
use yardsticks::Error;
use yardsticks::frost::{self, Group, KeyShare};
use yardsticks::frost_keygen::{self as keygen, HostKey, Session};

/// The encoding of the point of order two.
const ORDER_TWO: [u8; 32] = {
    let mut bytes = [0xff; 32];
    bytes[0] = 0xec;
    bytes[31] = 0x7f;
    bytes
};

/// A point of prime order plus the point of order two.
fn mixed(bytes: &[u8]) -> [u8; 32] {
    let decode = |b: &[u8]| CompressedEdwardsY::from_slice(b).unwrap().decompress().unwrap();
    (decode(bytes) + decode(&ORDER_TWO)).compress().to_bytes()
}

/// Encodings that no party may send as a point: the identity, the point of order two, a point with a
/// torsion part, the encodings of y + p for y below 19 with either sign, and the points with x = 0 and
/// the sign bit set.
fn false_points(valid: &[u8]) -> Vec<[u8; 32]> {
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let mut points = vec![identity, ORDER_TWO, mixed(valid)];
    for y in 0..19 {
        let mut wide = ORDER_TWO;
        wide[0] = 0xed + y;
        points.push(wide);
        wide[31] = 0xff;
        points.push(wide);
    }
    for mut point in [identity, ORDER_TWO] {
        point[31] |= 0x80;
        points.push(point);
    }
    points
}

/// Commitments of the signers, in order, with their nonces.
fn commit(signers: &[&KeyShare], salt: u8) -> (Vec<frost::Nonces>, Vec<(u16, [u8; 64])>) {
    signers.iter().map(|s| s.commit(&[salt; 64])).zip(signers).map(|((n, c), s)| (n, (s.id(), c))).unzip()
}

/// Runs a session with the given signers, and returns the list and the shares.
fn session(signers: &[&KeyShare], message: &[u8], salt: u8) -> (Vec<u8>, Vec<[u8; 32]>) {
    let (nonces, commitments) = commit(signers, salt);
    let list = frost::list(&commitments);
    let shares = signers
        .iter()
        .zip(nonces)
        .map(|(signer, nonces)| signer.sign(signer.prepare(nonces, &list).unwrap(), message).unwrap())
        .collect();
    (list, shares)
}

fn aggregate(group: &Group, list: &[u8], message: &[u8], shares: &[[u8; 32]]) -> Result<[u8; 64], Error> {
    frost::aggregate(group, &group.prepare(list)?, message, shares)
}

#[test]
fn any_large_enough_set_signs() {
    let (group, shares) = frost::deal(&[1; 32], 3, 5).unwrap();
    for set in [vec![0, 1, 2], vec![0, 2, 4], vec![1, 2, 3, 4], vec![0, 1, 2, 3, 4]] {
        let signers: Vec<&KeyShare> = set.iter().map(|i| &shares[*i]).collect();
        let (list, parts) = session(&signers, b"message", set.len() as u8);
        let signature = aggregate(&group, &list, b"message", &parts).unwrap();
        assert!(ed25519_verifies(&group.key(), b"message", &signature));
        assert!(!ed25519_verifies(&group.key(), b"another", &signature));
    }
}

#[test]
fn a_set_below_the_threshold_is_refused() {
    let (group, shares) = frost::deal(&[1; 32], 3, 5).unwrap();
    for (count, expected) in [(2, Err(Error::Threshold)), (3, Ok(()))] {
        let signers: Vec<&KeyShare> = shares[..count].iter().collect();
        let (nonces, commitments) = commit(&signers, 7);
        let list = frost::list(&commitments);
        let nonces = nonces.into_iter().next().unwrap();
        assert_eq!(shares[0].prepare(nonces, &list).map(|_| ()), expected);
        assert_eq!(group.prepare(&list).map(|_| ()), expected);
    }
}

/// z + L, the same share in a form that is not canonical.
fn plus_order(share: &[u8; 32]) -> [u8; 32] {
    let order: [u8; 32] = [
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
    ];
    let (mut sum, mut carry) = ([0u8; 32], 0u16);
    for i in 0..32 {
        let digit = u16::from(share[i]) + u16::from(order[i]) + carry;
        sum[i] = digit as u8;
        carry = digit >> 8;
    }
    sum
}

#[test]
fn a_false_share_is_named_at_each_place() {
    let (group, shares) = frost::deal(&[2; 32], 3, 5).unwrap();
    let (list, parts) = session(&[&shares[0], &shares[2], &shares[4]], b"message", 1);
    assert!(aggregate(&group, &list, b"message", &parts).is_ok());
    for (place, id) in [1, 3, 5].into_iter().enumerate() {
        let mut bad = parts.clone();
        bad[place][0] ^= 1;
        assert_eq!(aggregate(&group, &list, b"message", &bad), Err(Error::Cheater(id)));
        bad[place] = plus_order(&parts[place]);
        assert_eq!(aggregate(&group, &list, b"message", &bad), Err(Error::Cheater(id)));
    }
    assert_eq!(aggregate(&group, &list, b"message", &parts[..2]), Err(Error::Malformed));
    assert_eq!(aggregate(&group, &list, b"another", &parts).map(|_| ()), Err(Error::Cheater(1)));
}

#[test]
fn a_false_point_is_named_at_each_place() {
    let (group, shares) = frost::deal(&[3; 32], 2, 3).unwrap();
    let (_, commitments) = commit(&[&shares[0], &shares[1]], 1);
    for place in 0..2 {
        for half in [0, 32] {
            for point in false_points(&commitments[place].1[half..half + 32]) {
                let mut changed = commitments.clone();
                changed[place].1[half..half + 32].copy_from_slice(&point);
                let list = frost::list(&changed);
                let id = changed[place].0;
                assert_eq!(group.prepare(&list).map(|_| ()), Err(Error::Cheater(id)));
                let nonces = shares[0].commit(&[1; 64]).0;
                assert_eq!(shares[0].prepare(nonces, &list).map(|_| ()), Err(Error::Cheater(id)));
            }
        }
    }
}

#[test]
fn a_list_of_another_group_is_refused() {
    let (small, _) = frost::deal(&[5; 32], 2, 3).unwrap();
    let (large, shares) = frost::deal(&[5; 32], 2, 5).unwrap();
    let (list, parts) = session(&[&shares[3], &shares[4]], b"message", 1);
    assert!(aggregate(&large, &list, b"message", &parts).is_ok());
    let signers = large.prepare(&list).unwrap();
    assert_eq!(frost::aggregate(&small, &signers, b"message", &parts), Err(Error::Malformed));
}

#[test]
fn a_malformed_list_is_refused() {
    let (group, shares) = frost::deal(&[3; 32], 2, 3).unwrap();
    let prepare = |list: &[u8]| shares[0].prepare(shares[0].commit(&[1; 64]).0, list).map(|_| ());
    let (c1, c2) = (shares[0].commit(&[1; 64]).1, shares[1].commit(&[1; 64]).1);
    assert_eq!(prepare(&frost::list(&[(1, c1), (2, c2)])), Ok(()));

    // The party's own commitment with either half replaced by another valid point.
    let other = shares[0].commit(&[2; 64]).1;
    for half in [0, 32] {
        let mut changed = c1;
        changed[half..half + 32].copy_from_slice(&other[half..half + 32]);
        assert_eq!(prepare(&frost::list(&[(1, changed), (2, c2)])), Err(Error::Malformed));
    }
    // The party is left out, or identifiers are out of order, repeated, zero or out of range.
    assert_eq!(prepare(&frost::list(&[(2, c1), (3, c2)])), Err(Error::Malformed));
    for list in [
        frost::list(&[(2, c2), (1, c1)]),
        frost::list(&[(1, c1), (1, c1)]),
        frost::list(&[(1, c1), (4, c2)]),
        frost::list(&[(0, c2), (1, c1)]),
    ] {
        assert_eq!(prepare(&list), Err(Error::Malformed));
        assert_eq!(group.prepare(&list).map(|_| ()), Err(Error::Malformed));
    }
    let many = frost::list(&[(1, c1), (2, c2), (3, c2), (4, c2)]);
    assert_eq!(prepare(&many), Err(Error::Threshold));
    assert_eq!(group.prepare(&many).map(|_| ()), Err(Error::Threshold));

    let whole = frost::list(&[(1, c1), (2, c2)]);
    for length in 0..whole.len() {
        assert!(prepare(&whole[..length]).is_err());
        assert!(group.prepare(&whole[..length]).is_err());
    }
    assert!(prepare(&[&whole[..], &[0]].concat()).is_err());
}

#[test]
fn a_party_signs_the_message_that_it_is_given() {
    let (group, shares) = frost::deal(&[4; 32], 2, 3).unwrap();
    let (nonces, commitments) = commit(&[&shares[0], &shares[1]], 5);
    let list = frost::list(&commitments);
    let mut nonces = nonces.into_iter();
    let first = shares[0].prepare(nonces.next().unwrap(), &list).unwrap();
    let second = shares[1].prepare(nonces.next().unwrap(), &list).unwrap();
    // A state prepared for one party does not sign for another.
    let (wrong, _) = (shares[1].sign(first, b"approved"), ());
    assert_eq!(wrong, Err(Error::Malformed));
    let first = shares[0].prepare(shares[0].commit(&[5; 64]).0, &list).unwrap();
    let parts = [shares[0].sign(first, b"approved").unwrap(), shares[1].sign(second, b"approved").unwrap()];
    let signature = aggregate(&group, &list, b"approved", &parts).unwrap();
    assert!(ed25519_verifies(&group.key(), b"approved", &signature));
}

#[test]
fn dealing_refuses_bad_thresholds_and_zero_ends() {
    assert!(frost::deal(&[0; 32], 2, 2).is_ok());
    assert!(frost::deal(&[0; 32], 1, 2).is_err());
    assert!(frost::deal(&[0; 32], 3, 2).is_err());
    let (zero, one) = ([0u8; 32], [1u8; 32]);
    assert!(frost::deal_polynomial(&[one, zero, one], 3).is_ok());
    assert_eq!(frost::deal_polynomial(&[zero, one, one], 3).map(|_| ()), Err(Error::Malformed));
    assert_eq!(frost::deal_polynomial(&[one, one, zero], 3).map(|_| ()), Err(Error::Malformed));
    assert_eq!(frost::deal_polynomial(&[one, plus_order(&one), one], 3).map(|_| ()), Err(Error::Malformed));
}

#[test]
fn a_seed_gives_unrelated_keys_in_other_settings() {
    let key = |seed: u8, t, n| frost::deal(&[seed; 32], t, n).unwrap().0.key();
    assert_ne!(key(1, 2, 3), key(2, 2, 3));
    assert_ne!(key(1, 2, 3), key(1, 3, 3));
    assert_ne!(key(1, 2, 3), key(1, 2, 4));
    assert_eq!(key(1, 2, 3), key(1, 2, 3));
}

fn hosts(n: u8) -> (Vec<HostKey>, Vec<[u8; 32]>) {
    let keys: Vec<HostKey> = (0..n).map(|i| HostKey::new(&[i; 32])).collect();
    let public = keys.iter().map(HostKey::public).collect();
    (keys, public)
}

/// What may be changed in a run of key generation: the dealings, the transcript that party 1 receives,
/// and the certificate that party 1 receives.
#[derive(Default)]
struct Changes<'a> {
    dealings: Option<&'a Change<'a, Vec<Vec<u8>>>>,
    transcript: Option<&'a Change<'a, Vec<u8>>>,
    certificate: Option<&'a Change<'a, Vec<u8>>>,
}

/// A change of a message on its way.
type Change<'a, M> = dyn Fn(&mut M) + 'a;

/// Runs key generation among 5 parties with threshold 3, and returns the coordinator's group and the
/// shares, or the first refusal.
fn generate(changes: Changes) -> Result<(Group, Vec<KeyShare>), Error> {
    let (keys, public) = hosts(5);
    let session = Session::new(3, &public)?;
    let (states, mut dealings): (Vec<_>, Vec<_>) =
        (0..5u8).map(|i| keygen::start(&session, u16::from(i) + 1, &[100 + i; 32]).unwrap()).unzip();
    if let Some(change) = changes.dealings {
        change(&mut dealings);
    }
    let transcript = keygen::combine(&session, &dealings)?;
    let (mut signed, mut signatures) = (Vec::new(), Vec::new());
    for (i, (state, key)) in states.into_iter().zip(&keys).enumerate() {
        let mut seen = transcript.clone();
        if let (0, Some(change)) = (i, changes.transcript) {
            change(&mut seen);
        }
        let (state, signature) = state.sign(key, &seen)?;
        signed.push(state);
        signatures.push(signature.to_vec());
    }
    let (group, certificate) = (keygen::group(&session, &transcript, &signatures), signatures.concat());
    let mut shares = Vec::new();
    for (i, state) in signed.into_iter().enumerate() {
        let mut seen = certificate.clone();
        if let (0, Some(change)) = (i, changes.certificate) {
            change(&mut seen);
        }
        shares.push(state.finish(&seen).map_err(|(_, error)| error)?);
    }
    Ok((group?, shares))
}

const T: usize = 3;
const N: usize = 5;

#[test]
fn key_generation_gives_a_key_that_signs() {
    let (group, shares) = generate(Changes::default()).unwrap();
    assert!(shares.iter().all(|share| share.key() == group.key()));
    let (list, parts) = session(&[&shares[1], &shares[3], &shares[4]], b"message", 1);
    let signature = aggregate(&group, &list, b"message", &parts).unwrap();
    assert!(ed25519_verifies(&group.key(), b"message", &signature));
    // The coordinator's images of the shares name a false share.
    let mut bad = parts.clone();
    bad[2][0] ^= 1;
    assert_eq!(aggregate(&group, &list, b"message", &bad), Err(Error::Cheater(5)));
}

fn dealt(change: &dyn Fn(&mut Vec<Vec<u8>>)) -> Result<(), Error> {
    generate(Changes { dealings: Some(change), ..Changes::default() }).map(|_| ())
}

#[test]
fn key_generation_refuses_false_dealings_from_each_dealer() {
    assert_eq!(dealt(&|_| ()), Ok(()));
    let valid = keygen::start(&Session::new(3, &hosts(5).1).unwrap(), 1, &[100; 32]).unwrap().1;
    for d in 0..N {
        let id = Error::Cheater(d as u16 + 1);
        // Party 1 finds a change of its own constant term, proof or ephemeral key before it reads others.
        let kept = if d == 0 { Error::Malformed } else { id };
        assert_eq!(dealt(&|all| all[d].truncate(32 * T + 96 + 32 * N - 1)), Err(id));
        assert_eq!(dealt(&|all| all[d].clear()), Err(Error::Malformed));
        // A share that is not canonical.
        assert_eq!(dealt(&|all| all[d][32 * T + 96 + 31] |= 0xf0), Err(id));
        // A false proof of possession, in either half.
        assert_eq!(dealt(&|all| all[d][32 * T] ^= 1), Err(kept));
        assert_eq!(dealt(&|all| all[d][32 * T + 32] ^= 1), Err(kept));
        // A constant term or an ephemeral key outside the subgroup, and each commitment outside it.
        for at in [0, 32 * T + 64] {
            for point in false_points(&valid[at..at + 32]) {
                assert_eq!(dealt(&|all| all[d][at..at + 32].copy_from_slice(&point)), Err(kept));
            }
        }
        for k in 1..T {
            let at = 32 * k;
            assert_eq!(
                dealt(&|all| all[d][at..at + 32].copy_from_slice(&mixed(&valid[at..at + 32]))),
                Err(id)
            );
            assert_eq!(dealt(&|all| all[d][at..at + 32].copy_from_slice(&ORDER_TWO)), Err(id));
        }
    }
    // A false share for party 1, and a dealer that copies another dealer's commitment and proof.
    assert_eq!(dealt(&|all| all[1][32 * T + 96] ^= 1), Err(Error::Malformed));
    assert_eq!(dealt(&|all| all[1] = all[2].clone()), Err(Error::Cheater(2)));
}

fn seen(change: &dyn Fn(&mut Vec<u8>)) -> Result<(), Error> {
    generate(Changes { transcript: Some(change), ..Changes::default() }).map(|_| ())
}

#[test]
fn key_generation_refuses_a_coordinator_that_equivocates() {
    assert_eq!(seen(&|_| ()), Ok(()));
    // Party 1 cannot check the share of party 2, so it signs, and its certificate fails.
    let at = 128 * N + 32 * (T - 1) + 32;
    assert_eq!(seen(&|t| t[at] ^= 1), Err(Error::Invalid));
    // Each byte of party 1's own entry.
    for byte in 0..128 {
        assert_eq!(seen(&|t| t[byte] ^= 1), Err(Error::Malformed));
    }
    // A summed commitment outside the subgroup.
    for k in 0..T - 1 {
        let at = 128 * N + 32 * k;
        assert_eq!(seen(&|t| t[at..at + 32].copy_from_slice(&ORDER_TWO)), Err(Error::Malformed));
    }
    // Torsion on both summed commitments cancels in party 1's share equation, so only the test of points finds it.
    let twisted = |t: &mut Vec<u8>| {
        for at in [128 * N, 128 * N + 32] {
            let point = mixed(&t[at..at + 32]);
            t[at..at + 32].copy_from_slice(&point);
        }
    };
    assert_eq!(seen(&twisted), Err(Error::Malformed));
    // The identity as the constant term of dealer 2, with a proof that holds for it: the base point and the scalar 1.
    let empty = |t: &mut Vec<u8>| {
        t[128..224].fill(0);
        (t[128], t[192]) = (1, 1);
        t[160..192].copy_from_slice(ED25519_BASEPOINT_COMPRESSED.as_bytes());
    };
    assert_eq!(seen(&empty), Err(Error::Cheater(2)));
    assert_eq!(seen(&|t| t.truncate(10)), Err(Error::Malformed));
}

#[test]
fn key_generation_checks_every_signature_of_the_certificate() {
    let changed = |change: &dyn Fn(&mut Vec<u8>)| {
        generate(Changes { certificate: Some(change), ..Changes::default() }).map(|_| ())
    };
    for place in 0..N {
        for half in [0, 32] {
            assert_eq!(changed(&|c| c[64 * place + half] ^= 1), Err(Error::Invalid));
        }
    }
    assert_eq!(changed(&|c| c.truncate(64 * (N - 1))), Err(Error::Malformed));
    assert_eq!(changed(&|c| c.clear()), Err(Error::Malformed));
}

#[test]
fn the_coordinator_names_a_false_signature_and_a_party_keeps_its_state() {
    let (keys, public) = hosts(2);
    let session = Session::new(2, &public).unwrap();
    let start = |id: u16| keygen::start(&session, id, &[id as u8; 32]).unwrap();
    let transcript = keygen::combine(&session, &[start(1).1, start(2).1]).unwrap();
    assert_eq!(keygen::combine(&session, &[start(1).1]), Err(Error::Malformed));
    assert!(start(1).0.sign(&keys[1], &transcript).is_err());
    let sign = |id: u16| start(id).0.sign(&keys[usize::from(id) - 1], &transcript).unwrap();
    let signatures = vec![sign(1).1.to_vec(), sign(2).1.to_vec()];
    let group = |signatures: &[Vec<u8>]| keygen::group(&session, &transcript, signatures).map(|_| ());
    assert_eq!(group(&signatures), Ok(()));
    assert_eq!(group(&signatures[..1]), Err(Error::Malformed));
    assert_eq!(group(&[vec![0]]), Err(Error::Malformed));
    assert_eq!(group(&[&signatures[..], &[vec![0]]].concat()), Err(Error::Malformed));
    for place in 0..2 {
        let mut bad = signatures.clone();
        bad[place][40] ^= 1;
        assert_eq!(group(&bad), Err(Error::Cheater(place as u16 + 1)));
        // A false certificate gives the party its state back, and the true one then gives the key.
        let (state, error) = sign(1).0.finish(&bad.concat()).err().unwrap();
        assert_eq!(error, Error::Invalid);
        assert!(state.finish(&signatures.concat()).is_ok());
        // A party that has refused is not named, also if another fills its place with more bytes.
        bad[place].clear();
        assert_eq!(group(&bad), Err(Error::Malformed));
        bad[1 - place].extend([0; 64]);
        assert_eq!(group(&bad), Err(if place == 0 { Error::Malformed } else { Error::Cheater(1) }));
    }
}

#[test]
fn a_dealing_follows_its_seed() {
    let session = Session::new(3, &hosts(5).1).unwrap();
    let first_commitment = |id, seed| keygen::start(&session, id, &[seed; 32]).unwrap().1[..32].to_vec();
    assert_eq!(first_commitment(1, 7), first_commitment(1, 7));
    assert_ne!(first_commitment(1, 7), first_commitment(1, 8));
}

#[test]
fn key_generation_refuses_bad_parameters_and_host_keys() {
    let (_, mut public) = hosts(3);
    assert!(Session::new(2, &public).is_ok());
    assert!(Session::new(1, &public).is_err());
    assert!(Session::new(4, &public).is_err());
    let session = Session::new(2, &public).unwrap();
    assert!(keygen::start(&session, 0, &[0; 32]).is_err());
    assert!(keygen::start(&session, 4, &[0; 32]).is_err());
    for place in 0..3 {
        for point in false_points(&public[place]) {
            let mut changed = public.clone();
            changed[place] = point;
            assert_eq!(Session::new(2, &changed).map(|_| ()), Err(Error::Malformed));
        }
    }
    public[2] = public[0];
    assert!(Session::new(2, &public).is_err());
}
