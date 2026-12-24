//! Threshold and aggregate BLS in both variants, checked once more through blst's own verifier.

mod common;

use common::{Registration, blst_verifies, blst_verifies_each};
use commonware_codec::Encode;
use commonware_cryptography::bls12381::primitives::group::{Private, Scalar};
use commonware_cryptography::bls12381::primitives::ops;
use yardsticks::Error;
use yardsticks::bls::{self, MinPk, MinSig, NAMESPACE, Registry, Signer, Sums};

fn threshold<V: Sums>(size: usize) {
    for (t, n) in [(2, 3), (3, 5), (7, 10), (6, 10), (17, 25)] {
        let (group, shares) = bls::deal::<V>(&[1; 32], t, n).unwrap();
        let parts: Vec<_> = shares.iter().map(|share| (share.id(), share.sign(b"message"))).collect();
        let (t, n) = (usize::from(t), usize::from(n));

        // Any T parts give the same signature, and parts beyond the first T are not read.
        let first = group.recover(b"message", &parts[..t]).unwrap();
        assert_eq!(first, group.recover(b"message", &parts[n - t..]).unwrap());
        let mut extra = parts.clone();
        extra[n - 1].1 = vec![0; size];
        assert_eq!(group.recover(b"message", &extra), Ok(first.clone()));
        assert_eq!(first.len(), size);
        assert!(blst_verifies(&[&group.key()], b"message", &first));
        assert!(!blst_verifies(&[&group.key()], b"another", &first));
        assert_eq!(bls::verify::<V>(&group.key(), b"message", &first), Ok(()));
        assert_eq!(bls::verify::<V>(&group.key(), b"another", &first), Err(Error::Invalid));
        assert_eq!(bls::verify::<V>(&group.key(), b"message", &first[1..]), Err(Error::Malformed));

        assert_eq!(group.recover(b"message", &parts[..t - 1]), Err(Error::Threshold));
        // A false part at each place is named, whether it signs another message or does not decode.
        for place in 0..t {
            let mut bad = parts[..t].to_vec();
            let id = bad[place].0;
            bad[place].1 = shares[place].sign(b"another");
            assert_eq!(group.recover(b"message", &bad), Err(Error::Cheater(id)));
            bad[place].1 = vec![0; size];
            assert_eq!(group.recover(b"message", &bad), Err(Error::Cheater(id)));
        }
        // Identifiers that repeat, descend, or lie outside 1 to N.
        let mut bad = parts[..t].to_vec();
        bad[1] = parts[0].clone();
        assert_eq!(group.recover(b"message", &bad), Err(Error::Malformed));
        bad = parts[..t].to_vec();
        bad.swap(0, 1);
        assert_eq!(group.recover(b"message", &bad), Err(Error::Malformed));
        for id in [0, n as u16 + 1] {
            bad = parts[..t].to_vec();
            bad[t - 1].0 = id;
            if id == 0 {
                bad[0].0 = 0;
            }
            assert_eq!(group.recover(b"message", &bad), Err(Error::Malformed));
        }
    }
    assert!(bls::deal::<V>(&[1; 32], 4, 10).is_err());
    assert!(bls::deal::<V>(&[1; 32], 8, 10).is_err());
    assert!(bls::deal::<V>(&[1; 32], 0, 0).is_err());
    // One seed gives unrelated keys in other settings.
    let key = |t, n| bls::deal::<V>(&[1; 32], t, n).unwrap().0.key();
    assert_ne!(key(2, 3), key(3, 4));
    assert_ne!(key(3, 4), key(3, 5));
}

#[test]
fn threshold_signatures() {
    threshold::<MinSig>(48);
    threshold::<MinPk>(96);
}

fn aggregate<V: Sums>(size: usize) {
    let signers: Vec<Signer<V>> = (0..10).map(|i| Signer::new(&[i; 32])).collect();
    let registrations: Vec<_> = signers.iter().map(Signer::registration).collect();
    let registry = Registry::<V>::new(&registrations, &[0; 32]).unwrap();
    let signatures: Vec<_> = (0..7).map(|i| (i as u16 + 2, signers[i + 1].sign(b"message"))).collect();
    let certificate = registry.certify(b"message", &signatures).unwrap();
    assert_eq!(certificate.len(), 2 + size);
    let keys: Vec<_> = registrations.iter().map(|r| r.0.clone()).collect();
    let signing: Vec<&[u8]> = keys[1..8].iter().map(|key| &key[..]).collect();
    assert!(blst_verifies(&signing, b"message", &certificate[2..]));
    assert!(!blst_verifies(&signing, b"another", &certificate[2..]));
    let verify = |threshold, message: &[u8], certificate: &[u8]| {
        let cached = registry.verify(threshold, message, certificate);
        assert_eq!(cached, bls::verify_certificate::<V>(&keys, threshold, message, certificate));
        cached
    };
    assert_eq!(verify(7, b"message", &certificate), Ok(()));
    assert_eq!(verify(8, b"message", &certificate), Err(Error::Threshold));
    assert_eq!(verify(7, b"another", &certificate), Err(Error::Invalid));
    assert_eq!(verify(7, b"message", &certificate[..size]), Err(Error::Malformed));

    // A bitmap that names another signer in place of each, or one more, and a bit past the last party.
    for place in 1..8 {
        let mut changed = certificate.clone();
        changed[place / 8] ^= 1 << (place % 8);
        changed[0] |= 1;
        assert_eq!(verify(7, b"message", &changed), Err(Error::Invalid));
    }
    let mut changed = certificate.clone();
    changed[0] |= 1;
    assert_eq!(verify(7, b"message", &changed), Err(Error::Invalid));
    changed = certificate.clone();
    changed[1] |= 0x80;
    assert_eq!(verify(7, b"message", &changed), Err(Error::Malformed));

    // A false signature at each place is named, whether it is another party's or does not decode.
    for place in 0..7 {
        let mut bad = signatures.clone();
        let id = bad[place].0;
        bad[place].1 = signers[0].sign(b"message");
        assert_eq!(registry.certify(b"message", &bad), Err(Error::Cheater(id)));
        bad[place].1 = vec![0; size];
        assert_eq!(registry.certify(b"message", &bad), Err(Error::Cheater(id)));
    }
    assert_eq!(registry.certify(b"message", &[]), Err(Error::Threshold));

    // A key with another party's proof of possession, at each place.
    for place in 0..10 {
        let mut changed = registrations.clone();
        changed[place].1 = registrations[(place + 1) % 10].1.clone();
        assert_eq!(Registry::<V>::new(&changed, &[0; 32]).map(|_| ()), Err(Error::Cheater(place as u16 + 1)));
    }
    // A party copies another's key. Under its own proof it is named, and under the owner's proof nobody is.
    for (copier, owner) in [(5, 2), (2, 5)] {
        let mut twice = registrations.clone();
        twice[copier].0 = registrations[owner].0.clone();
        assert_eq!(Registry::<V>::new(&twice, &[0; 32]).map(|_| ()), Err(Error::Cheater(copier as u16 + 1)));
        twice[copier].1 = registrations[owner].1.clone();
        assert_eq!(Registry::<V>::new(&twice, &[0; 32]).map(|_| ()), Err(Error::Malformed));
    }
    assert_eq!(Registry::<V>::new(&[], &[0; 32]).map(|_| ()), Err(Error::Threshold));
}

#[test]
fn aggregate_signatures() {
    aggregate::<MinSig>(48);
    aggregate::<MinPk>(96);
}

/// Pairs of a signer and its message.
type Pairs<'a> = [(u16, &'a [u8])];

/// Ten registered parties, for aggregates on one message for each signer.
struct Committee<V: Sums> {
    signers: Vec<Signer<V>>,
    registrations: Vec<Registration>,
    registry: Registry<V>,
}

impl<V: Sums> Committee<V> {
    fn new() -> Committee<V> {
        let signers: Vec<Signer<V>> = (0..10).map(|i| Signer::new(&[i; 32])).collect();
        let registrations: Vec<_> = signers.iter().map(Signer::registration).collect();
        let registry = Registry::new(&registrations, &[0; 32]).unwrap();
        Committee { signers, registrations, registry }
    }

    fn sign(&self, pairs: &Pairs) -> Vec<Vec<u8>> {
        pairs.iter().map(|(id, message)| self.signers[usize::from(*id) - 1].sign(message)).collect()
    }

    fn aggregate(&self, pairs: &Pairs) -> Vec<u8> {
        self.registry.aggregate_each(pairs, &self.sign(pairs)).unwrap()
    }

    fn by_key<'a>(&'a self, pairs: &Pairs<'a>) -> Vec<(&'a [u8], &'a [u8])> {
        pairs
            .iter()
            .map(|(id, message)| (&self.registrations[usize::from(*id) - 1].0[..], *message))
            .collect()
    }

    /// The verdict on cached keys, on which the check of keys as bytes and blst's verifier agree.
    fn verify(&self, pairs: &Pairs, signed: &[u8]) -> Result<(), Error> {
        let cached = self.registry.verify_each(pairs, signed);
        assert_eq!(cached, bls::aggregate_verify::<V>(&self.by_key(pairs), signed));
        assert_eq!(cached.is_ok(), blst_verifies_each(&self.by_key(pairs), signed));
        cached
    }
}

/// Runs a test in both variants.
macro_rules! both {
    ($name:ident, $body:ident) => {
        #[test]
        fn $name() {
            $body(Committee::<MinSig>::new());
            $body(Committee::<MinPk>::new());
        }
    };
}

const DISTINCT: [(u16, &[u8]); 5] = [(2, b"a"), (3, b"b"), (5, b""), (6, b"ab"), (9, b"c")];

fn false_message<V: Sums>(committee: Committee<V>) {
    let signed = committee.aggregate(&DISTINCT);
    assert_eq!(signed.len(), committee.registrations[0].1.len());
    assert_eq!(committee.verify(&DISTINCT, &signed), Ok(()));
    for place in 0..5 {
        let mut changed = DISTINCT;
        changed[place].1 = b"another";
        assert_eq!(committee.verify(&changed, &signed), Err(Error::Invalid));
        assert_eq!(committee.verify(&changed, &committee.aggregate(&changed)), Ok(()));
    }
    // One pair fewer or more, and a single pair.
    assert_eq!(committee.verify(&DISTINCT[1..], &signed), Err(Error::Invalid));
    assert_eq!(committee.verify(&DISTINCT[..4], &signed), Err(Error::Invalid));
    let more = [&DISTINCT[..], &[(10, b"d")]].concat();
    assert_eq!(committee.verify(&more, &signed), Err(Error::Invalid));
    assert_eq!(committee.verify(&more, &committee.aggregate(&more)), Ok(()));
    assert_eq!(committee.aggregate(&DISTINCT[..1]), committee.signers[1].sign(b"a"));
}
both!(a_false_message_is_refused, false_message);

fn swapped_key<V: Sums>(committee: Committee<V>) {
    let signed = committee.aggregate(&DISTINCT);
    // Two signers trade keys, and a party that did not sign stands in for one that did.
    for place in 0..5 {
        let mut changed = DISTINCT;
        let next = (place + 1) % 5;
        (changed[place].1, changed[next].1) = (DISTINCT[next].1, DISTINCT[place].1);
        assert_eq!(committee.verify(&changed, &signed), Err(Error::Invalid));
        assert_eq!(committee.verify(&changed, &committee.aggregate(&changed)), Ok(()));
    }
    for (place, other) in [(0, 1), (1, 4), (2, 4), (3, 7), (4, 10)] {
        let mut changed = DISTINCT;
        changed[place].0 = other;
        assert_eq!(committee.verify(&changed, &signed), Err(Error::Invalid));
        assert_eq!(committee.verify(&changed, &committee.aggregate(&changed)), Ok(()));
    }
    // The order of whole pairs does not matter to the draft's check.
    let mut pairs = committee.by_key(&DISTINCT);
    pairs.reverse();
    assert_eq!(bls::aggregate_verify::<V>(&pairs, &signed), Ok(()));
}
both!(a_swapped_key_is_refused, swapped_key);

fn repeated_message<V: Sums>(committee: Committee<V>) {
    let repeated: [(u16, &[u8]); 5] = [(1, b"a"), (2, b"b"), (4, b"a"), (5, b"b"), (8, b"a")];
    let signed = committee.aggregate(&repeated);
    assert_eq!(committee.verify(&repeated, &signed), Ok(()));
    for place in 0..5 {
        let mut changed = repeated;
        changed[place].1 = if repeated[place].1 == b"a" { b"b" } else { b"a" };
        assert_eq!(committee.verify(&changed, &signed), Err(Error::Invalid));
        let fewer = [&repeated[..place], &repeated[place + 1..]].concat();
        assert_eq!(committee.verify(&fewer, &signed), Err(Error::Invalid));
        assert_eq!(committee.verify(&repeated, &committee.aggregate(&fewer)), Err(Error::Invalid));
    }
    // With one message for all, the sum is that of a certificate.
    let same = repeated.map(|(id, _)| (id, &b"a"[..]));
    let signatures: Vec<_> = same.iter().map(|(id, _)| *id).zip(committee.sign(&same)).collect();
    let certificate = committee.registry.certify(b"a", &signatures).unwrap();
    assert_eq!(committee.aggregate(&same), certificate[2..]);
    assert_eq!(committee.verify(&same, &certificate[2..]), Ok(()));
}
both!(a_message_may_repeat, repeated_message);

fn cancelling_keys<V: Sums>(committee: Committee<V>) {
    // Parties 11 and 12 hold a key and its negative, each with a true proof of possession.
    let secrets = [Private::new(Scalar::from_u64(7)), Private::new(-Scalar::from_u64(7))];
    let mut registrations = committee.registrations.clone();
    for secret in &secrets {
        let proof = ops::sign_proof_of_possession::<V>(secret, NAMESPACE);
        registrations.push((ops::compute_public::<V>(secret).encode().to_vec(), proof.encode().to_vec()));
    }
    let registry = Registry::<V>::new(&registrations, &[0; 32]).unwrap();
    let sign = |i: usize, message| ops::sign_message::<V>(&secrets[i], NAMESPACE, message).encode().to_vec();
    let first = committee.signers[0].sign(b"a");
    let verify = |pairs: &Pairs, signed: &[u8]| {
        let keys: Vec<_> =
            pairs.iter().map(|(id, m)| (&registrations[usize::from(*id) - 1].0[..], *m)).collect();
        let cached = registry.verify_each(pairs, signed);
        assert_eq!(cached, bls::aggregate_verify::<V>(&keys, signed));
        cached
    };
    // On one message their signatures cancel too, so party 1's signature alone would pass for all three.
    // This is Quan's "splitting zero" case (arXiv 2104.12255, section 4), which
    // draft-irtf-cfrg-bls-signature-06 also refuses (section 2.9).
    let shared: [(u16, &[u8]); 3] = [(1, b"a"), (11, b"b"), (12, b"b")];
    assert_eq!(verify(&shared, &first), Err(Error::Invalid));
    let signatures = [first.clone(), sign(0, b"b"), sign(1, b"b")];
    assert_eq!(registry.aggregate_each(&shared, &signatures), Err(Error::Invalid));
    let apart: [(u16, &[u8]); 3] = [(1, b"a"), (11, b"b"), (12, b"c")];
    assert_eq!(verify(&apart, &first), Err(Error::Invalid));
    let signed = registry.aggregate_each(&apart, &[first, sign(0, b"b"), sign(1, b"c")]).unwrap();
    assert_eq!(verify(&apart, &signed), Ok(()));
}
both!(keys_that_cancel_on_a_message_are_refused, cancelling_keys);

fn false_part<V: Sums>(committee: Committee<V>) {
    let signatures = committee.sign(&DISTINCT);
    let aggregate = |signatures: &[Vec<u8>]| committee.registry.aggregate_each(&DISTINCT, signatures);
    assert!(aggregate(&signatures).is_ok());
    for (place, (id, message)) in DISTINCT.into_iter().enumerate() {
        let own = &committee.signers[usize::from(id) - 1];
        for part in [own.sign(b"another"), committee.signers[0].sign(message), vec![0; signatures[0].len()]] {
            let mut bad = signatures.clone();
            bad[place] = part;
            assert_eq!(aggregate(&bad), Err(Error::Cheater(id)));
        }
    }
    assert_eq!(aggregate(&signatures[..4]), Err(Error::Malformed));
    assert_eq!(aggregate(&[&signatures[..], &signatures[..1]].concat()), Err(Error::Malformed));
    assert_eq!(committee.registry.aggregate_each(&[], &[]), Err(Error::Threshold));
}
both!(a_false_part_of_an_aggregate_is_named, false_part);

/// The identity, and the first point of the curve, by its abscissa, which lies outside the group.
fn false_points(size: usize) -> [Vec<u8>; 2] {
    let point = |head: u8, x: u8| [&[head][..], &vec![0; size - 2], &[x]].concat();
    let decodes = |bytes: &Vec<u8>| match size {
        48 => blst::min_pk::PublicKey::uncompress(bytes).is_ok_and(|key| key.validate().is_err()),
        _ => blst::min_sig::PublicKey::uncompress(bytes).is_ok_and(|key| key.validate().is_err()),
    };
    [point(0xc0, 0), (1..).map(|x| point(0x80, x)).find(decodes).unwrap()]
}

fn malformed<V: Sums>(committee: Committee<V>) {
    let signed = committee.aggregate(&DISTINCT);
    assert_eq!(committee.verify(&DISTINCT, &signed), Ok(()));
    assert_eq!(committee.verify(&[], &signed), Err(Error::Threshold));
    assert_eq!(committee.verify(&DISTINCT, &signed[1..]), Err(Error::Malformed));
    for point in false_points(signed.len()) {
        assert_eq!(committee.verify(&DISTINCT, &point), Err(Error::Malformed));
    }
    for point in false_points(144 - signed.len()) {
        for place in 0..5 {
            let mut pairs = committee.by_key(&DISTINCT);
            pairs[place].0 = &point;
            assert_eq!(bls::aggregate_verify::<V>(&pairs, &signed), Err(Error::Malformed));
        }
    }
    // Identifiers that repeat, descend, or lie outside 1 to N.
    for (place, id) in [(1, 2), (1, 1), (0, 0), (4, 11)] {
        let mut changed = DISTINCT;
        changed[place].0 = id;
        assert_eq!(committee.registry.verify_each(&changed, &signed), Err(Error::Malformed));
        let signatures = committee.sign(&DISTINCT);
        assert_eq!(committee.registry.aggregate_each(&changed, &signatures), Err(Error::Malformed));
    }
}
both!(malformed_pairs_are_refused, malformed);

#[test]
fn a_seed_gives_unrelated_keys() {
    let dealt = bls::deal::<MinSig>(&[3; 32], 2, 3).unwrap().0.key();
    let own = Signer::<MinSig>::new(&[3; 32]).registration().0;
    assert_ne!(dealt, own);
}
