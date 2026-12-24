//! Secrets are independent in the largest groups, and comparisons cover every bit. A mistake in either
//! would still give valid signatures.

use super::prover::{Call, Spy};
use super::*;
use crate::key::shamir_point;
use crate::keygen::{exchange_pair_keys, generate, is_key_of, masked_tag_error};
use crate::potluck::presign;
use crate::reshare::{Terms, hand_over};
use crate::session::{Purpose, Session};
use crate::sharing::weight;
use crate::{Access, MAX_PARTIES, MemoryStore, PartySet, Request, RoundPrice};
use std::collections::HashSet;
use std::sync::mpsc::{Sender, channel};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, clear::Clear};
use tf_net::{Link, Net, memory};

fn assert_distinct_and_non_zero(count: usize, values: impl IntoIterator<Item = Gf128>) {
    let values: Vec<_> = values.into_iter().map(Gf128::to_u128).collect();
    let distinct: HashSet<_> = values.iter().filter(|&&value| value != 0).collect();
    assert_eq!([values.len(), distinct.len()], [count; 2]);
}

/// Copies everything that is sent.
struct Tap(Box<dyn Link>, Sender<Vec<u8>>);

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        self.1.send(message.to_vec()).unwrap();
        self.0.send(depth, message)
    }
    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.0.recv(message)
    }
}

/// Runs the largest group, and returns the contents of all its messages of `length` bytes.
fn sent(length: usize, party: impl Fn(Net) + Sync) -> Vec<Gf128> {
    let (copy, copies) = channel();
    std::thread::scope(|scope| {
        for links in memory::mesh(MAX_PARTIES) {
            let tap = |link| Box::new(Tap(link, copy.clone())) as Box<dyn Link>;
            let net = memory::named(links.into_iter().map(|link| link.map(tap)).collect());
            scope.spawn(|| party(net));
        }
    });
    let bytes: Vec<_> = copies.try_iter().filter(|message| message.len() == length).flatten().collect();
    bytes.as_chunks().0.iter().copied().map(Gf128::from_bytes).collect()
}

/// The coefficients of the polynomials that share `k`, `xi` and the tag, from the constant terms up.
fn coefficients(holders: &[KeyShare]) -> Vec<Gf128> {
    let all = PartySet::all(holders.len());
    let weights: Vec<_> = all.iter().map(|holder| weight(all, holder)).collect();
    let mut values =
        [0, 1, 2].map(|secret| holders.iter().map(|key| key.secrets[secret]).collect::<Vec<_>>());
    let next = |i: usize| {
        let constant = weights.iter().zip(&values[i % 3]).fold(Gf128::ZERO, |sum, (&a, &b)| sum ^ (a * b));
        for (holder, value) in all.iter().zip(&mut values[i % 3]) {
            *value = (*value ^ constant) * shamir_point(holder).inverse();
        }
        constant
    };
    (0..3 * holders.len()).map(next).collect()
}

#[test]
fn every_part_of_a_generated_key_is_its_own_coin_and_only_holders_are_sent_shares() {
    let access = Access { threshold: MAX_PARTIES - 1, helpers: 1 };
    let outputs = memory::run(MAX_PARTIES, |net| {
        let mut spy = Spy::new(net, 1, MAX_PARTIES);
        (generate(&mut spy, SCHEME, access).unwrap(), (spy.coins, spy.calls))
    });
    let (keys, seen): (Vec<_>, Vec<_>) = outputs.into_iter().unzip();
    let (coins, calls) = &seen[0];
    let [k, x, xi, others] = coins.last_chunk().unwrap().each_ref().map(BitMatrix::to_elements);
    assert_eq!(keys[0].public_key().x, x[0].to_bytes());
    let secrets = [k[0], xi[0], xi[0] * (k[0] ^ (xi[0] * xi[0]))];
    assert_eq!(coefficients(&keys[..access.threshold]), [&secrets[..], &others].concat());

    let dealt: Vec<_> = (0..access.threshold).map(Call::OpenTo).collect();
    assert!(calls.iter().filter(|call| matches!(call, Call::OpenTo(_))).eq(&dealt));
}

#[test]
fn every_coefficient_of_a_split_is_fresh() {
    assert_distinct_and_non_zero(3 * MAX_PARTIES, coefficients(&shares(MAX_PARTIES, MAX_PARTIES)));
}

#[test]
fn every_part_of_every_pair_key_is_fresh() {
    let parts = sent(32, |mut net| drop(exchange_pair_keys(&mut net).unwrap()));
    assert_distinct_and_non_zero(2 * MAX_PARTIES * (MAX_PARTIES - 1), parts);
}

#[test]
fn every_new_holder_gets_a_fresh_piece_from_every_dealer() {
    let keys = shares(2, MAX_PARTIES);
    let terms = Terms { public_key: *keys[0].public_key(), access: MAX_PARTIES.into(), holders: MAX_PARTIES };
    let pieces = sent(3 * 16, |mut net| {
        let key = &keys[net.me()];
        hand_over(&mut net, &terms, Some(key)).unwrap();
    });
    assert_distinct_and_non_zero(3 * MAX_PARTIES * (MAX_PARTIES - 1), pieces);
}

#[test]
fn every_bit_of_a_request_is_agreed_on() {
    let assert_aborts = |keys: &[KeyShare], views: [(Request, Purpose); 2]| {
        memory::run(keys.len(), |mut net| {
            let (key, (request, purpose)) = (&keys[net.me()], views[net.me().min(1)]);
            assert_eq!(
                failed_check(&Session::agree(&mut net, key, &request, purpose)),
                "agreement on the session"
            );
        });
    };
    let (keys, all) = (shares(2, MAX_PARTIES), PartySet::all(MAX_PARTIES));
    for absent in all.iter() {
        let others = PartySet::new(all.iter().filter(|&party| party != absent));
        assert_aborts(&keys, [all, others].map(|signers| (Request::new(all, signers, 1), Purpose::Presign)));
    }

    let (keys, base) = (shares(2, 2), Request::new(PartySet::all(2), PartySet::all(2), 1));
    let prices = (0..32).map(|bit| Request { round_price: RoundPrice(1 << bit), ..base });
    for other in prices.chain((0..10).map(|bit| Request { count: 1 + (1 << bit), ..base })) {
        assert_aborts(&keys, [base, other].map(|request| (request, Purpose::Presign)));
    }

    let secret = SecretKey::generate(Scheme { variant: Variant::V3, ..SCHEME });
    let keys = crate::keygen::split(&secret, 2, 2).unwrap();
    for bit in 0..256 {
        let mut digests = [[0; 32]; 2];
        digests[1][bit / 8] = 1 << (bit % 8);
        assert_aborts(&keys, digests.map(|digest| (base, Purpose::SignV3(digest))));
    }
}

#[test]
fn a_wrong_tag_is_masked_by_a_whole_coin() {
    let spy = &mut Spy::new(memory::named(vec![None]), 1, 0);
    let secrets = spy.random(3, 128).unwrap();
    let masked = masked_tag_error(spy, &secrets).unwrap();
    let coins: Vec<_> = spy.coins.iter().flat_map(BitMatrix::to_elements).collect();
    let [k, xi, claimed, omega] = coins[..] else { panic!("unexpected coins") };
    assert_eq!(masked.planes()[0].to_elements(), [omega * (claimed ^ (xi * (k ^ (xi * xi))))]);
}

#[test]
fn every_byte_of_the_key_check_must_be_zero() {
    let (keys, both) = (shares(2, 2), PartySet::all(2));
    let terms = Terms { public_key: *keys[0].public_key(), access: 2.into(), holders: 2 };
    for bit in (0..16).map(|byte| 8 * byte + byte % 8) {
        memory::run(2, |net| {
            let (key, spy) = (&keys[net.me()], &mut Spy::new(net, 1, 1));
            spy.flip_at = Some((3, bit));
            let presigned = presign(spy, key, &MemoryStore::new(key), &Request::new(both, both, 1));
            assert_eq!(failed_check(&presigned), "the tag of the key shares");

            spy.flip_at = Some((3 + 2, bit));
            let reshared = hand_over(spy.net(), &terms, Some(key)).unwrap().unwrap().finish(spy);
            assert_eq!(failed_check(&reshared), "the tag of the key shares");
        });
    }
}

#[test]
fn a_key_must_match_every_bit_of_the_public_key() {
    let (secret, abb) = (SecretKey::generate(SCHEME), &mut Clear::alone([1; 32]));
    let k = abb.constant(&BitMatrix::from_bytes(1, 128, secret.secret()));
    assert!(is_key_of(abb, secret.public_key(), &k).unwrap());
    for bit in 0..128 {
        let mut other = *secret.public_key();
        other.y[bit / 8] ^= 1 << (bit % 8);
        assert!(!is_key_of(abb, &other, &k).unwrap());
    }
}

#[test]
fn helpers_do_not_excuse_a_weaker_box() {
    let (access, secret) = (Access { threshold: 3, helpers: 1 }, SecretKey::generate(SCHEME));
    let keys = crate::keygen::split(&secret, access, 4).unwrap();
    let terms = Terms { public_key: *secret.public_key(), access, holders: 4 };
    memory::run(4, |net| {
        let (key, spy) = (&keys[net.me()], &mut Spy::new(net, 1, 1));
        assert!(is_refused(&hand_over(spy.net(), &terms, Some(key)).unwrap().unwrap().finish(spy)));
        assert!(is_refused(&generate(spy, SCHEME, access)));
        let request = Request::new(key.parties(), key.holders(), 1);
        assert!(is_refused(&presign(spy, key, &MemoryStore::new(key), &request)));
    });
}
