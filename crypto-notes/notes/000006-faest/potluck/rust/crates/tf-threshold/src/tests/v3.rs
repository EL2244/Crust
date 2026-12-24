//! Signing under an unmodified FAEST v3 key.

use super::prover::{Call, Spy};
use super::*;
use crate::keygen::{import, split};
use crate::{Access, PartySet, RoundPrice, reshare, v3};
use faest::signature::Signature;
use faest::{Coins, PublicKey};
use tf_core::Gf128;
use tf_net::memory;

const V3: Scheme = Scheme { variant: Variant::V3, ..SCHEME };

/// Each party's result and its box, when party `i` is given `messages[i]`.
fn observe(keys: &[KeyShare], messages: [&[u8]; 3]) -> Vec<(Result<Vec<u8>>, Spy)> {
    memory::run(3, |net| {
        let (me, mut spy) = (net.me(), Spy::new(net, 1, 1));
        (v3::sign(&mut spy, &keys[me], PartySet::all(3), RoundPrice::ZERO, messages[me]), spy)
    })
}

#[test]
fn the_box_opens_the_single_signers_signature_and_no_other_node() {
    for params in faest::Params::ALL {
        let secret = SecretKey::generate(Scheme { params: *params, ..V3 });
        let mu = secret.public_key().mu(b"m");
        for (signature, spy) in observe(&split(&secret, 2, 3).unwrap(), [b"m"; 3]) {
            let [iv_pre, root] = [0, 1].map(|i| spy.coins[i].to_elements()[0]);
            let expected = secret.sign_with_coins(&mu, Coins { root, iv_pre: iv_pre.to_bytes() });
            assert_eq!(signature.unwrap(), expected);

            let nodes = Signature::parse(secret.public_key(), &mu, &expected).unwrap().opening.nodes.len();
            let commitment =
                8 * params.leaves() * params.leaf_commitment_bytes() + params.tau() * params.ell() + 10 * 312;
            assert_eq!(spy.calls[0], Call::Input(2 * 3 * 128));
            assert_eq!(spy.calls[1..], [128, 128, commitment, 8 * 128, 7 * 128, nodes * 128].map(Call::Open));
        }
    }
}

#[test]
fn parties_with_different_messages_never_reach_the_box() {
    for (result, spy) in observe(&split(&SecretKey::generate(V3), 2, 3).unwrap(), [b"m", b"m", b"n"]) {
        assert_eq!(failed_check(&result), "agreement on the session");
        assert!(spy.calls.is_empty());
    }
}

#[test]
fn nothing_more_is_opened_if_a_member_has_another_challenge() {
    let keys = split(&SecretKey::generate(V3), 2, 3).unwrap();
    // Each challenge is hashed from what this call opens.
    for (call, challenge) in [(4, "first"), (5, "second"), (6, "last")] {
        for faulty in 0..3 {
            memory::run(3, |net| {
                let (me, mut spy) = (net.me(), Spy::new(net, 1, 1));
                spy.flip_at = (me == faulty).then_some((call, 0));
                let result = v3::sign(&mut spy, &keys[me], PartySet::all(3), RoundPrice::ZERO, b"m");
                let check = format!("agreement on the {challenge} challenge");
                assert_eq!((failed_check(&result), spy.calls.len()), (&check[..], call));
            });
        }
    }
}

#[test]
fn a_wrong_last_opening_gives_no_signature() {
    let keys = split(&SecretKey::generate(V3), 2, 3).unwrap();
    memory::run(3, |net| {
        let (me, mut spy) = (net.me(), Spy::new(net, 1, 1));
        spy.flip_at = Some((7, 0));
        let result = v3::sign(&mut spy, &keys[me], PartySet::all(3), RoundPrice::ZERO, b"m");
        assert_eq!(failed_check(&result), "verification of the signature");
    });
}

#[test]
fn a_shifted_key_share_is_caught_before_the_commitment_is_opened() {
    let mut keys = split(&SecretKey::generate(V3), 2, 3).unwrap();
    keys[0].secrets[0] ^= Gf128::ONE;
    for (result, spy) in observe(&keys, [b"m"; 3]) {
        assert_eq!((failed_check(&result), spy.calls.len()), ("the tag of the key shares", 3));
    }
}

#[test]
fn a_helper_takes_part_but_cannot_stand_in_for_a_holder() {
    let keys = split(&SecretKey::generate(V3), Access { threshold: 2, helpers: 1 }, 3).unwrap();
    assert!(observe(&keys, [b"m"; 3]).iter().all(|(signature, _)| signature.is_ok()));
    memory::run(2, |net| {
        let (key, mut spy) = (&keys[2 * net.me()], Spy::new(net, 1, 1));
        let result = v3::sign(&mut spy, key, PartySet::new([0, 2]), RoundPrice::ZERO, b"m");
        assert!(is_refused(&result) && spy.calls.is_empty());
    });
}

#[test]
fn a_faest_prime_key_makes_no_v3_signature() {
    for (result, spy) in observe(&shares(2, 3), [b"m"; 3]) {
        assert!(is_refused(&result) && spy.calls.is_empty());
    }
}

#[test]
fn neither_importing_nor_resharing_changes_a_keys_variant() {
    for (from, to) in [(V3, SCHEME), (SCHEME, V3)] {
        let secret = SecretKey::generate(from);
        let (keys, public_key) =
            (split(&secret, 2, 2).unwrap(), PublicKey { scheme: to, ..*secret.public_key() });
        let terms = reshare::Terms { public_key, access: 2.into(), holders: 2 };
        memory::run(2, |mut net| {
            let me = net.me();
            assert!(is_refused(&reshare::hand_over(&mut net, &terms, Some(&keys[me]))));
            assert!(is_refused(&import(&mut Spy::new(net, 1, 1), 2, &public_key, me as u8, Some(&secret))));
        });
    }
}

#[test]
fn parties_with_different_round_prices_never_reach_the_box() {
    let keys = split(&SecretKey::generate(V3), 2, 2).unwrap();
    memory::run(2, |net| {
        let (me, mut spy) = (net.me(), Spy::new(net, 1, 1));
        let price = [RoundPrice::ZERO, RoundPrice::LOW][me];
        let result = v3::sign(&mut spy, &keys[me], PartySet::all(2), price, b"m");
        assert_eq!((failed_check(&result), spy.calls.len()), ("agreement on the session", 0));
    });
}
