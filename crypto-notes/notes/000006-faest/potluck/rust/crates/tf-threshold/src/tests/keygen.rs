use super::*;
use crate::keygen::{confirm, exchange_pair_keys, generate, import, split};
use crate::session::{Purpose, Session, agree_on_name};
use crate::{Access, PartySet, Request};
use faest::PublicKey;
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Input, clear::Clear};
use tf_net::{cheat, memory};

pub(super) fn reconstruct(shares: &[KeyShare], set: PartySet) -> [Gf128; 3] {
    let summands = set.iter().map(|id| shares[usize::from(id)].summands(set));
    summands.fold([Gf128::ZERO; 3], |sum, summand| std::array::from_fn(|i| sum[i] ^ summand[i]))
}

/// Exactly the sets that reach the threshold interpolate to the tagged key.
pub(super) fn check_sharing(shares: &[KeyShare]) {
    let public_key = shares[0].public_key;
    for bitmap in 1u32..1 << shares[0].holders().len() {
        let set = PartySet::from_bytes(bitmap.to_le_bytes());
        let [k, xi, tag] = reconstruct(shares, set);
        let key = SecretKey::new(public_key.scheme, k.to_bytes(), public_key.x);
        let enough = set.len() >= shares[0].threshold();
        assert_eq!(key.is_some_and(|key| *key.public_key() == public_key), enough);
        assert_eq!(tag == (xi * k) ^ (xi * xi * xi), enough);
    }
    for (i, a) in shares.iter().enumerate() {
        assert_eq!((a.me, a.group_digest()), (i, shares[0].group_digest()));
        assert_eq!(a.holders().contains(a.me()), *a.secrets != [Gf128::ZERO; 3]);
    }
}

#[test]
fn generated_keys_are_valid_and_correctly_shared() {
    // Enough seeds that some first candidates are forbidden keys.
    for seed in 0..24 {
        let (threshold, parties) = [(2, 2), (2, 3), (3, 5)][seed % 3];
        let scheme = Scheme { params: *faest::Params::ALL[seed % 4], ..SCHEME };
        check_sharing(&memory::run(parties, |net| {
            generate(&mut Clear::new(net, [seed as u8; 32]), scheme, threshold).unwrap()
        }));
    }
}

#[test]
fn imported_and_split_keys_keep_their_public_key() {
    let secret = SecretKey::generate(SCHEME);
    let imported = memory::run(4, |net| {
        let own = (net.me() == 2).then_some(&secret);
        import(&mut Clear::new(net, [1; 32]), 3, secret.public_key(), 2, own).unwrap()
    });
    for shares in [imported, split(&secret, 3, 4).unwrap()] {
        assert_eq!(shares[0].public_key(), secret.public_key());
        check_sharing(&shares);
    }
}

/// Signing works with any pair keys that match, but a third party that knows one can remove the masks.
#[test]
fn every_pair_of_every_sharing_has_its_own_key() {
    let secret = SecretKey::generate(SCHEME);
    let generated = || memory::run(4, |net| generate(&mut Clear::new(net, [1; 32]), SCHEME, 2).unwrap());
    let sharings = [generated(), generated(), split(&secret, 2, 4).unwrap(), split(&secret, 2, 4).unwrap()];
    let saved = |share: &KeyShare| KeyShare::from_bytes(&share.to_bytes()).unwrap().pair_keys.clone();
    let all: Vec<_> = sharings.iter().flatten().flat_map(saved).collect();
    for shares in &sharings {
        for (i, j) in (0..4).flat_map(|i| (0..i).map(move |j| (i, j))) {
            let key = saved(&shares[i])[j];
            assert!(key == saved(&shares[j])[i] && all.iter().filter(|&&other| other == key).count() == 2);
        }
    }
}

#[test]
fn a_pair_key_is_fresh_even_if_one_party_always_sends_the_same_part() {
    for stuck in 0..2 {
        let party = |mut net: tf_net::Net| {
            if net.me() == stuck {
                return net.exchange(&[7; 32]).unwrap()[1 - stuck].iter().map(|byte| byte ^ 7).collect();
            }
            exchange_pair_keys(&mut net).unwrap()[32 * stuck..][..32].to_vec()
        };
        let [first, second] = [(); 2].map(|_| memory::run(2, party));
        assert!(first[0] == first[1] && first != second);
    }
}

#[test]
fn an_owner_cannot_import_another_key() {
    struct ShiftKey;
    impl cheat::Script for ShiftKey {
        fn point(&mut self, site: &'static str, value: &mut [u8]) {
            if site == "imported key" {
                value[5] ^= 1;
            }
        }
        fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
            passed
        }
    }
    let secret = SecretKey::generate(SCHEME);
    for result in memory::run(3, |net| {
        cheat::follow(ShiftKey);
        let own = (net.me() == 0).then_some(&secret);
        import(&mut Clear::new(net, [1; 32]), 2, secret.public_key(), 0, own)
    }) {
        assert_eq!(failed_check(&result), "validation of the imported key");
    }
}

/// The key matches its public key, but no signature made with it would verify.
#[test]
fn an_owner_cannot_import_a_forbidden_key() {
    let (k, x) = (BitMatrix::from_bytes(1, 128, &[3; 16]), [0; 16]);
    let mut alone = Clear::alone([0; 32]);
    let shared = alone.constant(&k);
    let y = tf_circuit::owf::output(&mut alone, &SCHEME.params, &shared, &x).unwrap();
    let public_key = PublicKey { scheme: SCHEME, x, y: y.planes()[0].to_elements()[0].to_bytes() };
    memory::run(2, |net| {
        let mut abb = Clear::new(net, [1; 32]);
        if abb.net().me() == 0 {
            let purpose = [&b"import\0"[..], &public_key.to_bytes()].concat();
            agree_on_name(abb.net(), &[&purpose, &SCHEME.id(), &[2, 0]]).unwrap();
            abb.input(&[Input { owner: 0, shape: (1, 128), value: Some(&k) }]).unwrap();
        } else {
            assert_eq!(
                failed_check(&import(&mut abb, 2, &public_key, 0, None)),
                "validation of the imported key"
            );
        }
    });
}

/// If party 1 lost its share, party 0 would publish a key that cannot sign without the corrupt party.
#[test]
fn honest_parties_hold_the_key_even_if_only_one_of_them_gets_a_confirmation() {
    let outputs = memory::run(3, |net| {
        let mut abb = Clear::new(net, [1; 32]);
        let (share, net) = (generate(&mut abb, SCHEME, 2).unwrap(), abb.net());
        if net.me() == 2 {
            for (peer, digest) in [(0, share.group_digest()), (1, [0; 32])] {
                net.send(peer, &digest).and(net.recv(peer, 32)).unwrap();
            }
        }
        (net.me() != 2 && confirm(net, &share).is_ok(), share)
    });
    let (confirmed, shares): (Vec<_>, Vec<_>) = outputs.into_iter().unzip();
    assert_eq!(confirmed[..2], [true, false]);
    check_sharing(&shares);
}

/// With different lists, corrupt parties could relay between honest ones and read their channels.
#[test]
fn parties_must_agree_on_the_list_of_members() {
    let secret = SecretKey::generate(SCHEME);
    let keys = split(&secret, 2, 3).unwrap();
    let terms = crate::reshare::Terms { public_key: *secret.public_key(), access: 2.into(), holders: 3 };
    memory::run(3, |mut net| {
        let me = net.me();
        net.bind(if me == 1 { b"a, b, d" } else { b"a, b, c" });
        let mut spy = super::prover::Spy::new(net, 1, 1);
        for result in [
            generate(&mut spy, SCHEME, 2).map(drop),
            import(&mut spy, 2, secret.public_key(), 0, (me == 0).then_some(&secret)).map(drop),
            crate::reshare::hand_over(spy.net(), &terms, Some(&keys[me])).map(drop),
        ] {
            assert_eq!(failed_check(&result), "agreement on the session");
        }
        assert!(spy.calls.is_empty());
    });
}

#[test]
fn parties_must_agree_on_the_scheme_and_threshold() {
    for other in [
        (SCHEME, 3),
        (Scheme { variant: Variant::V3, ..SCHEME }, 2),
        (Scheme { params: faest::EM_128S, ..SCHEME }, 2),
    ] {
        for result in memory::run(3, |net| {
            let (scheme, threshold) = if net.me() == 1 { other } else { (SCHEME, 2) };
            generate(&mut Clear::new(net, [1; 32]), scheme, threshold)
        }) {
            assert_eq!(failed_check(&result), "agreement on the session");
        }
    }
}

#[test]
fn impossible_sharings_are_refused() {
    let secret = SecretKey::generate(SCHEME);
    for (threshold, parties) in [(0, 3), (1, 3), (4, 3), (2, 33)] {
        assert!(is_refused(&split(&secret, threshold, parties)));
    }
    assert!(split(&secret, 32, 32).is_ok());
}

#[test]
fn key_files_round_trip_and_reject_damage() {
    let bytes = shares(2, 3)[1].to_bytes();
    assert_eq!(*KeyShare::from_bytes(&bytes).unwrap().to_bytes(), *bytes);
    assert!(mutations(&bytes).all(|damaged| KeyShare::from_bytes(&damaged).is_err()));
}

#[test]
fn a_right_checksum_does_not_excuse_a_wrong_shape() {
    let changes: [fn(&mut KeyShare); 4] = [
        |share| share.me = 3,
        |share| share.access.threshold = 4,
        |share| share.pair_keys.push([0; 32]),
        |share| share.pair_keys.truncate(2),
    ];
    for change in changes {
        let mut share = shares(2, 3).remove(1);
        change(&mut share);
        assert!(KeyShare::from_bytes(&share.to_bytes()).is_err());
    }
}

#[test]
fn shares_and_their_encodings_are_wiped() {
    let share = shares(2, 3).remove(1);
    let (secrets, pair_key, mut bytes) =
        (crate::codec::encode(&*share.secrets), share.pair_keys[0], share.to_bytes());
    bytes[..32].copy_from_slice(&pair_key);
    assert!(bytes.starts_with(&pair_key));
    remains::assert_wiped(bytes, &[&secrets, &pair_key]);
    remains::assert_wiped(share, &[&secrets, &pair_key]);
}

#[test]
fn only_the_set_without_members_is_empty() {
    assert!(PartySet::all(0).is_empty() && !PartySet::new([31]).is_empty());
}

const HELPED: Access = Access { threshold: 2, helpers: 1 };

#[test]
fn a_helper_is_recorded_with_the_key_and_gets_no_share() {
    let secret = SecretKey::generate(SCHEME);
    let generated = memory::run(3, |net| generate(&mut Clear::new(net, [1; 32]), SCHEME, HELPED).unwrap());
    for shares in [generated, split(&secret, HELPED, 3).unwrap()] {
        let mut shares: Vec<_> =
            shares.iter().map(|share| KeyShare::from_bytes(&share.to_bytes()).unwrap()).collect();
        check_sharing(&shares);
        assert_eq!(shares[0].holders(), PartySet::all(2));
        shares[2].access.helpers = 0;
        assert_ne!(shares[2].group_digest(), shares[0].group_digest());
    }
    for helpers in [2, 3, 256, usize::MAX] {
        assert!(is_refused(&split(&secret, Access { helpers, ..HELPED }, 3)));
    }
    memory::run(3, |net| {
        let access = if net.me() == 2 { 2.into() } else { HELPED };
        assert_eq!(
            failed_check(&generate(&mut Clear::new(net, [1; 32]), SCHEME, access)),
            "agreement on the session"
        );
    });
}

#[test]
fn a_request_cannot_add_a_helper_or_make_one_sign() {
    let secret = SecretKey::generate(SCHEME);
    let (plain, helped) = (split(&secret, 2, 2).unwrap(), split(&secret, HELPED, 3).unwrap());
    for (key, signers) in [(&plain[0], [0, 1]), (&helped[0], [0, 2])] {
        let mut net = memory::named(memory::mesh(3).remove(0));
        assert!(is_refused(&Session::agree(
            &mut net,
            key,
            &Request::new(PartySet::all(3), PartySet::new(signers), 1),
            Purpose::Presign
        )));
    }
}
