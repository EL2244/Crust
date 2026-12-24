//! What the BLS ceremony leaves on the stack of its keys, polynomials, shares and the points that form pads.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]

mod dead;

use commonware_codec::Encode;
use commonware_cryptography::bls12381::primitives::group;
use commonware_math::algebra::{CryptoGroup, Random};
use curve25519_dalek::edwards::EdwardsPoint;
use curve25519_dalek::scalar::Scalar;
use dead::{holds, left};
use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::{Rng, SeedableRng};
use sha2::{Digest, Sha512};
use std::hint::black_box;
use yardsticks::bls::{MinSig, Variant};
use yardsticks::bls_keygen::{HostKey, Session, route_answers, route_dealings, start};

/// Whether f leaves half of one of the secrets on the stack.
fn leaves(secrets: &[[u8; 32]], f: &mut dyn FnMut()) -> bool {
    holds(&left(f), secrets)
}

/// Whether f leaves no secret, and a wipe reaches deepest: there lie zeros, and a few bytes of the wipe's own call.
fn clean(secrets: &[[u8; 32]], f: &mut dyn FnMut()) -> bool {
    let stack = left(f);
    !holds(&stack, secrets) && stack.iter().take(2048).filter(|&&byte| byte != 0).count() <= 128
}

#[test]
fn shared_points_do_not_stay_on_the_stack() {
    let pads = |i: u8| {
        Scalar::from_bytes_mod_order_wide(
            &Sha512::digest([&b"yardsticks/bls-host-pads"[..], &[i; 32]].concat()).into(),
        )
    };
    let shared = |(i, j)| EdwardsPoint::mul_base(&(pads(i) * pads(j))).compress().to_bytes();
    let mut points = Vec::from([(0, 1), (0, 2), (1, 2)].map(shared));
    // The coordinates of each product as they lie in memory, which give the point too.
    for (i, j) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
        let product = EdwardsPoint::mul_base(&pads(j)).compress().decompress().unwrap() * pads(i);
        let limbs: [[u8; 40]; 4] = unsafe { std::mem::transmute(product) };
        points.extend(limbs.map(|limb| <[u8; 32]>::try_from(&limb[..32]).unwrap()));
    }
    assert!(leaves(&points, &mut || {
        black_box(&mut points[0].clone());
    }));

    let mut keys: Vec<_> = (0..3).map(|i| HostKey::new(&[i; 32])).collect();
    keys.sort_by_key(HostKey::public);
    let session =
        Session::<MinSig>::new(0, 2, &keys.iter().map(HostKey::public).collect::<Vec<_>>()).unwrap();
    let mut started = Vec::new();
    for key in &keys {
        assert!(!leaves(&points, &mut || started.push(start(&session, key, &[7; 32]).unwrap())));
    }
    let (states, dealings): (Vec<_>, Vec<_>) = started.into_iter().unzip();
    let mut routed = route_dealings(&session, &dealings[..2]).unwrap();
    // A share that does not decode ends the call early.
    routed[2][1 + 2 * 96] ^= 0x80;
    for (i, (state, shares)) in states.into_iter().zip(&routed).enumerate() {
        let mut state = Some(state);
        let mut acknowledge = || assert_eq!(state.take().unwrap().acknowledge(shares).is_ok(), i < 2);
        assert!(!leaves(&points, &mut acknowledge));
    }
}

fn hash(parts: &[&[u8]]) -> [[u8; 32]; 2] {
    let wide = Sha512::digest(parts.concat());
    [wide[..32].try_into().unwrap(), wide[32..].try_into().unwrap()]
}

/// The key of a generator and the first blocks of its stream.
fn stream(key: [u8; 32]) -> [[u8; 32]; 9] {
    let mut parts = [key; 9];
    ChaCha20Rng::from_seed(key).fill_bytes(parts[1..].as_flattened_mut());
    parts
}

/// A scalar of BLS as it lies in memory, and its bytes in both orders.
fn forms(scalar: &group::Scalar) -> [[u8; 32]; 3] {
    let sent: [u8; 32] = scalar.encode()[..].try_into().unwrap();
    let mut turned = sent;
    turned.reverse();
    [unsafe { *std::ptr::from_ref(scalar).cast() }, sent, turned]
}

#[test]
fn keys_polynomials_and_shares_do_not_stay_on_the_stack() {
    let (seeds, dealing) = (vec![[11; 32], [12; 32], [13; 32]], Box::new(hash(&[b"dealing"])[0]));
    let mut secrets = vec![*dealing];
    for seed in &seeds {
        let signs = stream(hash(&[b"yardsticks/bls-host-signs", seed])[0]);
        let pads = hash(&[b"yardsticks/bls-host-pads", seed]);
        let reduced = Scalar::from_bytes_mod_order_wide(pads.as_flattened().try_into().unwrap());
        // The signing key is the start of the stream, and its hash gives the scalar and the key for nonces.
        secrets.extend([&signs[..], &hash(&[&signs[1]]), &pads, &[reduced.to_bytes()]].concat());
    }
    let mut keys = Vec::with_capacity(3);
    for seed in &seeds {
        assert!(clean(&secrets, &mut || keys.push(HostKey::new(seed))), "new");
    }
    assert!(clean(&secrets, &mut || _ = black_box(keys[0].public())), "public");
    // The control: a product with no wipe leaves its frames.
    assert!(!clean(&[], &mut || _ = black_box(EdwardsPoint::mul_base(&Scalar::ONE).compress())));
    keys.sort_by_key(HostKey::public);
    let listed: Vec<_> = keys.iter().map(HostKey::public).collect();
    let session = Session::<MinSig>::new(0, 2, &listed).unwrap();

    let setting = [&[0; 8][..], &[2, 0], MinSig::MESSAGE].concat();
    let id = hash(&[b"yardsticks/bls-ceremony", &[3, 0], listed.as_flattened(), &setting]);
    let mut polynomials = Vec::new();
    for own in &listed[..2] {
        let key = hash(&[b"yardsticks/bls-polynomial", &*dealing, id.as_flattened(), own])[0];
        let mut rng = ChaCha20Rng::from_seed(key);
        polynomials.push([group::Scalar::random(&mut rng), group::Scalar::random(&mut rng)]);
        secrets.extend(stream(key));
    }
    secrets.extend(polynomials.iter().flatten().flat_map(forms));
    for x in [1, 2, 3].map(group::Scalar::from_u64) {
        let at = |i: usize| polynomials[i][1].clone() * &x + &polynomials[i][0];
        secrets.extend([at(0), at(1), at(0) + &at(1)].iter().flat_map(forms));
    }

    let mut started = Vec::with_capacity(3);
    for key in &keys {
        assert!(clean(&secrets, &mut || started.push(start(&session, key, &dealing).unwrap())), "start");
    }
    let (states, dealings): (Vec<_>, Vec<_>) = started.into_iter().unzip();
    // The test seeks the true polynomials.
    for (dealing, polynomial) in dealings.iter().zip(&polynomials) {
        let image = |c: &group::Scalar| (group::G2::generator() * c).encode().to_vec();
        assert_eq!(dealing[1..1 + 2 * 96], polynomial.each_ref().map(image).concat());
    }
    let routed = route_dealings(&session, &dealings[..2]).unwrap();
    let mut answered = Vec::with_capacity(3);
    for (state, shares) in states.into_iter().zip(&routed) {
        let mut state = Some(state);
        let mut acknowledge = || answered.push(state.take().unwrap().acknowledge(shares).unwrap());
        assert!(clean(&secrets, &mut acknowledge), "acknowledge");
    }
    let (mut parties, answers): (Vec<_>, Vec<_>) = answered.into_iter().unzip();
    let routed = route_answers(&session, &answers).unwrap();
    let mut logs = Vec::with_capacity(2);
    for (party, answers) in parties.iter_mut().zip(&routed) {
        assert!(clean(&secrets, &mut || logs.push(party.log(answers).unwrap())), "log");
    }
    let (logs, mut shares) = (logs.concat(), Vec::with_capacity(3));
    for party in parties {
        let mut party = Some(party);
        // Logs that fail give the state back.
        let mut refuse = || party = party.take().unwrap().finish(&vec![0; logs.len()]).err().unwrap().0;
        assert!(clean(&secrets, &mut refuse), "refusal");
        let mut finish = || shares.push(party.take().unwrap().finish(&logs).ok().unwrap());
        assert!(clean(&secrets, &mut finish), "finish");
    }
}
