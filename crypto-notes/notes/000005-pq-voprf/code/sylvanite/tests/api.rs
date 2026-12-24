//! Round trips, misuse, and cheating servers and clients.
mod common;
use common::{Fixed, Rng, refs};
use sylvanite_core::params_ctx::{Ctx, Error as CoreError, F};
use sylvanite_core::params::Suite as Params;
use sylvanite_core::params::{DIGEST_BYTES, HW, SK_BYTES};
use sylvanite_core::{client, keygen, pack, server, wire};
use sylvanite::*;

fn info<S: Suite>() -> &'static [u8] {
    if S::TAGGED { b"tag" } else { b"" }
}

fn inputs<S: Suite>(x: u8) -> Vec<Vec<u8>> {
    (0..S::OUTPUTS).map(|i| vec![x, i as u8]).collect()
}

fn round_trip<S: Suite>() {
    let mut rng = Rng::new(1);
    let (server, pk) = Server::<S>::generate(&mut rng).unwrap();
    let (other, other_pk) = Server::<S>::generate(&mut rng).unwrap();
    let kref = KeyRef::from_bytes(server.key_ref().as_bytes()).unwrap();
    server.check_public_key(&pk).unwrap();
    assert_eq!(server.check_public_key(&other_pk), Err(Error::InvalidKey));
    assert_eq!(PublicKey::<S>::validate(&other_pk, &kref).err(), Some(Error::InvalidKey));
    let short = PublicKey::<S>::shorten(&pk).unwrap();
    assert_eq!(PublicKey::<S>::from_short(&short, &Validated::from_protected_storage(other.key_ref())).err(), Some(Error::InvalidKey));
    let validated = PublicKey::<S>::validate(&pk, &kref).unwrap().validated();
    assert_eq!(validated.reference(), &kref);
    let key = PublicKey::<S>::from_short(&short, &validated).unwrap();
    let server = Server::<S>::from_bytes(&server.to_bytes()).unwrap();
    let evaluator = Evaluator::<S>::from_bytes(&server.evaluation_key()).unwrap();
    assert_eq!(evaluator.key_ref(), kref);
    assert_eq!(server.evaluation_key().len(), S::EVALUATION_KEY_LEN);

    let (ins, tag) = (inputs::<S>(0), info::<S>());
    let (request, state) = key.blind_batch(&refs(&ins), tag, &mut rng).unwrap();
    let (request2, state2) = key.blind_batch(&refs(&ins), tag, &mut rng).unwrap();
    assert_ne!(request[..64], request2[..64]);
    let response = server.blind_evaluate(&request, tag).unwrap();
    assert_eq!(response.len(), S::RESPONSE_LEN);
    let out = state.finalize_batch(&response).unwrap();
    for (x, y) in ins.iter().zip(&out) {
        assert!(evaluator.verify(x, tag, y.as_bytes()));
        assert!(!evaluator.verify(b"other", tag, y.as_bytes()));
        assert!(!evaluator.verify(x, b"other", y.as_bytes()));
        assert!(!evaluator.verify(x, tag, &y.as_bytes()[..DIGEST_BYTES - 1]));
        assert_ne!(other.evaluate(x, tag).unwrap(), *y);
    }

    // A response replayed from another session.
    match state2.finalize_batch(&response) {
        Ok(wrong) => assert!(!S::VERIFIABLE && wrong[0] != out[0]),
        Err(e) => assert!(S::VERIFIABLE && e == Error::Verify),
    }
    // A request for another key or tag, and one ciphertext with the proof of another.
    assert_eq!(other.blind_evaluate(&request, tag), Err(Error::InvalidRequest));
    assert_eq!(server.blind_evaluate(&request, b"other"), Err(Error::InvalidRequest));
    let ct = 8 * wire::ct_words(&Ctx::new(S::PARAMS));
    let spliced = [&request[..ct], &request2[ct..]].concat();
    assert_eq!(server.blind_evaluate(&spliced, tag), Err(Error::InvalidRequest));

    let long = vec![0u8; 65535];
    let mut bad = refs(&ins);
    bad[0] = &long;
    assert_eq!(key.blind_batch(&bad, tag, &mut rng).err(), Some(Error::InvalidInput));
    assert_eq!(key.blind_batch(&[], tag, &mut rng).err(), Some(Error::InvalidInput));
    assert_eq!(key.blind_batch(&refs(&ins), &long, &mut rng).err(), Some(Error::InvalidInput));
    assert_eq!(server.evaluate(b"", &long).err(), Some(Error::InvalidInput));
    assert_eq!(server.blind_evaluate(&request, &long), Err(Error::InvalidRequest));
    assert_eq!(key.blind_batch(&refs(&ins), tag, &mut Fixed(vec![0; DIGEST_BYTES - 1])).err(), Some(Error::Rng));
    assert_eq!(derive_seed::<S>(&[0; DIGEST_BYTES - 1], b"").err(), Some(Error::InvalidInput));
}

/// A server that multiplies chosen slots by a constant.
fn cheating_server<S: Suite>() {
    let cx = Ctx::new(S::PARAMS);
    let (pk, sk) = keygen::generate(&cx, &[3; HW]).unwrap();
    let (key, srv) = (keygen::validate(&cx, &pk).unwrap(), server::load_sk(&cx, &sk).unwrap());
    let tag = info::<S>();
    let (request, st) = client::blind(&cx, &key, tag, inputs::<S>(1), &[4; HW]).unwrap();
    let (u, v) = server::verify_request(&cx, &key, tag, &request).unwrap();
    let z = server::decrypt(&cx, &srv.st, &u, &v);
    let delta = cx.fc.from_wide(&[2]);
    let answer = |scale: &dyn Fn(usize) -> bool| {
        let z: Vec<F> = z.iter().enumerate().map(|(j, x)| if scale(j) { cx.fc.mul(x, &delta) } else { *x }).collect();
        client::finalize(&cx, &st, &server::respond(&cx, &key.kid, tag, &st.ct, &z))
    };
    let honest = answer(&|_| false).unwrap();
    // Control: a server that knows where the copies of input 0 are cheats unseen.
    let lucky = answer(&|j| st.src[j] == 0).unwrap();
    assert_ne!(lucky[0], honest[0]);
    assert_eq!(lucky[1..], honest[1..]);
    if !S::VERIFIABLE {
        return;
    }
    assert_eq!(answer(&|j| j == 0), Err(CoreError::Verify));
    assert_eq!(answer(&|_| true), Err(CoreError::Verify));
    assert_eq!(answer(&|j| j < S::OUTPUTS), Err(CoreError::Verify));
    // One wrong guess about one slot is enough, and so is a fault in one check slot.
    for wrong in (S::OUTPUTS..z.len()).step_by(if S::OUTPUTS > 1 { 23 } else { 1 }) {
        assert_eq!(answer(&|j| (st.src[j] == 0) != (j == wrong)), Err(CoreError::Verify));
        assert_eq!(answer(&|j| j == wrong), Err(CoreError::Verify));
    }
    // Decryption with another key.
    let (_, sk2) = keygen::generate(&cx, &[5; HW]).unwrap();
    let z2 = server::decrypt(&cx, &server::load_sk(&cx, &sk2).unwrap().st, &u, &v);
    let response = server::respond(&cx, &key.kid, tag, &st.ct, &z2);
    assert_eq!(client::finalize(&cx, &st, &response), Err(CoreError::Verify));
}

/// The squared norms of the two projections in a request.
fn projection_norms(cx: &Ctx, request: &[u8]) -> [u128; 2] {
    let (s, w) = (&cx.s, pack::bytes_to_words(request).unwrap());
    let mut at = wire::ct_words(cx) + HW + pack::packed_words(s.qb as u32, s.client.eta * (s.client.k + s.client.ell + 1));
    [(s.zb1 as u32, s.j1), (s.zb2 as u32, s.j2)].map(|(bits, n)| {
        let z = pack::unpack(bits, n, u64::MAX, &w, at).unwrap();
        at += pack::packed_words(bits, n);
        z.iter().map(|&x| (x as i128 - (1 << (bits - 1))).pow(2) as u128).sum()
    })
}

/// A client that runs the honest code with looser parameters.
fn cheating_client<S: Suite>() {
    let (server, pk) = Server::<S>::from_seed(&[6; DIGEST_BYTES]).unwrap();
    let short = PublicKey::<S>::shorten(&pk).unwrap();
    let request = |s: &Params, rnd| {
        let cx = Ctx::new(s);
        let key = keygen::load_short(&cx, &short).unwrap();
        let request = client::blind(&cx, &key, info::<S>(), inputs::<S>(2), &[rnd; HW]).unwrap().0;
        (projection_norms(&cx, &request), server.blind_evaluate(&request, info::<S>()).is_ok(), request)
    };
    // Wider masks and no restart on the norm tests: the server accepts exactly the requests within both bounds.
    let mut loose = *S::PARAMS;
    for l in [&mut loose.lad_y1, &mut loose.lad_y2] {
        l.steps[l.len - 1].1 += l.steps[l.len - 1].1 / 8;
    }
    loose.t1_sq *= 4;
    loose.t2_sq *= 4;
    for rnd in 0..6 {
        let (norms, accepted, _) = request(&loose, rnd);
        assert_eq!(accepted, norms[0] <= S::PARAMS.t1_sq && norms[1] <= S::PARAMS.t2_sq);
    }
    // Each norm test decides on its own, at the exact boundary.
    let (norms, _, honest) = request(S::PARAMS, 0);
    for (d1, d2) in [(0, 0), (1, 0), (0, 1)] {
        let cx = Ctx::new(&Params { t1_sq: norms[0] - d1, t2_sq: norms[1] - d2, ..*S::PARAMS });
        let key = keygen::load_short(&cx, &short).unwrap();
        assert_eq!(server::verify_request(&cx, &key, info::<S>(), &honest).is_some(), d1 + d2 == 0);
    }
    // A proof of another relation: beta is not weighted.
    loose = *S::PARAMS;
    loose.weight = 1;
    assert!(!request(&loose, 0).1);
}

each_suite!(round_trip, cheating_server, cheating_client);

#[test]
fn the_public_key_is_recomputed_only_if_it_is_the_same() {
    let (server, pk) = Server::<P192T>::from_seed(&[1; DIGEST_BYTES]).unwrap();
    assert_eq!(server.public_key().unwrap(), pk);
    // A key record that names another proof for the same seed.
    let cx = Ctx::new(P192T::PARAMS);
    let mut sk = server.to_bytes().to_vec();
    sk[60] ^= 1;
    let mut short = PublicKey::<P192T>::shorten(&pk).unwrap();
    let n = short.len();
    short[n - DIGEST_BYTES..].copy_from_slice(&sk[3 + DIGEST_BYTES..SK_BYTES - DIGEST_BYTES]);
    let kid = keygen::load_short(&cx, &short).unwrap().kid;
    sk[SK_BYTES - DIGEST_BYTES..].copy_from_slice(&sylvanite_core::transcript::digest_to_bytes(&kid));
    assert_eq!(Server::<P192T>::from_bytes(&sk).unwrap().public_key(), Err(Error::Fault));
}

#[test]
fn damage_to_stored_keys_is_found() {
    let (server, _) = Server::<P192T>::generate(&mut Rng::new(1)).unwrap();
    for key in [server.to_bytes(), server.evaluation_key()] {
        let stored = add_check(&key).unwrap();
        assert_eq!(strip_check(&stored), Ok(&key[..]));
        for i in 0..stored.len() {
            let (mut flipped, mut torn) = (stored.to_vec(), stored.to_vec());
            flipped[i] ^= 4;
            torn[i.min(key.len())..].fill(0);
            for bad in [&flipped[..], &torn, &stored[..i]] {
                assert_eq!(strip_check(bad), Err(Error::Deserialize));
            }
        }
    }
}

#[test]
fn unknown_codes_are_refused() {
    use sylvanite::scheme::Scheme;
    let known: Vec<_> = (0..=255).filter(|&c| Scheme::from_code(c).is_some()).collect();
    assert_eq!(known, [2, 3, 4, 5]);
    assert!(["P192", "V192+P384", ""].iter().all(|n| Scheme::from_name(n).is_none()));
    assert!([0, 1, 6, 0x13].iter().all(|&c| sylvanite_core::api::context(c).is_none()));
}

#[test]
fn keys_do_not_cross_suites() {
    let (server, pk) = Server::<V192>::from_seed(&[1; DIGEST_BYTES]).unwrap();
    assert!(Server::<V192T>::from_bytes(&server.to_bytes()).is_err());
    assert!(Evaluator::<B192>::from_bytes(&server.evaluation_key()).is_err());
    assert!(PublicKey::<V192T>::validate_any(&pk).is_err());
}

#[test]
fn every_processor_level_gives_the_same_bytes() {
    use sylvanite_ct::cpu::{Level, limit};
    let run = || {
        let (server, pk) = Server::<P192T>::from_seed(&[2; DIGEST_BYTES]).unwrap();
        let (request, state) = PublicKey::<P192T>::validate_any(&pk).unwrap().blind(b"x", b"t", &mut Rng::new(1)).unwrap();
        let response = server.blind_evaluate(&request, b"t").unwrap();
        (pk, request, state.finalize(&response).unwrap(), response)
    };
    // A level that the processor lacks runs as the one below.
    let [base, v3, v4] = [Level::Base, Level::V3, Level::V4].map(|l| (limit(l), run()).1);
    assert!(base == v3 && base == v4);
}
