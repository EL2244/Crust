//! The labels that a party forms: each hash of a proof reads all its inputs, the mask of a tag reads its item and its
//! polynomial, and the salts read the first view. Also the edges of (T3) on one polynomial, two checks of a request
//! for the next round, the four tests behind the verdict on the proofs, and checks that stand behind other checks,
//! on states made by hand.
use super::*;
use mldsa::ring::sub;
use nunatak::field::Field;

#[test]
fn a_provers_view_reads_its_place_the_view_the_salt_and_the_top_shares() {
    let (v, salt, top) = ([1u8; 64], [2u8; 32], [3u8; 40]);
    let pv = evaluator_prover_view(1, &v, &salt, &top);
    assert_eq!(evaluator_prover_view(1, &v, &salt, &top), pv);
    assert_ne!(evaluator_prover_view(2, &v, &salt, &top), pv);
    assert_ne!(evaluator_prover_view(1, &[9; 64], &salt, &top), pv);
    assert_ne!(evaluator_prover_view(1, &v, &[9; 32], &top), pv);
    for at in 0..top.len() {
        let mut other = top;
        other[at] ^= 1;
        assert_ne!(evaluator_prover_view(1, &v, &salt, &other), pv, "byte {at}");
    }
    assert_eq!(dealer_prover_view(&v), dealer_prover_view(&v));
    assert_ne!(dealer_prover_view(&[9; 64]), dealer_prover_view(&v));
}

#[test]
fn the_hashes_of_coins_read_the_key_the_view_and_the_coins() {
    let (kd, pv, coins) = ([1u8; 64], [2u8; 64], [3u8; check::COINS_LEN]);
    let (verdict, used) = (verdict_hash(&kd, &pv, &coins), coins_used(&kd, &coins));
    assert_eq!((verdict_hash(&kd, &pv, &coins), coins_used(&kd, &coins)), (verdict, used));
    assert_ne!(verdict_hash(&[9; 64], &pv, &coins), verdict);
    assert_ne!(verdict_hash(&kd, &[9; 64], &coins), verdict);
    assert_ne!(coins_used(&[9; 64], &coins), used);
    for at in 0..coins.len() {
        let mut other = coins;
        other[at] ^= 1;
        assert_ne!(verdict_hash(&kd, &pv, &other), verdict, "byte {at}");
        assert_ne!(coins_used(&kd, &other), used, "byte {at}");
    }
}

#[test]
fn each_item_has_a_code_of_its_own() {
    let items = [(0, None), (1, None), (0, Some(0)), (0, Some(1)), (1, Some(0)), (1, Some(1))];
    for i in 0..items.len() {
        for j in 0..i {
            let (x, y) = (items[i], items[j]);
            assert_ne!(item_code(x.0, x.1), item_code(y.0, y.1), "{x:?} {y:?}");
        }
    }
}

#[test]
fn the_dealers_tags_take_a_fresh_mask_for_each_item_and_polynomial() {
    // Two tags under one mask would show the prover chi on the difference of two values that it knows, and enough
    // such pairs would give it chi. D's tags for E1 toward E2, less chi on the tagged values, are the masks.
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let keys = Keys::decode(&stored[0]).unwrap();
    let items = vec![(0, 0), (0, 1), (1, 0)];
    let message = link::formatted(b"", b"masks").unwrap();
    let session = Session { kind: Kind::Attempts, plan: 1, roles: [0, 1, 2], message, items };
    let (run, _) = Run::start(&keys, session, &[]).unwrap();
    let bytes = run.dealer_tags_for(&keys, 1, 2);
    assert_eq!(bytes.len(), TAG_BYTES * (6 * 3 + 5 * 2));
    let (chi, _) = tags::lasting(&keys.seeds[1], &keys.kd, keys.rules, 2);
    let mut masks: Vec<Tag> = Vec::new();
    let mut take = |p: usize, values: &[u32]| {
        let tag = tags::decode(&bytes, TAG_BYTES * masks.len()).unwrap();
        let keyed = tags::poly_tag(&chi, p, values);
        masks.push(core::array::from_fn(|r| sub(tag[r], keyed[r])));
    };
    for i in 0..3 {
        for p in 0..6 {
            take(5 + p, &poly(&run.xi2[i][2], p));
        }
    }
    for k in 0..2 {
        for p in 0..5 {
            take(p, &poly(&run.nonces[k].xi[2], p));
        }
    }
    // The control: the first mask of an attempt and of a nonce are those that the specification names, so the
    // differences are the masks.
    assert_eq!(masks[18], item_mask(&keys.seeds[1], &keys.kd, &run.mu, &item_code(0, None), 0, 2));
    assert_eq!(masks[0], item_mask(&keys.seeds[1], &keys.kd, &run.mu, &item_code(0, Some(0)), 5, 2));
    for i in 0..masks.len() {
        for j in 0..i {
            assert_ne!(masks[i], masks[j], "tags {j} and {i}");
        }
    }
}

#[test]
fn each_salt_comes_from_a_key_that_the_first_verifier_lacks_and_reads_the_first_view() {
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let keys = Keys::decode(&stored[2]).unwrap();
    let mut seen = Vec::new();
    for nu in 0..2 {
        let message = link::formatted(b"", b"salts").unwrap();
        let session =
            Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message, items: vec![(nu, 0)] };
        let first = session.first_view(&keys.kd, &sign::mu(&keys.tr(), &session.message));
        let (run, _) = Run::start(&keys, session, &[]).unwrap();
        // At E2: the evaluators' salt comes from their pair key, which D lacks, and D's salt from the seed that E1
        // lacks (Table 10 of the specification).
        assert_eq!(run.salt, derive(&keys.pair[1], b"proof-salt", &first));
        assert_eq!(run.dealer_salt, derive(&keys.seeds[1], b"proof-salt", &first));
        seen.push((run.salt, run.dealer_salt));
    }
    assert_ne!(seen[0].0, seen[1].0);
    assert_ne!(seen[0].1, seen[1].1);
}

#[test]
fn the_test_of_a_refused_polynomial_has_the_edges_of_t3() {
    // E1 tests E2's refusal on one polynomial. A narrower window than E2's would let a corrupt E2 skip a nonce,
    // and a wider one would refuse an honest E2.
    for p in [0, 4] {
        for at in [0, 255] {
            for (value, fails) in [(T3_LOW - 1, true), (T3_LOW, false), (T3_END - 1, false), (T3_END, true)] {
                let mut psi = vec![Q / 2; NONCE_LEN];
                psi[256 * p + at] = value;
                assert_eq!(t3_fails(&poly(&psi, p)), fails, "value {value} at {at}");
                assert_eq!(sign::high_test(&psi) == Some(p), fails, "value {value} at {at}");
            }
        }
    }
}

/// D's answer to its first delivery in a session for nonces, after a change of the delivery and of the view that the
/// request names.
fn next_at_the_dealer(change: fn(&mut Delivery, &mut View)) -> Result<Vec<u8>, Abort> {
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let mut dealer = Party::decode(&stored[0]).unwrap();
    let kd = dealer.keys().kd;
    let message = link::formatted(b"", b"next").unwrap();
    let session = Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message, items: vec![(0, 0)] };
    let first = session.first_view(&kd, &sign::mu(&dealer.keys().tr(), &session.message));
    let deal = dealer.answer(&Request::Start(session, Vec::new()).encode(&[7; 32]), b"", b"next").unwrap();
    let mut slots = [None; 6];
    slots[slot_place(0, 2)] = Some(slot_hash(&kd, Reply::decode(&deal).unwrap().out[2].as_ref().unwrap()));
    let mut view = link::next_view(&first, &slots);
    let mut delivery = Delivery { inbox: [None, None, None], slots };
    change(&mut delivery, &mut view);
    dealer.answer(&Request::Next(view, delivery).encode(&[7; 32]), b"", b"next")
}

#[test]
fn a_next_round_must_name_the_view_after_it_and_bring_no_message_from_the_party_itself() {
    assert!(next_at_the_dealer(|_, _| {}).is_ok());
    assert_eq!(next_at_the_dealer(|_, view| view[63] ^= 1), Err(Abort::Cache));
    assert_eq!(next_at_the_dealer(|d, _| d.inbox[0] = Some(vec![0; 40])), Err(Abort::Link));
}

#[test]
fn an_evaluator_makes_all_four_tests_of_the_verdicts_whichever_fails() {
    // A skipped test would let time show which of the four failed, where the design shows one verdict.
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    for me in [1, 2] {
        let keys = Keys::decode(&stored[me]).unwrap();
        let message = link::formatted(b"", b"verdicts").unwrap();
        let session = Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message, items: vec![(0, 0)] };
        let (mut run, _) = Run::start(&keys, session, &[]).unwrap();
        let g = |x: u64| Gf256([x, x + 1, x + 2, x + 3]);
        (run.other_pair, run.dealer_pair) = ((g(10), g(20)), (g(30), g(40)));
        (run.other_coins, run.dealer_coins) =
            (Bytes(vec![1; check::COINS_LEN]), Bytes(vec![2; check::COINS_LEN]));
        let verdict = |u: Gf256, own: (Gf256, Gf256), hash: View| {
            [&check::pair_bytes(&(u, u.mul(own.0).sub(own.1)))[..], &hash[..]].concat()
        };
        let from_dealer =
            verdict(g(50), run.other_pair, verdict_hash(&keys.kd, &run.other_view, &run.other_coins.0));
        let from_other = verdict(g(60), run.dealer_pair, coins_used(&keys.kd, &run.dealer_coins.0));
        for false_ones in 0..16 {
            let mut plain = [from_dealer.clone(), Vec::new(), Vec::new()];
            plain[3 - me] = from_other.clone();
            for (bit, from, at) in [(1, 0, 40), (2, 0, 127), (4, 3 - me, 40), (8, 3 - me, 64)] {
                plain[from][at] ^= (false_ones & bit != 0) as u8;
            }
            let before = check::MADE.get();
            let want = if false_ones == 0 { Ok(()) } else { Err(Abort::Proof) };
            assert_eq!(run.verdicts(&keys, &plain), want, "party {me}, case {false_ones}");
            assert_eq!(check::MADE.get() - before, 4, "party {me}, case {false_ones}");
        }
    }
}

#[test]
fn the_hash_of_a_set_reads_the_view_and_each_value_and_goes_with_attempts_under_a_name() {
    let (v, set) = ([1u8; 64], vec![[2u32; 9]; 3]);
    let mut input = v.to_vec();
    set.iter().for_each(|t| tags::encode(t, &mut input));
    assert_eq!(set_hash(&v, &set), view(b"held-set", &input));
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let mut keys = Keys::decode(&stored[1]).unwrap();
    keys.names[0] = [5; 64];
    for (kind, peer, want) in
        [(Kind::Attempts, 0, true), (Kind::Attempts, 2, false), (Kind::Nonces, 0, false)]
    {
        let session = Session { kind, plan: 1, roles: [0, 1, 2], message: Vec::new(), items: vec![(0, 0)] };
        assert_eq!(hashes_set(&keys, &session, peer), want);
    }
}

/// An evaluator at the start of a session on nonce 0.
fn started(me: usize) -> (Keys, Run) {
    let (_, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let keys = Keys::decode(&stored[me]).unwrap();
    let message = link::formatted(b"", b"state").unwrap();
    let session = Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message, items: vec![(0, 0)] };
    let (run, _) = Run::start(&keys, session, &[]).unwrap();
    (keys, run)
}

/// E1 after step 7 with one attempt on nonce 0.
fn with_attempt(a: u32, passed: bool, failed: bool) -> (Keys, Run) {
    let (keys, mut run) = started(1);
    let (w1, c_tilde, ct0, show2, own2) = Default::default();
    run.attempts = vec![Attempt { nu: 0, a, nonce: 0, w1, c_tilde, c: [0; 256], ct0, show2, own2 }];
    run.passes = vec![passed.then_some(0)];
    run.report = if failed { vec![Fact::High(0)] } else { Vec::new() };
    (keys, run)
}

#[test]
fn halves_that_come_beside_unused_ones_are_refused_at_once() {
    let (_, mut run) = started(2);
    assert_eq!(run.receive_dealt(&[0; 8]), Ok(()));
    assert_eq!(run.receive_dealt(&[0; 8]), Err(Abort::Malformed));
}

#[test]
fn a_rounding_is_taken_only_if_its_proof_holds() {
    let (keys, run) = started(1);
    let fact = Fact::Rounding(0, vec![0; NONCE_LEN]);
    let mut cookie = link::cookie(&keys.cookie, &keys.kd, &run.mu, &fact);
    for holds in [true, false] {
        let given = Given { fact: fact.clone(), proof: Proof::Cookie(cookie) };
        assert_eq!(gives_rounding(&keys, &run.mu, &[0, 2], &given, 0), holds);
        cookie[0] ^= 1;
    }
}

#[test]
fn a_nonce_failed_whole_if_its_last_attempt_is_listed_none_passed_and_the_failure_is_recorded() {
    for case in 0..8 {
        let (last, passed, failed) = (case & 1 != 0, case & 2 != 0, case & 4 != 0);
        let (_, run) = with_attempt(if last { LIMIT - 1 } else { 0 }, passed, failed);
        assert_eq!(run.failed_all(0), last && !passed && failed, "case {case}");
    }
}

#[test]
fn after_a_signature_a_wait_is_true_and_a_second_release_is_false() {
    for (signed, wait, release) in
        [(false, Err(Abort::Claim), Err(Abort::Malformed)), (true, Ok(()), Err(Abort::Claim))]
    {
        let (keys, mut run) = with_attempt(0, true, false);
        run.signature = signed.then(Vec::new);
        assert_eq!(run.nine_nonce(&keys, 0, &[0], &mut 0, &mut true), wait);
        assert_eq!(run.nine_nonce(&keys, 0, &[2, 0, 0, 0, 0], &mut 0, &mut true), release);
    }
}

#[test]
fn top_shares_are_refused_before_the_top_is_open() {
    let (pk, stored) = crate::keys::generate(&[6; 32]).unwrap();
    let mut parties = [0, 1, 2].map(|i| Party::decode(&stored[i]).unwrap());
    let (kd, order) = (parties[0].keys.kd, vec![[0, 1, 2]]);
    let mut c =
        crate::coordinator::Coordinator::new(&pk, kd, b"", b"top", &[9; 32], 1, 1, 0, 1, order).unwrap();
    for _ in 0..3 {
        for (party, request) in c.requests() {
            let reply = parties[party].answer(&request, b"", b"top");
            c.take(party, &request, reply);
        }
    }
    // The levels have the length that the relations of the first exchange ask for, so only the planes are untimely.
    let mut run = parties[1].cache.take().unwrap();
    let levels = check::levels_bytes(&run.adder.rel[SECOND][1], run.words);
    let message = vec![0; 8 * run.adder.plan().top * run.words + levels];
    assert_eq!(run.hear_other(&parties[1].keys, &message), Err(Abort::Malformed));
}

#[test]
fn tests_over_lists_keep_an_early_verdict() {
    let mut bytes = Vec::new();
    pack(&[Q, Q, 0, 0, 0, 0, 0, 0], WIDE, &mut bytes);
    assert!(read_values(&bytes, &mut 0, 8).is_err());
    let (keys, mut run) = started(1);
    let fact = Fact::High(0);
    let given = |flip: u8| {
        let mut cookie = link::cookie(&keys.cookie, &keys.kd, &run.mu, &fact);
        cookie[0] ^= flip;
        Given { fact: fact.clone(), proof: Proof::Cookie(cookie) }
    };
    assert!(!all_hold(&keys, &run.mu, &[0, 2], &[given(1), given(0)]));
    assert!(has_fact(&keys, &run.mu, &[0, 2], &[given(0), given(1)], &fact));
    run.report = vec![Fact::High(0), Fact::High(1)];
    assert!(run.recorded(&fact));
}
