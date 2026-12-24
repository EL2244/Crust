//! Cheating moves, each refused by an honest party or outlasted by the coordinator with the same signature, beside
//! a twin run in which nobody cheats. Move n is attack n of proofs/stateless-four.md, section 7.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{Approves, CALM, FAILS, SIGNS, STAMP, World, four_triples};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::adder::Role;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{Fact, Given, Kind, Proof, Request, Session, formatted};
#[cfg(feature = "cheat")]
use nunatak_stateless::party::Lie;

/// The honest signature of a message, from a run in which no triple fails.
fn honest(message: &[u8]) -> Vec<u8> {
    let mut world = World::generate(Seeds::Run(7));
    let mut meter = Meter::new(4);
    let (sig, counts) = world.sign(&mut meter, b"", message, CALM, &four_triples()).expect("honest");
    assert_eq!(counts.failed_triples, 0);
    sig
}

/// Signs with one party cheating, and gives the signature and the number of failed triples.
#[cfg(feature = "cheat")]
fn with_lie(party: usize, lie: Lie, message: &[u8]) -> (Vec<u8>, usize) {
    let (sig, failed, _) = refused_by(party, lie, message);
    (sig, failed)
}

/// The same, with the refusals that ended sessions.
#[cfg(feature = "cheat")]
fn refused_by(party: usize, lie: Lie, message: &[u8]) -> (Vec<u8>, usize, Vec<(usize, Abort)>) {
    let mut world = World::generate(Seeds::Run(7));
    world.parties[party].cheat(lie);
    let mut meter = Meter::new(4);
    let (sig, counts) = world.sign(&mut meter, b"", message, CALM, &four_triples()).expect("outlasted");
    (sig, counts.failed_triples, world.refusals.clone())
}

/// Checks the signature, and that the named party refused for the named reason, at least once.
fn check(want: &[u8], got: (Vec<u8>, usize, Vec<(usize, Abort)>), honest: usize, reason: Abort) {
    assert_eq!(got.0, want);
    assert!(got.2.contains(&(honest, reason)), "{:?}", got.2);
}

/// The first triple is [0, 1, 2]: D is party 0, E1 party 1, E2 party 2. With the plan of two exchanges the
/// carry into place b opens at exchange 3, and the proofs go in round 4.
#[cfg(feature = "cheat")]
#[test]
fn a_flipped_share_in_an_exchange_is_caught_by_the_proof_and_outlasted() {
    let want = honest(b"flip");
    // Masks that ignored the view would let this read a propagate bit; here the proof refuses it (move 1).
    let lie = Lie::Flip { kind: Kind::Nonces, role: Role::Second, round: 1, to: 1, at: 3, bit: 2 };
    check(&want, refused_by(2, lie, b"flip"), 1, Abort::Proof);
}

#[cfg(feature = "cheat")]
#[test]
fn a_flipped_last_exchange_is_caught_and_outlasted() {
    let want = honest(b"last");
    // Unmasking with no check would show every carry (move 2).
    let lie = Lie::Flip { kind: Kind::Attempts, role: Role::Second, round: 3, to: 1, at: 9, bit: 5 };
    check(&want, refused_by(2, lie, b"last"), 1, Abort::Proof);
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_dealt_value_is_caught_by_the_proofs_and_outlasted() {
    let want = honest(b"dealt");
    // Pads that ignored the view would show a bit of r (move 3).
    let lie = Lie::Flip { kind: Kind::Nonces, role: Role::Dealer, round: 0, to: 2, at: 17, bit: 1 };
    check(&want, refused_by(0, lie, b"dealt"), 1, Abort::Proof);
    // This dealer goes on from the false value, so its own proof alone fails (see tests/checks.rs).
    check(&want, refused_by(0, Lie::FalseDeal, b"dealt"), 1, Abort::Proof);
}

#[cfg(feature = "cheat")]
#[test]
fn a_missing_last_entry_is_refused_and_outlasted() {
    let want = honest(b"entry");
    // E2 says "no decision" for every nonce, which would stall the triple with no failure (move 8).
    let lie = Lie::Replace { kind: Kind::Attempts, role: Role::Second, round: 9, to: 1, with: vec![0] };
    check(&want, refused_by(2, lie, b"entry"), 1, Abort::Claim);
}

#[cfg(feature = "cheat")]
#[test]
fn false_reports_of_one_party_do_not_count_and_are_outlasted() {
    let want = honest(b"facts");
    // A false rounding fails the first two triples, where its reporter evaluates, and not the third (move 9).
    assert_eq!(with_lie(1, Lie::FalseRounding, b"facts"), (want.clone(), 2));
    // False MACs cost the first triple nothing, since both evaluators go on from their own cookies.
    assert_eq!(with_lie(2, Lie::FalseMacs, b"facts"), (want, 0));
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_claim_of_failure_or_of_a_pass_is_refused_and_outlasted() {
    // The first attempt fails, so that a claim of its pass is false, and the second signs.
    let m = World::generate(Seeds::Run(7)).message_with("claims", &[(0, 1, SIGNS), (0, 0, FAILS)]);
    let want = honest(&m);
    // E1 calls a passing attempt failed, or a failing one passed, and E2 calls a passing nonce failed: each would
    // skip the one signature or release a rejected response. Party 1 is E1 and party 2 is E2 of the first triple.
    check(&want, refused_by(1, Lie::FalseFailure, &m), 2, Abort::Claim);
    check(&want, refused_by(1, Lie::FalseHints, &m), 2, Abort::Claim);
    check(&want, refused_by(1, Lie::FalsePass, &m), 2, Abort::Claim);
    check(&want, refused_by(2, Lie::FalseRefusal, &m), 1, Abort::Claim);
}

#[cfg(feature = "cheat")]
#[test]
fn dealt_planes_beyond_the_due_ones_are_refused_and_outlasted() {
    let want = honest(b"extra");
    // D appends a word to its products of the last exchange (round 3 on this plan), which E2 must not ignore.
    let lie = Lie::Append { kind: Kind::Nonces, role: Role::Dealer, round: 3, to: 2, with: vec![0; 8] };
    check(&want, refused_by(0, lie, b"extra"), 2, Abort::Malformed);
}

#[cfg(feature = "cheat")]
#[test]
fn false_values_under_tags_are_refused_and_outlasted() {
    let want = honest(b"tags");
    // With two exchanges, E2 shows psi' in round 7 (step 6), and the evaluators unmask eta in round 6.
    for (party, lie, honest, reason) in [
        (
            2,
            Lie::Flip { kind: Kind::Attempts, role: Role::Second, round: 7, to: 1, at: 5, bit: 0 },
            1,
            Abort::Tag,
        ),
        (
            2,
            Lie::Flip { kind: Kind::Attempts, role: Role::Second, round: 6, to: 1, at: 2, bit: 4 },
            1,
            Abort::Tag,
        ),
        (
            1,
            Lie::Flip { kind: Kind::Nonces, role: Role::First, round: 6, to: 2, at: 0, bit: 1 },
            2,
            Abort::Tag,
        ),
        (
            0,
            Lie::Flip { kind: Kind::Attempts, role: Role::Dealer, round: 5, to: 2, at: 3, bit: 7 },
            2,
            Abort::Proof,
        ),
    ] {
        check(&want, refused_by(party, lie, b"tags"), honest, reason);
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_refuses_from_a_round_on_is_outlasted() {
    let want = honest(b"mute");
    let lie = Lie::Mute { kind: Kind::Attempts, role: Role::First, round: 5 };
    check(&want, refused_by(1, lie, b"mute"), 1, Abort::Order);
}

/// A request from a cheating coordinator to party p, and the party's answer.
fn ask(world: &mut World, p: usize, session: Session, given: Vec<Given>) -> Result<Vec<u8>, Abort> {
    let approved = session.message.clone();
    world.parties[p].answer_on(&Request::Start(session, given).encode(&STAMP), &approved)
}

fn session(kind: Kind, roles: [usize; 3], items: Vec<(u32, u32)>) -> Session {
    Session { kind, plan: 1, roles, message: formatted(b"", b"rules").unwrap(), items }
}

#[test]
fn one_party_in_two_roles_is_refused() {
    // Move 6: a party that is dealer and evaluator at once would read the top bits of the hidden index.
    let mut world = World::generate(Seeds::Run(8));
    assert_eq!(ask(&mut world, 0, session(Kind::Nonces, [0, 0, 1], vec![(0, 0)]), vec![]), Err(Abort::Order));
    assert!(ask(&mut world, 0, session(Kind::Nonces, [0, 1, 2], vec![(0, 0)]), vec![]).is_ok());
}

/// The answer of party p to the start of a session for attempts, given facts under its own true cookies.
fn start_on(world: &mut World, p: usize, items: Vec<(u32, u32)>, facts: Vec<Fact>) -> Result<(), Abort> {
    let keys = Keys::decode(&world.stored[p]).unwrap();
    let s = session(Kind::Attempts, [0, 1, 2], items);
    let mu = nunatak_stateless::sign::mu(&keys.tr(), &s.message);
    let mut given = Vec::new();
    for fact in facts {
        let proof = Proof::Cookie(nunatak_stateless::link::cookie(&keys.cookie, &keys.kd, &mu, &fact));
        given.push(Given { fact, proof });
    }
    ask(world, p, s, given).map(|_| ())
}

/// A rounding of nonce nu. Its values do not matter to the start of a session.
fn g(nu: u32) -> Fact {
    Fact::Rounding(nu, vec![3; 1280])
}

#[test]
fn a_list_that_skips_an_attempt_needs_its_failure() {
    // Move 4: with no rule of order, two responses could open on one nonce, which gives a piece of the key. Every
    // given fact holds, so each refusal is for the fact that is missing, and each twin adds that fact alone.
    use Fact::Low;
    let mut world = World::generate(Seeds::Run(8));
    for e in [1, 2] {
        let mut start = |items, facts| start_on(&mut world, e, items, facts);
        assert_eq!(start(vec![(0, 1)], vec![g(0)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 1)], vec![g(0), Low(0, 0)]), Ok(()));
        // Each attempt below the list, the first and the last too, and of this nonce.
        assert_eq!(start(vec![(0, 2)], vec![g(0), Low(0, 1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 2)], vec![g(0), Low(0, 0)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 2)], vec![g(0), Low(0, 0), Low(1, 1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 2)], vec![g(0), Low(0, 0), Low(0, 1)]), Ok(()));
        // The rule holds for each listed nonce.
        assert_eq!(start(vec![(0, 0), (1, 1)], vec![g(0), g(1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 0), (1, 1)], vec![g(0), g(1), Low(1, 0)]), Ok(()));
        assert_eq!(start(vec![(0, 1), (1, 0)], vec![g(0), g(1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 1), (1, 0)], vec![g(0), g(1), Low(0, 0)]), Ok(()));
    }
}

#[test]
fn a_list_that_skips_a_nonce_needs_its_failure() {
    // Move 4: a skipped nonce would give a second signature of the message.
    use Fact::High;
    let mut world = World::generate(Seeds::Run(8));
    for e in [1, 2] {
        let mut start = |items, facts| start_on(&mut world, e, items, facts);
        assert_eq!(start(vec![(1, 0)], vec![g(1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(1, 0)], vec![g(1), High(0)]), Ok(()));
        // Each nonce below the least listed one, and each between listed ones.
        assert_eq!(start(vec![(2, 0)], vec![g(2), High(1)]), Err(Abort::Fact));
        assert_eq!(start(vec![(2, 0)], vec![g(2), High(0)]), Err(Abort::Fact));
        assert_eq!(start(vec![(2, 0)], vec![g(2), High(0), High(1)]), Ok(()));
        assert_eq!(start(vec![(0, 0), (2, 0)], vec![g(0), g(2)]), Err(Abort::Fact));
        assert_eq!(start(vec![(0, 0), (2, 0)], vec![g(0), g(2), High(1)]), Ok(()));
    }
}

#[test]
fn a_list_needs_the_rounding_of_each_nonce_and_follows_the_rules() {
    let mut world = World::generate(Seeds::Run(8));
    assert_eq!(start_on(&mut world, 1, vec![(0, 0), (1, 0)], vec![g(0)]), Err(Abort::Fact));
    assert_eq!(start_on(&mut world, 1, vec![(0, 0), (1, 0)], vec![g(1)]), Err(Abort::Fact));
    assert_eq!(start_on(&mut world, 1, vec![(0, 0), (1, 0)], vec![g(0), g(1)]), Ok(()));
    // A gap inside an interval breaks the rules outright, whatever facts are given.
    let gap = start_on(&mut world, 1, vec![(0, 0), (0, 2)], vec![g(0), Fact::Low(0, 1)]);
    assert_eq!(gap, Err(Abort::Order));
    // The dealer opens nothing, and needs no fact.
    assert_eq!(start_on(&mut world, 0, vec![(1, 1)], vec![]), Ok(()));
}

#[test]
fn a_fact_counts_only_on_the_partys_own_cookie_or_two_true_macs() {
    // A session on nonce 0 alone needs just its rounding: with a true cookie or two true MACs E1 starts, and with a
    // false one it refuses.
    let mut world = World::generate(Seeds::Run(8));
    let keys = [0, 1, 2, 3].map(|i| nunatak_stateless::keys::Keys::decode(&world.stored[i]).unwrap());
    let s = session(Kind::Attempts, [0, 1, 2], vec![(0, 0), (0, 1)]);
    let mu = nunatak_stateless::sign::mu(&keys[1].tr(), &s.message);
    let fact = Fact::Rounding(0, vec![3; 1280]);
    let true_cookie = nunatak_stateless::link::cookie(&keys[1].cookie, &keys[1].kd, &mu, &fact);
    let from = |x: usize| nunatak_stateless::link::directed(&keys[x].pair[1], &keys[x].kd, &mu, x, 1, &fact);
    let given = |proof| vec![Given { fact: fact.clone(), proof }];
    assert!(ask(&mut world, 1, s.clone(), given(Proof::Cookie(true_cookie))).is_ok());
    assert!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(0), from(2)))).is_ok());
    let mut false_cookie = true_cookie;
    false_cookie[5] ^= 1;
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Cookie(false_cookie))), Err(Abort::Fact));
    // MACs from a party outside the session, or one false MAC, do not count.
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(0), from(3)))), Err(Abort::Fact));
    let mut bad = from(2);
    bad[0] ^= 1;
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(0), bad))), Err(Abort::Fact));
    // The same in the first place of the pair, and true MACs in each other's places.
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(3), from(2)))), Err(Abort::Fact));
    let mut bad = from(0);
    bad[31] ^= 1;
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(bad, from(2)))), Err(Abort::Fact));
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(2), from(0)))), Err(Abort::Fact));
    // The party's own MACs to the others, sent back to it, do not count: a MAC names its direction.
    let to = |x: usize| nunatak_stateless::link::directed(&keys[1].pair[x], &keys[1].kd, &mu, 1, x, &fact);
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(to(0), from(2)))), Err(Abort::Fact));
    assert_eq!(ask(&mut world, 1, s.clone(), given(Proof::Pair(from(0), to(2)))), Err(Abort::Fact));
    // A false fact beside the true one is refused too, not skipped, so that a request tests one guess at most.
    let mut both = given(Proof::Cookie(true_cookie));
    both.push(Given { fact: Fact::Low(0, 7), proof: Proof::Cookie([1; 32]) });
    assert_eq!(ask(&mut world, 1, s, both), Err(Abort::Fact));
}

#[test]
fn a_session_on_an_unapproved_message_is_refused() {
    let mut world = World::generate(Seeds::Run(8));
    let s = session(Kind::Nonces, [0, 1, 2], vec![(0, 0)]);
    let approved = s.message.clone();
    // Both requests that name a message, each beside its twin under the approval of that message.
    for request in [Request::Start(s.clone(), vec![]), Request::Replay(s, vec![], vec![])] {
        assert_eq!(world.parties[1].answer(&request.encode(&STAMP), b"", b"another"), Err(Abort::Unapproved));
        assert!(world.parties[1].answer_on(&request.encode(&STAMP), &approved).is_ok());
    }
}

#[test]
fn a_party_serves_only_the_bytes_that_it_forms_from_context_and_message() {
    let mut world = World::generate(Seeds::Run(8));
    let mut serves = |named: &[u8], ctx: &[u8], message: &[u8]| {
        let s = Session { message: named.to_vec(), ..session(Kind::Nonces, [0, 1, 2], vec![(0, 0)]) };
        world.parties[1].answer(&Request::Start(s, vec![]).encode(&STAMP), ctx, message).err()
    };
    let refused = Some(Abort::Unapproved);
    assert_eq!(serves(b"\0\x03ctxm", b"ctx", b"m"), None);
    // The author of a message picks neither the context nor the form of HashML-DSA, which starts with a byte 1.
    assert_eq!(serves(b"\0\x03ctxm", b"", b"\0\x03ctxm"), refused);
    assert_eq!(serves(b"\0\x03ctxm", b"ct", b"xm"), refused);
    assert_eq!(serves(b"\x01\x03ctxm", b"ctx", b"m"), refused);
    assert_eq!(serves(b"\x01\0m", b"", b"\x01\0m"), refused);
    // A context of 256 bytes has no form, also beside the bytes that a cut length or a cut context would give.
    assert_eq!(serves(&[&[0, 255][..], &[5; 256]].concat(), &[5; 255], &[5]), None);
    assert_eq!(serves(&[&[0, 0][..], &[5; 257]].concat(), &[5; 256], &[5]), refused);
    assert_eq!(serves(&[&[0, 255][..], &[5; 256]].concat(), &[5; 256], &[5]), refused);
}

#[cfg(feature = "cheat")]
#[test]
fn a_short_or_long_first_deal_is_refused_and_outlasted() {
    let want = honest(b"first deal");
    let long = Lie::Append { kind: Kind::Nonces, role: Role::Dealer, round: 0, to: 2, with: vec![0; 8] };
    check(&want, refused_by(0, long, b"first deal"), 2, Abort::Malformed);
    let short = Lie::Replace { kind: Kind::Nonces, role: Role::Dealer, round: 0, to: 2, with: vec![0; 8] };
    check(&want, refused_by(0, short, b"first deal"), 2, Abort::Malformed);
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_never_ends_its_session_is_outlasted() {
    let want = honest(b"linger");
    let (sig, failed) = with_lie(0, Lie::Linger, b"linger");
    assert_eq!(sig, want);
    assert!(failed >= 1);
}

#[cfg(feature = "cheat")]
#[test]
fn facts_of_a_session_that_fails_late_are_kept() {
    // E2 (party 2) refuses a passing nonce falsely, so E1 stops in step 9. The failures that E1 found in step 7 went
    // out with its reply then, so E1 holds its own cookie on every failure that E2 reported. With eight attempts a
    // session failures come before the pass on most messages; the test takes messages until one has some.
    let mut lows = 0;
    for i in 0..6 {
        let mut world = World::generate(Seeds::Run(7));
        world.parties[2].cheat(Lie::FalseRefusal);
        let message = format!("late {i}");
        let approved = formatted(b"", message.as_bytes()).unwrap();
        let mut c = common::coordinator(&world.pk, world.kd, &approved, 1, 1, 0, 8, vec![[0, 1, 2]])
            .unwrap()
            .with_passes(1);
        let mut meter = Meter::new(4);
        assert!(world.drive(&mut meter, &mut c, b"", message.as_bytes()).is_err());
        assert!(c.refusals().contains(&(1, Abort::Claim)));
        let (one, two) = (c.cookies_of(1), c.cookies_of(2));
        for f in &two {
            if let Fact::Low(_, _) = f {
                lows += 1;
                assert!(one.contains(f), "{f:?}");
            }
        }
        if lows > 0 {
            break;
        }
    }
    assert!(lows > 0);
}

#[test]
fn a_triple_that_reaches_its_cap_of_sessions_fails_and_the_next_one_goes_on() {
    // One session a triple, and the triple [0, 1, 2] twice: the first time it rounds a nonce and reaches its cap;
    // the coordinator goes on to the second, which lists attempts. It ends Signed or Failed, never stuck Going.
    let mut world = World::generate(Seeds::Run(7));
    let approved = formatted(b"", b"caps").unwrap();
    let s = CALM;
    let c = common::coordinator(
        &world.pk,
        world.kd,
        &approved,
        s.plan,
        s.nonces,
        s.spare,
        s.attempts,
        vec![[0, 1, 2], [0, 1, 2]],
    )
    .unwrap();
    let mut c = c.with_sessions(1).with_passes(1);
    let mut meter = Meter::new(4);
    let _ = world.drive(&mut meter, &mut c, b"", b"caps");
    assert_ne!(*c.status(), nunatak_stateless::coordinator::Status::Going);
    assert_eq!(c.counts().sessions, 2);
    assert_eq!(c.counts().nonce_sessions, 1);
    assert!(c.counts().failed_triples >= 1);
}

#[cfg(feature = "cheat")]
#[test]
fn a_release_that_names_another_attempt_is_refused() {
    let want = honest(b"attempt");
    // E2 changes the attempt named in its decision (byte 1 of step 8, round 9), under a valid link.
    let lie = Lie::Flip { kind: Kind::Attempts, role: Role::Second, round: 9, to: 1, at: 1, bit: 3 };
    check(&want, refused_by(2, lie, b"attempt"), 1, Abort::Claim);
}

#[cfg(feature = "cheat")]
#[test]
fn a_release_out_of_order_is_refused_and_outlasted() {
    // With four nonces live and one attempt each, E2 releases a later nonce while a lower one is still open, or a
    // second one after the first: either would give another signature for the message. It happens on most messages;
    // the test takes the first on which it does.
    let schedule = common::Schedule { plan: 1, nonces: 4, spare: 0, attempts: 1 };
    let mut meter = Meter::new(4);
    let mut seen = false;
    for i in 0..8 {
        let message = format!("order {i}");
        let mut world = World::generate(Seeds::Run(7));
        let (want, _) = world.sign(&mut meter, b"", message.as_bytes(), schedule, &four_triples()).unwrap();
        let mut world = World::generate(Seeds::Run(7));
        world.parties[2].cheat(Lie::EagerRelease);
        let (sig, _) = world.sign(&mut meter, b"", message.as_bytes(), schedule, &four_triples()).unwrap();
        assert_eq!(sig, want);
        if world.refusals.contains(&(1, Abort::Claim)) {
            seen = true;
            break;
        }
    }
    assert!(seen);
}

#[cfg(feature = "cheat")]
#[test]
fn replies_padded_with_reports_are_refused_and_outlasted() {
    let want = honest(b"padded");
    check(&want, refused_by(2, Lie::PadReports, b"padded"), 2, Abort::Malformed);
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_whose_replies_name_another_request_is_timed_out_and_outlasted() {
    // Its replies are dropped and its requests stay open; the caller's timer reports it as silent.
    let want = honest(b"other request");
    let (sig, failed, refusals) = refused_by(2, Lie::NameOther, b"other request");
    assert_eq!(sig, want);
    assert!(failed >= 1);
    // Only the timer reports it, and only it: no honest party is listed, and no other reason appears.
    assert!(!refusals.is_empty());
    for r in &refusals {
        assert_eq!(*r, (2, Abort::Link));
    }
}
