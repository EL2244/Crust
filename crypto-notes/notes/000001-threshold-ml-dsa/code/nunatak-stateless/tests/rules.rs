//! The coordinator's tests of inputs and replies. It holds no key of a party and reads no message between parties,
//! so most tests play the three parties by the table of replies alone, with facts that the test chooses, and change
//! one reply. The last tests run real parties.
mod common;

use common::{Approves, CALM, FAILS, SIGNS, STAMP, World, four_triples};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::adder::plan_of;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::keys::{Keys, generate, import};
use nunatak_stateless::link::{
    Delivery, ENCRYPTED_CAP, Fact, Kind, MESSAGE_CAP, REPORTS_CAP, ROUNDS_CAP, Reply, Reported, Request,
    SESSION_CAP, Session, Stop, answers, cookie, formatted, put_string,
};
use nunatak_stateless::party::Party;
use nunatak_stateless::reference::{rounding_in_clear, sign_in_clear};

const D: usize = 0;
const E1: usize = 1;
const E2: usize = 2;

fn message() -> Vec<u8> {
    formatted(b"", b"rules").unwrap()
}

fn report(fact: Fact) -> Reported {
    Reported { fact, cookie: [1; 32], directed: [[2; 32]; 4] }
}

fn rounding(nu: u32, value: u8) -> Fact {
    Fact::Rounding(nu, vec![value; 1280])
}

/// A coordinator on the one triple [0, 1, 2], so that places and parties agree, with the roundings of the first
/// nonces filed for both evaluators.
fn coordinator(world: &World, plan: u8, live: usize, attempts: usize, rounded: u32) -> Coordinator {
    let order = vec![[0, 1, 2]];
    let mut c = common::coordinator(&world.pk, world.kd, &message(), plan, live, 0, attempts, order).unwrap();
    for nu in 0..rounded {
        c.file_cookie(E1, rounding(nu, 0), [1; 32]);
        c.file_cookie(E2, rounding(nu, 0), [1; 32]);
    }
    c
}

/// The reply r of place m by the table of replies, with no message. In a session for attempts both evaluators find
/// the facts found: E1 reports failed attempts in step 7 and failed nonces in step 9, and E2 all in step 8.
fn by_the_table(s: &Session, m: usize, r: usize, found: &[Fact]) -> Reply {
    let e = plan_of(s.adder_plan().unwrap()).exchanges();
    let mut reply = Reply::default();
    if s.kind == Kind::Nonces {
        reply.done = r == if m == D { e + 2 } else { e + 4 };
        if m != D && reply.done {
            reply.report = s.items.iter().map(|x| report(rounding(x.0, 0))).collect();
        }
        return reply;
    }
    reply.done = r == [e + 2, e + 7, e + 6][m];
    for f in found {
        let low = matches!(f, Fact::Low(..));
        if (m == E1 && r == if low { e + 5 } else { e + 7 }) || (m == E2 && r == e + 6) {
            reply.report.push(report(f.clone()));
        }
    }
    reply
}

/// Plays one session by the table, with a change to each reply (place, reply number less E, the reply), and gives
/// its kind. It stops when the session ends or its triple fails.
fn play(
    world: &World,
    c: &mut Coordinator,
    found: &[Fact],
    mut change: impl FnMut(usize, isize, &mut Reply) -> Option<Abort>,
) -> Kind {
    let failed = c.counts().failed_triples;
    let mut session = None;
    let mut done = [false; 3];
    for r in 0..40 {
        for (m, bytes) in c.requests() {
            if let Request::Start(s, _) = Request::decode(&bytes).unwrap() {
                assert_eq!(r, 0);
                session = Some(s);
            }
            let s = session.as_ref().unwrap();
            let e = plan_of(s.adder_plan().unwrap()).exchanges();
            let mut reply = by_the_table(s, m, r, found);
            reply.answers = answers(&world.kd, &bytes);
            let refusal = change(m, r as isize - e as isize, &mut reply);
            done[m] = reply.done;
            c.take(m, &bytes, refusal.map_or(Ok(reply.encode()), Err));
            if c.counts().failed_triples > failed || *c.status() != Status::Going || done == [true; 3] {
                return s.kind;
            }
        }
    }
    panic!("the session has not ended after 40 rounds")
}

fn no_change(_: usize, _: isize, _: &mut Reply) -> Option<Abort> {
    None
}

/// The failed triples and refusals after one session for attempts on (0, 0) and (0, 1), which both fail, with a
/// change to reply E + at of place m.
fn attempts_with(world: &World, m: usize, at: isize, change: fn(&mut Reply)) -> (usize, Vec<(usize, Abort)>) {
    let mut c = coordinator(world, 1, 1, 2, 1);
    let kind = play(world, &mut c, &[Fact::Low(0, 0), Fact::Low(0, 1)], |place, r, reply| {
        if place == m && r == at {
            change(reply);
        }
        None
    });
    assert_eq!(kind, Kind::Attempts);
    (c.counts().failed_triples, c.refusals().to_vec())
}

/// The same after one session for nonces 0 and 1.
fn nonces_with(world: &World, m: usize, at: isize, change: fn(&mut Reply)) -> (usize, Vec<(usize, Abort)>) {
    let mut c = coordinator(world, 1, 2, 2, 0);
    let kind = play(world, &mut c, &[], |place, r, reply| {
        if place == m && r == at {
            change(reply);
        }
        None
    });
    assert_eq!(kind, Kind::Nonces);
    (c.counts().failed_triples, c.refusals().to_vec())
}

#[test]
fn a_message_or_plan_that_no_party_serves_is_refused_at_once() {
    let mut world = World::generate(Seeds::Run(40));
    let new =
        |m: &[u8], plan| common::coordinator(&world.pk, world.kd, m, plan, 1, 0, 2, four_triples()).err();
    assert_eq!(new(&vec![0; MESSAGE_CAP + 1], 1), Some(Abort::Order));
    assert_eq!(new(&message(), 2), Some(Abort::Order));
    let made = |ctx: &[u8], m: &[u8], fresh: [u8; 32]| {
        Coordinator::new(&world.pk, world.kd, ctx, m, &fresh, 1, 1, 0, 2, four_triples()).err()
    };
    assert_eq!((made(&[1; 255], b"m", [1; 32]), made(&[1; 256], b"m", [1; 32])), (None, Some(Abort::Order)));
    let beside = |n: usize| made(&[1; 9], &vec![1; n], [1; 32]);
    assert_eq!((beside(MESSAGE_CAP - 11), beside(MESSAGE_CAP - 10)), (None, Some(Abort::Order)));
    for at in [None, Some(0), Some(31)] {
        let fresh = core::array::from_fn(|i| (at == Some(i)) as u8);
        assert_eq!(made(b"", b"m", fresh), at.is_none().then_some(Abort::Order));
    }
    // The twins: both plans are taken, and so is the longest message, on which the parties start.
    assert_eq!((new(&message(), 0), new(&message(), 1)), (None, None));
    let longest = vec![0; MESSAGE_CAP];
    let mut c = common::coordinator(&world.pk, world.kd, &longest, 1, 1, 0, 2, four_triples()).unwrap();
    for (party, bytes) in c.requests() {
        assert!(world.parties[party].answer_on(&bytes, &longest).is_ok());
    }
}

#[test]
fn the_coordinator_keeps_the_last_64_refusals() {
    let world = World::generate(Seeds::Run(40));
    let mut c = coordinator(&world, 1, 1, 2, 0);
    let reasons = [Abort::Unapproved, Abort::Link, Abort::Order, Abort::Key, Abort::Proof];
    for turn in 0..100 {
        let (party, bytes) = c.requests()[turn % 3].clone();
        c.take(party, &bytes, Err(reasons[turn % 5]));
        assert_eq!(c.refusals().len(), 64.min(turn + 1));
    }
    // Turns 36 to 99 are kept, in order.
    for turn in 36..100 {
        assert_eq!(c.refusals()[turn - 36], (turn % 3, reasons[turn % 5]));
    }
}

#[test]
fn replies_by_the_table_fail_no_triple() {
    let world = World::generate(Seeds::Run(40));
    for plan in [0, 1] {
        let mut c = coordinator(&world, plan, 1, 2, 0);
        assert_eq!(play(&world, &mut c, &[], no_change), Kind::Nonces);
        assert_eq!(play(&world, &mut c, &[Fact::Low(0, 0), Fact::Low(0, 1)], no_change), Kind::Attempts);
        assert_eq!(play(&world, &mut c, &[Fact::Low(0, 2), Fact::High(0)], no_change), Kind::Attempts);
        assert_eq!(play(&world, &mut c, &[], no_change), Kind::Nonces);
        assert_eq!((c.counts().failed_triples, c.counts().sessions), (0, 4), "plan {plan}");
    }
    assert_eq!(attempts_with(&world, E1, 5, |_| ()), (0, vec![]));
    assert_eq!(nonces_with(&world, E1, 4, |_| ()), (0, vec![]));
}

#[test]
fn a_report_in_a_reply_that_holds_none_is_refused() {
    let world = World::generate(Seeds::Run(40));
    // Each fact is on a listed item, and new in its session.
    let high = |r: &mut Reply| r.report.push(report(Fact::High(0)));
    for (m, at) in [(D, 0), (D, 2), (E1, 4), (E1, 6), (E2, 5), (E2, 1)] {
        assert_eq!(attempts_with(&world, m, at, high), (1, vec![(m, Abort::Malformed)]), "{m} {at}");
    }
    let round = |r: &mut Reply| r.report.push(report(rounding(0, 0)));
    for (m, at) in [(D, 2), (E1, 3), (E2, 3)] {
        assert_eq!(nonces_with(&world, m, at, round), (1, vec![(m, Abort::Malformed)]), "{m} {at}");
    }
}

#[test]
fn a_report_on_an_item_that_is_not_listed_or_of_another_kind_is_refused() {
    let world = World::generate(Seeds::Run(40));
    let refused = |m| (1, vec![(m, Abort::Malformed)]);
    // One fact takes the place of a true one, in the reply that holds it.
    assert_eq!(attempts_with(&world, E1, 5, |r| r.report[1] = report(Fact::Low(0, 2))), refused(E1));
    assert_eq!(attempts_with(&world, E2, 6, |r| r.report[1] = report(Fact::Low(1, 1))), refused(E2));
    assert_eq!(attempts_with(&world, E2, 6, |r| r.report[1] = report(Fact::High(1))), refused(E2));
    assert_eq!(attempts_with(&world, E1, 5, |r| r.report[1] = report(rounding(0, 1))), refused(E1));
    assert_eq!(nonces_with(&world, E1, 4, |r| r.report[1] = report(rounding(1000, 0))), refused(E1));
    assert_eq!(nonces_with(&world, E2, 4, |r| r.report[1] = report(Fact::Low(1, 0))), refused(E2));
    assert_eq!(nonces_with(&world, E2, 4, |r| r.report[1] = report(Fact::High(1))), refused(E2));
}

#[test]
fn a_second_report_on_one_item_of_a_session_is_refused() {
    let world = World::generate(Seeds::Run(40));
    let refused = |m| (1, vec![(m, Abort::Malformed)]);
    // In one reply, in two replies of the session, and as a second value of one rounding.
    assert_eq!(attempts_with(&world, E2, 6, |r| r.report[1] = report(Fact::Low(0, 0))), refused(E2));
    assert_eq!(attempts_with(&world, E1, 7, |r| r.report.push(report(Fact::Low(0, 1)))), refused(E1));
    assert_eq!(nonces_with(&world, E1, 4, |r| r.report[1] = report(rounding(0, 1))), refused(E1));
    // A refused reply leaves nothing in the jars.
    let mut c = coordinator(&world, 1, 2, 2, 0);
    play(&world, &mut c, &[], |m, _, r| {
        if m == E1 && r.done {
            r.report[1] = report(rounding(0, 1));
        }
        None
    });
    assert!(c.cookies_of(E1).is_empty());
}

#[test]
fn a_party_must_finish_in_its_last_reply_and_in_no_other() {
    let world = World::generate(Seeds::Run(40));
    let refused = |m| (1, vec![(m, Abort::Order)]);
    for (m, last) in [(D, 2), (E1, 7), (E2, 6)] {
        assert_eq!(attempts_with(&world, m, last, |r| r.done = false), refused(m), "{m} late");
        assert_eq!(attempts_with(&world, m, last - 1, |r| r.done = true), refused(m), "{m} early");
    }
    for (m, last) in [(D, 2), (E1, 4), (E2, 4)] {
        assert_eq!(nonces_with(&world, m, last, |r| r.done = false), refused(m), "{m} late");
        assert_eq!(nonces_with(&world, m, last - 1, |r| r.done = true), refused(m), "{m} early");
    }
}

#[test]
fn a_message_to_the_sender_itself_is_refused() {
    let world = World::generate(Seeds::Run(40));
    let to_e1 = |r: &mut Reply| r.out[E1] = Some(vec![0; 40]);
    assert_eq!(attempts_with(&world, E1, 1, to_e1), (1, vec![(E1, Abort::Malformed)]));
    assert_eq!(attempts_with(&world, E2, 1, to_e1), (0, vec![]));
}

#[test]
fn evaluators_that_report_unlike_facts_fail_their_triple() {
    let world = World::generate(Seeds::Run(40));
    // Each session adds a fact that counts for both, so the rule of progress alone would let it pass.
    let drop_last = |r: &mut Reply| {
        r.report.pop();
    };
    assert_eq!(attempts_with(&world, E1, 5, drop_last), (1, vec![]));
    assert_eq!(nonces_with(&world, E1, 4, drop_last), (1, vec![]));
    assert_eq!(nonces_with(&world, E2, 4, drop_last), (1, vec![]));
    assert_eq!(nonces_with(&world, E1, 4, |r| r.report[1] = report(rounding(1, 5))), (1, vec![]));
    assert_eq!(attempts_with(&world, E1, 7, |r| r.report.push(report(Fact::High(0)))), (1, vec![]));
}

#[test]
fn a_session_that_adds_no_fact_fails_its_triple() {
    // Both evaluators report nothing, so their facts agree and show no release.
    let world = World::generate(Seeds::Run(40));
    let mut c = coordinator(&world, 1, 2, 2, 0);
    play(&world, &mut c, &[], |_, _, r| {
        r.report.clear();
        None
    });
    assert_eq!((c.counts().failed_triples, c.refusals().len()), (1, 0));
}

#[test]
fn a_session_whose_facts_show_a_release_owes_the_signature() {
    let world = World::generate(Seeds::Run(40));
    let (low, high) = (Fact::Low, Fact::High);
    // Attempts 0 and 1 of nonces 0 and 1 are listed, and no signature comes.
    for (found, owed) in [
        // Attempt (0, 1) passed and nonce 0 did not fail.
        (vec![low(0, 0), low(1, 0), low(1, 1)], true),
        // Nonce 0 failed, so the pass on nonce 1 was released.
        (vec![high(0), low(1, 0)], true),
        // Nonce 0 is open, so the pass on nonce 1 waits.
        (vec![low(0, 0), low(0, 1), low(1, 0)], false),
        // Nonce 0 failed, and nonce 1 has no pass, or failed too.
        (vec![high(0), low(1, 0), low(1, 1)], false),
        (vec![high(0), high(1)], false),
    ] {
        let mut c = coordinator(&world, 1, 2, 2, 2);
        assert_eq!(play(&world, &mut c, &found, no_change), Kind::Attempts);
        assert_eq!((c.counts().failed_triples, c.refusals().len()), (owed as usize, 0), "{found:?}");
    }
}

#[test]
fn a_signature_is_tested_as_it_arrives() {
    let world = World::generate(Seeds::Run(40));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let (signature, _, _) = sign_in_clear(&keys, &message()).unwrap();
    let found = [Fact::Low(0, 0), Fact::Low(0, 1)];
    // A valid one ends the signing: beside a report that is refused, and before a later role of its round refuses.
    for (at, spoil) in [(7, false), (7, true), (5, false)] {
        let mut c = coordinator(&world, 1, 1, 2, 1);
        play(&world, &mut c, &found, |m, r, reply| {
            if m == E1 && r == at {
                reply.signature = Some(signature.clone());
                if spoil {
                    reply.report.push(report(Fact::High(9)));
                }
            }
            (m == E2 && r == at).then_some(Abort::Link)
        });
        assert_eq!(*c.status(), Status::Signed(signature.clone()), "{at} {spoil}");
        assert_eq!((c.counts().failed_triples, c.signer()), (0, Some([0, 1, 2])));
    }
    // One that does not verify fails the triple, from any role, though the session adds facts.
    let junk = |r: &mut Reply| r.signature = Some(vec![0; 3309]);
    for (m, at) in [(E1, 7), (E2, 6), (D, 0)] {
        assert_eq!(attempts_with(&world, m, at, junk), (1, vec![(m, Abort::Verify)]));
    }
}

#[test]
fn reports_are_kept_when_another_party_refuses_in_their_round() {
    let world = World::generate(Seeds::Run(40));
    let mut c = coordinator(&world, 1, 1, 2, 1);
    let found = [Fact::Low(0, 0), Fact::Low(0, 1)];
    play(&world, &mut c, &found, |m, r, _| (m == E2 && r == 5).then_some(Abort::Link));
    assert_eq!(c.refusals(), &[(E2, Abort::Link)][..]);
    assert!(c.cookies_of(E1).contains(&found[0]) && c.cookies_of(E1).contains(&found[1]));
}

#[test]
fn an_empty_mac_is_not_filed() {
    // Both evaluators lack the pair key of the fourth party in the first case, and hold it in the second.
    let world = World::generate(Seeds::Run(40));
    let found = [Fact::Low(0, 0), Fact::Low(0, 1)];
    for (mac, filed) in [([0; 32], false), ([2; 32], true)] {
        let mut c = coordinator(&world, 1, 1, 2, 1);
        play(&world, &mut c, &found, |_, _, reply| {
            reply.report.iter_mut().for_each(|r| r.directed[3] = mac);
            None
        });
        assert_eq!(c.facts_of(3).contains(&found[0]), filed);
        assert!(c.facts_of(D).contains(&found[0]));
    }
}

#[test]
fn a_party_that_refuses_its_facts_is_not_given_them_again() {
    let world = World::generate(Seeds::Run(40));
    for (reason, next) in [(Abort::Fact, Kind::Nonces), (Abort::Link, Kind::Attempts)] {
        // On its cookie: E1 loses it, E2 keeps its own, and the nonce is rounded again.
        let mut c = coordinator(&world, 1, 1, 2, 1);
        let kind = play(&world, &mut c, &[], |m, _, _| (m == E1).then_some(reason));
        assert_eq!(kind, Kind::Attempts);
        assert_eq!(c.cookies_of(E1).is_empty(), reason == Abort::Fact);
        assert_eq!(c.cookies_of(E2).len(), 1);
        assert_eq!(play(&world, &mut c, &[], |_, _, _| Some(Abort::Link)), next);
    }
}

#[test]
fn a_nonce_whose_failure_is_dropped_is_listed_again_at_its_last_attempt() {
    // Every attempt of nonce 0 failed. A session on nonce 1 gives E1 the failure of nonce 0, which it refuses.
    let world = World::generate(Seeds::Run(40));
    let mut c = coordinator(&world, 1, 1, 2, 2);
    for e in [E1, E2] {
        c.file_cookie(e, Fact::High(0), [1; 32]);
        for a in 0..1024 {
            c.file_cookie(e, Fact::Low(0, a), [1; 32]);
        }
    }
    play(&world, &mut c, &[], |m, _, _| (m == E1).then_some(Abort::Fact));
    match Request::decode(&c.requests()[0].1).unwrap() {
        Request::Start(s, _) => assert_eq!((s.kind, s.items), (Kind::Attempts, vec![(0, 1023)])),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_pair_of_macs_that_a_party_refuses_is_not_given_again() {
    let world = World::generate(Seeds::Run(40));
    for (reason, next) in [(Abort::Fact, 0u8), (Abort::Link, 1)] {
        // Parties 1 and 2 round nonce 0 in the first triple. In the second, party 0 is E1 and is given their pair.
        let order = vec![[0, 1, 2], [1, 0, 2]];
        let mut c = common::coordinator(&world.pk, world.kd, &message(), 1, 1, 0, 2, order).unwrap();
        assert_eq!(play(&world, &mut c, &[], no_change), Kind::Nonces);
        let mut kinds = Vec::new();
        for turn in 0..4 {
            let requests = c.requests();
            // The kind of the session follows the stamp, the request's own kind and the length of the session's string.
            kinds.push(requests[0].1[37]);
            let (party, bytes) = &requests[1];
            c.take(*party, bytes, Err(if turn == 1 { reason } else { Abort::Link }));
        }
        assert_eq!(kinds, vec![1, 1, 1, next], "{reason:?}");
    }
}

#[test]
fn requests_and_replies_past_their_caps_are_refused() {
    let s =
        Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message: message(), items: vec![(0, 0)] };
    let delivery = |n: usize| Delivery { inbox: [Some(vec![0; n]), None, None], slots: [None; 6] };
    for place in 0..3 {
        let next = |n: usize| {
            let mut d = Delivery { inbox: [None, None, None], slots: [None; 6] };
            d.inbox[place] = Some(vec![0; n]);
            Request::decode(&Request::Next([0; 64], d).encode(&STAMP)).err()
        };
        assert_eq!((next(ENCRYPTED_CAP), next(ENCRYPTED_CAP + 1)), (None, Some(Abort::Malformed)));
    }
    assert_eq!(ENCRYPTED_CAP, 1 << 19);
    let replay = |n: usize| {
        Request::decode(&Request::Replay(s.clone(), vec![], vec![delivery(40); n]).encode(&STAMP)).err()
    };
    assert_eq!((replay(12), replay(13)), (None, Some(Abort::Malformed)));
    let reports = |n: usize| {
        Reply::decode(&Reply { report: vec![report(Fact::High(0)); n], ..Reply::default() }.encode()).err()
    };
    assert_eq!((reports(68), reports(69)), (None, Some(Abort::Malformed)));
    assert_eq!((ROUNDS_CAP, REPORTS_CAP), (12, 68));
    // The longest session fits its string.
    let items = (0..64).map(|i| (i / 16, i % 16)).collect();
    let longest = Session { kind: Kind::Attempts, message: vec![0; MESSAGE_CAP], items, ..s };
    assert_eq!(longest.encode().len(), 66_061);
    assert!(longest.encode().len() <= SESSION_CAP);
    let mut start = vec![0; STAMP.len() + 1];
    put_string(&mut start, &longest.encode());
    start.extend_from_slice(&[0; 4]);
    assert!(Request::decode(&start).is_ok());
}

#[test]
fn the_first_deal_on_64_attempts_and_the_longest_replay_fit_their_caps() {
    let mut world = World::generate(Seeds::Run(41));
    let items: Vec<(u32, u32)> = (0..64).map(|i| (i / 16, i % 16)).collect();
    for plan in [0, 1] {
        let s = Session {
            kind: Kind::Attempts,
            plan,
            roles: [0, 1, 2],
            message: message(),
            items: items.clone(),
        };
        let reply =
            world.parties[0].answer_on(&Request::Start(s, vec![]).encode(&STAMP), &message()).unwrap();
        assert_eq!(Reply::decode(&reply).unwrap().out[E2].as_ref().unwrap().len(), 491_552);
    }
    // On plan 0, E1 loses its cache before its last reply, and is sent all twelve deliveries of a session for attempts.
    let mut c = common::coordinator(&world.pk, world.kd, &message(), 0, 1, 0, 1, vec![[0, 1, 2]]).unwrap();
    let mut most = 0;
    while c.counts().sessions < 3 && *c.status() == Status::Going {
        for (party, bytes) in c.requests() {
            if let Request::Replay(_, _, ds) = Request::decode(&bytes).unwrap() {
                most = most.max(ds.len());
            }
            // The session for nonces takes 11 rounds.
            if party == E1 && c.counts().sessions == 2 && c.counts().rounds == 11 + 12 {
                world.parties[party].forget();
            }
            let reply = world.parties[party].answer_on(&bytes, &message());
            c.take(party, &bytes, reply);
        }
    }
    assert_eq!((most, c.counts().failed_triples), (12, 0));
}

#[test]
fn a_refusal_has_a_form_of_65_bytes() {
    for code in 0..=255u8 {
        let mut bytes = vec![code];
        bytes.extend_from_slice(&[9; 64]);
        match Stop::decode(&bytes) {
            Ok(stop) => assert_eq!((code <= 10, stop.encode(), stop.reason as u8), (true, bytes, code)),
            Err(e) => assert_eq!((code > 10, e), (true, Abort::Malformed)),
        }
    }
    let bytes = Stop { reason: Abort::Fact, answers: [4; 64] }.encode();
    assert_eq!(Stop::decode(&bytes), Ok(Stop { reason: Abort::Fact, answers: [4; 64] }));
    assert!(Stop::decode(&bytes[..64]).is_err());
    assert!(Stop::decode(&[&bytes[..], &[0]].concat()).is_err());
}

/// Runs real parties to the end of a signing, with a change to each reply of one party.
fn run(parties: &mut [Party], c: &mut Coordinator, m: &[u8], j: usize, mut change: impl FnMut(&mut Reply)) {
    for _ in 0..3000 {
        let requests = c.requests();
        if requests.is_empty() {
            return;
        }
        for (party, bytes) in requests {
            let mut reply = parties[party].answer_on(&bytes, m);
            if party == j
                && let Ok(x) = &reply
            {
                let mut y = Reply::decode(x).unwrap();
                change(&mut y);
                reply = Ok(y.encode());
            }
            c.take(party, &bytes, reply);
        }
    }
}

/// A formatted message on which attempt (0, 0) fails and (0, 1) signs, so the session that signs also adds a fact.
fn signs_beside_a_fact(world: &World) -> Vec<u8> {
    formatted(b"", &world.message_with("stretch", &[(0, 1, SIGNS), (0, 0, FAILS)])).unwrap()
}

#[test]
fn an_evaluator_that_holds_back_facts_or_the_signature_fails_its_triple_in_that_session() {
    let mut world = World::generate(Seeds::Run(42));
    let m = signs_beside_a_fact(&world);
    let new =
        |w: &World, order| common::coordinator(&w.pk, w.kd, &m, 1, 2, 0, 2, order).unwrap().with_passes(1);
    let mut honest = new(&world, vec![[0, 1, 2]]);
    run(&mut world.parties, &mut honest, &m, 4, |_| ());
    assert_eq!((honest.signer(), honest.counts().sessions), (Some([0, 1, 2]), 2));
    // Party 1, as E1, reports one fact a reply at most, or never hands in the signature.
    let mut drip = new(&world, vec![[0, 1, 2]]);
    run(&mut world.parties, &mut drip, &m, 1, |r| r.report.truncate(1));
    assert_eq!((drip.status(), drip.counts().sessions), (&Status::Failed, 1));
    let mut keep = new(&world, vec![[0, 1, 2]]);
    run(&mut world.parties, &mut keep, &m, 1, |r| r.signature = None);
    assert_eq!((keep.status(), keep.counts().sessions), (&Status::Failed, 2));
    // With all four triples it is outlasted.
    let mut all = new(&world, four_triples());
    run(&mut world.parties, &mut all, &m, 1, |r| r.signature = None);
    assert_eq!((all.status(), all.counts().failed_triples), (honest.status(), 1));
}

#[test]
fn a_second_evaluator_that_lingers_to_add_a_false_signature_is_outlasted() {
    let mut world = World::generate(Seeds::Run(42));
    let m = signs_beside_a_fact(&world);
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let want = Status::Signed(sign_in_clear(&keys, &m).unwrap().0);
    // Party 2, as E2, sends step 8 with no mark of its end, or with its mark and 3,309 zero bytes as a signature.
    for (junk, reason) in [(false, Abort::Order), (true, Abort::Verify)] {
        let mut c = common::coordinator(&world.pk, world.kd, &m, 1, 1, 0, 2, four_triples()).unwrap();
        run(&mut world.parties, &mut c, &m, 2, |r| {
            if r.done && r.out[E1].is_some() && r.out[E2].is_none() && !r.report.is_empty() {
                r.done = junk;
                r.signature = junk.then(|| vec![0; 3309]);
            }
        });
        assert_eq!(*c.status(), want);
        assert_eq!(c.refusals(), &[(2, reason)][..]);
    }
}

#[test]
fn a_dealer_refuses_a_seed_of_zeros() {
    let (mut sk, mut pk) = (vec![0; 4032], vec![0; 1952]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[8; 32], &mut pk, &mut sk));
    for at in [None, Some(0), Some(31)] {
        let seed = core::array::from_fn(|i| (at == Some(i)) as u8);
        let want = at.is_none().then_some(Abort::Key);
        assert_eq!((import(&sk, &seed).err(), generate(&seed).err()), (want, want));
    }
}

#[test]
fn reports_stored_under_an_earlier_dealing_do_not_stall_the_signing() {
    let mut sk = vec![0; 4032];
    let mut pk = vec![0; 1952];
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[8; 32], &mut pk, &mut sk));
    let (one, two) = (import(&sk, &[1; 32]).unwrap(), import(&sk, &[2; 32]).unwrap());
    let old = [0, 1, 2, 3].map(|i| Keys::decode(&one[i]).unwrap());
    let m = formatted(b"", b"resume").unwrap();
    let mu = nunatak_stateless::sign::mu(&old[0].tr(), &m);
    let g = Fact::Rounding(0, rounding_in_clear(&old, &m, 0).unwrap());
    let mut parties = [0, 1, 2, 3].map(|i| Party::decode(&two[i]).unwrap());
    let kd = parties[0].keys().kd;
    let mut c = common::coordinator(&pk, kd, &m, 1, 1, 0, 4, four_triples()).unwrap().with_passes(3);
    for p in 0..4 {
        c.file_cookie(p, g.clone(), cookie(&old[p].cookie, &old[p].kd, &mu, &g));
    }
    run(&mut parties, &mut c, &m, 4, |_| ());
    match c.status() {
        Status::Signed(sig) => harness::stock::assert_verifies(&pk, b"", b"resume", sig),
        other => panic!("{other:?} {:?}", c.refusals()),
    }
    assert!(!c.refusals().is_empty());
    for r in c.refusals() {
        assert_eq!(r.1, Abort::Fact);
    }
}

#[test]
fn honest_parties_sign_under_these_rules() {
    let mut world = World::generate(Seeds::Run(43));
    let mut meter = Meter::new(4);
    let (_, counts) = world.sign(&mut meter, b"", b"calm", CALM, &four_triples()).unwrap();
    assert_eq!(counts.failed_triples, 0);
    assert_eq!(counts.rounds, 8 * counts.nonce_sessions + 11 * (counts.sessions - counts.nonce_sessions));
}
