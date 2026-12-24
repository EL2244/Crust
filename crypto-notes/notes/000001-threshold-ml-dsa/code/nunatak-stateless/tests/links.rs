//! A party tests each delivery against what it sent and what is due: a slot that differs from its own message, a
//! message that is due and missing, a message that is not due, and a false MAC are each refused at once.
mod common;

use common::{Approves, CALM, STAMP, World, four_triples};
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Coordinator;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{
    Delivery, Reply, Request, decrypt, encrypt, formatted, next_view, slot_hash, stamp,
};
use nunatak_stateless::oracle::View;
use nunatak_stateless::sign;

/// A coordinator on the schedule with one nonce and two attempts a session.
fn calm(world: &World, approved: &[u8], order: Vec<[usize; 3]>) -> Coordinator {
    let s = CALM;
    common::coordinator(&world.pk, world.kd, approved, s.plan, s.nonces, s.spare, s.attempts, order).unwrap()
}

/// Runs the coordinator on the parties until the request of round 2 to party 1 (E1 of the first triple), which
/// carries the messages of the first exchange; changes that delivery; and gives party 1's answer to the whole
/// session so far with the change, so that no cached view stands in the way. The change is given the parties' keys
/// and the view under which the messages of that delivery are encrypted.
fn first_delivery(change: fn(&mut Delivery, &[Keys; 4], &View)) -> Result<Vec<u8>, Abort> {
    let mut world = World::generate(Seeds::Run(11));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let approved = formatted(b"", b"links").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    let mut start = None;
    let mut deliveries = Vec::new();
    loop {
        let requests = c.requests();
        assert!(!requests.is_empty());
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            if party == 1 {
                match Request::decode(&bytes).unwrap() {
                    Request::Start(session, given) => start = Some((session, given)),
                    Request::Next(_, d) => deliveries.push(d),
                    Request::Replay(..) => panic!("no replay is due"),
                }
                if deliveries.len() == 2 {
                    let (session, given) = start.take().unwrap();
                    let mu = sign::mu(&keys[1].tr(), &approved);
                    let v1 = next_view(&session.first_view(&world.kd, &mu), &deliveries[0].slots);
                    change(&mut deliveries[1], &keys, &v1);
                    let req = Request::Replay(session, given, deliveries);
                    world.parties[1].forget();
                    return world.parties[1].answer_on(&req.encode(&STAMP), &approved);
                }
            }
            let reply = world.parties[party].answer_on(&bytes, &approved);
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
}

fn no_change(_: &mut Delivery, _: &[Keys; 4], _: &View) {}

fn own_slot(d: &mut Delivery, _: &[Keys; 4], _: &View) {
    // E1's own slot toward E2 (place 3) names another ciphertext than the one it sent.
    d.slots[3] = Some([7; 64]);
}

fn their_slot(d: &mut Delivery, _: &[Keys; 4], _: &View) {
    // The slot of E2 to E1 (place 5) names another ciphertext than the one delivered.
    d.slots[5] = Some([9; 64]);
}

fn missing(d: &mut Delivery, _: &[Keys; 4], _: &View) {
    d.inbox[2] = None;
    d.slots[5] = None;
}

fn not_due(d: &mut Delivery, keys: &[Keys; 4], v: &View) {
    // D owes E1 nothing in the first exchange. Its message comes under their pair key with a valid MAC, and the slot
    // of D to E1 (place 0) names it, so that only the rule on what is due stands against it.
    let sent = encrypt(&keys[0].pair[1], v, 0, 1, &[5; 64]);
    assert!(decrypt(&keys[1].pair[0], v, 0, 1, &sent).is_ok());
    // The view is the one of this delivery: E2's true message opens under it.
    assert!(decrypt(&keys[1].pair[2], v, 2, 1, d.inbox[2].as_ref().unwrap()).is_ok());
    d.slots[0] = Some(slot_hash(&keys[1].kd, &sent));
    d.inbox[0] = Some(sent);
}

fn false_mac(d: &mut Delivery, keys: &[Keys; 4], _: &View) {
    if let Some(m) = &mut d.inbox[2] {
        let n = m.len();
        m[n - 1] ^= 1;
    }
    d.slots[5] = d.inbox[2].as_ref().map(|m| slot_hash(&keys[1].kd, m));
}

#[test]
fn the_honest_delivery_is_taken() {
    assert!(first_delivery(no_change).is_ok());
}

#[test]
fn a_slot_that_differs_from_the_partys_own_message_is_refused() {
    assert_eq!(first_delivery(own_slot), Err(Abort::Link));
}

#[test]
fn a_slot_that_differs_from_the_delivered_message_is_refused() {
    assert_eq!(first_delivery(their_slot), Err(Abort::Link));
}

#[test]
fn a_due_message_that_is_missing_is_refused() {
    assert_eq!(first_delivery(missing), Err(Abort::Link));
}

#[test]
fn a_message_that_is_not_due_is_refused() {
    assert_eq!(first_delivery(not_due), Err(Abort::Link));
}

#[test]
fn a_false_mac_is_refused() {
    assert_eq!(first_delivery(false_mac), Err(Abort::Link));
}

/// The start and the first two deliveries of party 1 (E1 of the first triple) in an honest run.
fn honest_start(world: &mut World) -> (Request, Vec<Delivery>) {
    let approved = formatted(b"", b"links").unwrap();
    let mut c = calm(world, &approved, four_triples());
    let mut start = None;
    let mut deliveries = Vec::new();
    loop {
        let requests = c.requests();
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            if party == 1 {
                match Request::decode(&bytes).unwrap() {
                    Request::Next(_, d) => deliveries.push(d),
                    other => start = Some(other),
                }
                if deliveries.len() == 2 {
                    return (start.unwrap(), deliveries);
                }
            }
            let reply = world.parties[party].answer_on(&bytes, &approved);
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
}

#[test]
fn a_next_round_under_another_approval_is_refused() {
    // A request for the next round names no message. Party 1 holds the session and the request names the right
    // view, but the caller now approves another message: the party takes no step, and keeps the session.
    let mut world = World::generate(Seeds::Run(13));
    let approved = formatted(b"", b"links").unwrap();
    let other = formatted(b"", b"other").unwrap();
    let (start, deliveries) = honest_start(&mut world);
    let v0 = match &start {
        Request::Start(s, _) => s.first_view(&world.kd, &sign::mu(&world.parties[1].keys().tr(), &approved)),
        _ => panic!("a start"),
    };
    let next = Request::Next(next_view(&v0, &deliveries[0].slots), deliveries[0].clone()).encode(&STAMP);
    world.parties[1].forget();
    assert!(world.parties[1].answer_on(&start.encode(&STAMP), &approved).is_ok());
    assert_eq!(world.parties[1].answer_on(&next, &other), Err(Abort::Cache));
    // The twin: the same request under the approval of the session's message.
    assert!(world.parties[1].answer_on(&next, &approved).is_ok());
}

#[test]
fn a_party_asked_again_on_a_changed_input_answers_under_fresh_masks() {
    let mut world = World::generate(Seeds::Run(13));
    let approved = formatted(b"", b"links").unwrap();
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let (start, deliveries) = honest_start(&mut world);
    let (session, given) = match start {
        Request::Start(s, g) => (s, g),
        _ => panic!("a start"),
    };
    let mu = sign::mu(&keys[1].tr(), &approved);
    let v1 = next_view(&session.first_view(&keys[1].kd, &mu), &deliveries[0].slots);
    // E2 (party 2), a cheater, sends E1 another message in the first exchange, with a valid MAC.
    let sent = deliveries[1].inbox[2].clone().unwrap();
    let mut plain = decrypt(&keys[2].pair[1], &v1, 2, 1, &sent).unwrap();
    plain[0] ^= 1;
    let mut changed = deliveries[1].clone();
    changed.inbox[2] = Some(encrypt(&keys[2].pair[1], &v1, 2, 1, &plain));
    changed.slots[5] = Some(slot_hash(&keys[1].kd, changed.inbox[2].as_ref().unwrap()));
    let mut answer = |ds: Vec<Delivery>| {
        world.parties[1].forget();
        let req = Request::Replay(session.clone(), given.clone(), ds);
        Reply::decode(&world.parties[1].answer_on(&req.encode(&STAMP), &approved).unwrap()).unwrap()
    };
    let first = answer(deliveries.clone());
    let again = answer(vec![deliveries[0].clone(), deliveries[1].clone()]);
    let rewound = answer(vec![deliveries[0].clone(), changed.clone()]);
    // The same input gives the same reply; a changed one gives E1's next openings under new masks.
    assert_eq!(first, again);
    let open = |r: &Reply, d: &Delivery| {
        decrypt(&keys[2].pair[1], &next_view(&v1, &d.slots), 1, 2, r.out[2].as_ref().unwrap()).unwrap()
    };
    let (a, b) = (open(&first, &deliveries[1]), open(&rewound, &changed));
    assert_eq!(a.len(), b.len());
    let mut differ = 0;
    for i in 0..a.len() {
        differ += (a[i] ^ b[i]).count_ones() as usize;
    }
    // Under fresh masks about half the bits differ; under the old masks only the bits that the change reaches would.
    assert!(4 * differ > 8 * a.len(), "{differ} of {} bits", 8 * a.len());
}

#[test]
fn a_stop_notice_verifies_under_each_pair_key_and_names_its_reason() {
    let world = World::generate(Seeds::Run(15));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let request = b"some request";
    let notice = world.parties[2].stop_notice(request, Abort::Proof);
    let other = world.parties[2].stop_notice(request, Abort::Tag);
    for x in [0usize, 1, 3] {
        // Party x recomputes the MAC under its pair key with party 2.
        let mut input = Vec::new();
        nunatak_stateless::code::fixed(&mut input, &keys[2].kd);
        nunatak_stateless::code::string(&mut input, request);
        let digest = nunatak_stateless::oracle::view(b"request", &input);
        let mut code = Vec::new();
        nunatak_stateless::code::fixed(&mut code, &digest);
        nunatak_stateless::code::number(&mut code, 2);
        nunatak_stateless::code::number(&mut code, Abort::Proof as u32);
        assert_eq!(notice[x], nunatak_stateless::oracle::mac(&keys[x].pair[2], b"stop", &code));
        assert_ne!(notice[x], other[x]);
    }
    assert_eq!(notice[2], [0; 32]);
}

#[test]
fn changed_halves_of_eta_under_a_valid_link_are_refused_by_the_dealers_mac() {
    // E2, a cheater, changes its halves of eta in the unmask round (round 6 with two exchanges), under a valid MAC of
    // the link: E1 refuses at once, by D's MAC on those halves, before it forms a rounding.
    let mut world = World::generate(Seeds::Run(16));
    let approved = formatted(b"", b"links").unwrap();
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let mut c = calm(&world, &approved, four_triples());
    let mut start = None;
    let mut deliveries: Vec<Delivery> = Vec::new();
    let (session, given) = loop {
        let requests = c.requests();
        let mut replies = Vec::new();
        let mut done = false;
        for (party, bytes) in requests {
            if party == 1 {
                match Request::decode(&bytes).unwrap() {
                    Request::Next(_, d) => deliveries.push(d),
                    Request::Start(s, g) => start = Some((s, g)),
                    _ => {}
                }
                done = deliveries.len() == 7;
            }
            let reply = world.parties[party].answer_on(&bytes, &approved);
            replies.push((party, bytes, reply));
        }
        if done {
            break start.take().unwrap();
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    };
    let mu = sign::mu(&keys[1].tr(), &approved);
    let mut v = session.first_view(&keys[1].kd, &mu);
    for d in &deliveries[..6] {
        v = next_view(&v, &d.slots);
    }
    let mut answer = |ds: Vec<Delivery>| {
        world.parties[1].forget();
        world.parties[1]
            .answer_on(&Request::Replay(session.clone(), given.clone(), ds).encode(&STAMP), &approved)
    };
    assert!(answer(deliveries.clone()).is_ok());
    let sent = deliveries[6].inbox[2].clone().unwrap();
    let mut plain = decrypt(&keys[2].pair[1], &v, 2, 1, &sent).unwrap();
    plain[3] ^= 0x10;
    let mut changed = deliveries.clone();
    changed[6].inbox[2] = Some(encrypt(&keys[2].pair[1], &v, 2, 1, &plain));
    changed[6].slots[5] = Some(slot_hash(&keys[1].kd, changed[6].inbox[2].as_ref().unwrap()));
    assert_eq!(answer(changed), Err(Abort::Tag));
}

/// Runs a coordinator on the world's parties, with no meter, until it has no request, or for 10,000 rounds.
fn run_out(world: &mut World, c: &mut Coordinator, approved: &[u8]) {
    for _ in 0..10_000 {
        let requests = c.requests();
        if requests.is_empty() {
            return;
        }
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, approved);
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
}

#[test]
fn a_start_on_another_message_between_rounds_costs_a_replay_not_the_triple() {
    // Another coordinator starts a session on message "b" at party 1 while this one is in round 2 on "a". Party 1's
    // cache then holds "b", so it answers the next request on "a" with Cache, and is sent the session whole.
    let mut world = World::generate(Seeds::Run(17));
    let a = formatted(b"", b"a").unwrap();
    let b = formatted(b"", b"b").unwrap();
    let mut c = calm(&world, &a, four_triples());
    let mut other = calm(&world, &b, four_triples());
    for round in 0..3 {
        let requests = c.requests();
        if round == 2 {
            let start = other.requests();
            let (_, bytes) = start.iter().find(|r| r.0 == 1).unwrap();
            assert!(world.parties[1].answer_on(bytes, &b).is_ok());
        }
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, &a);
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
    run_out(&mut world, &mut c, &a);
    match c.status() {
        nunatak_stateless::coordinator::Status::Signed(sig) => {
            harness::stock::assert_verifies(&world.pk, b"", b"a", sig)
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(c.counts().failed_triples, 0);
    assert!(c.counts().replays >= 1);
}

#[cfg(feature = "cheat")]
#[test]
fn late_replies_of_an_ended_session_are_not_taken_for_the_next() {
    // Party 2 (E2 of the first triple) refuses at once in round 1. The coordinator ends that session and starts the
    // next triple before the honest parties' replies to round 1 arrive; those replies answer another request, and
    // are dropped, so the next triple goes on.
    use nunatak_stateless::adder::Role;
    use nunatak_stateless::link::Kind;
    use nunatak_stateless::party::Lie;
    let mut world = World::generate(Seeds::Run(18));
    world.parties[2].cheat(Lie::Mute { kind: Kind::Nonces, role: Role::Second, round: 1 });
    let approved = formatted(b"", b"late").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    let first = c.requests();
    let mut replies = Vec::new();
    for (party, bytes) in first {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        replies.push((party, bytes, reply));
    }
    for (party, bytes, reply) in replies {
        c.take(party, &bytes, reply);
    }
    let second = c.requests();
    let mut late = Vec::new();
    for (party, bytes) in second {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        if party == 2 {
            c.take(party, &bytes, reply);
        } else {
            late.push((party, bytes, reply));
        }
    }
    // The next triple's first requests go out, and only then do the late replies arrive.
    let next = c.requests();
    assert!(!next.is_empty());
    for (party, bytes, reply) in late {
        c.take(party, &bytes, reply);
    }
    let mut replies = Vec::new();
    for (party, bytes) in next {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        replies.push((party, bytes, reply));
    }
    for (party, bytes, reply) in replies {
        c.take(party, &bytes, reply);
    }
    run_out(&mut world, &mut c, &approved);
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)), "{:?}", c.status());
    assert_eq!(c.counts().failed_triples, 1);
}

#[test]
fn a_first_deal_of_the_wrong_length_is_refused_before_the_next_reply() {
    // D, a cheater, appends a word to its first deal to E2 (party 2), under a valid link. E2 refuses on that
    // delivery, before it sends its first exchange.
    let mut world = World::generate(Seeds::Run(19));
    let approved = formatted(b"", b"links").unwrap();
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let mut c = calm(&world, &approved, four_triples());
    let mut start = None;
    let mut first = None;
    while first.is_none() {
        let requests = c.requests();
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            if party == 2 {
                match Request::decode(&bytes).unwrap() {
                    Request::Start(s, g) => start = Some((s, g)),
                    Request::Next(_, d) => first = Some(d),
                    _ => {}
                }
            }
            let reply = world.parties[party].answer_on(&bytes, &approved);
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
    let (session, given) = start.unwrap();
    let d0 = first.unwrap();
    let mu = sign::mu(&keys[2].tr(), &approved);
    let v0 = session.first_view(&keys[2].kd, &mu);
    let mut answer = |d: Delivery| {
        world.parties[2].forget();
        world.parties[2]
            .answer_on(&Request::Replay(session.clone(), given.clone(), vec![d]).encode(&STAMP), &approved)
    };
    assert!(answer(d0.clone()).is_ok());
    let mut plain = decrypt(&keys[0].pair[2], &v0, 0, 2, d0.inbox[0].as_ref().unwrap()).unwrap();
    plain.extend_from_slice(&[0; 8]);
    let mut changed = d0.clone();
    changed.inbox[0] = Some(encrypt(&keys[0].pair[2], &v0, 0, 2, &plain));
    changed.slots[nunatak_stateless::link::slot_place(0, 2)] =
        Some(slot_hash(&keys[2].kd, changed.inbox[0].as_ref().unwrap()));
    assert_eq!(answer(changed), Err(Abort::Malformed));
}

#[test]
fn failures_found_in_step_seven_go_out_with_that_reply() {
    // The first attempt fails, so E1 (party 1) finds a failure in step 7; its reply to that step, which is not its
    // last, carries it, so that a refusal later in the session loses none.
    let mut world = World::generate(Seeds::Run(20));
    let message = world.message_with("reports", &[(0, 1, common::SIGNS), (0, 0, common::FAILS)]);
    let approved = formatted(b"", &message).unwrap();
    let mut c = common::coordinator(&world.pk, world.kd, &approved, 1, 1, 0, 8, four_triples()).unwrap();
    let mut early = 0;
    for _ in 0..10_000 {
        let requests = c.requests();
        if requests.is_empty() {
            break;
        }
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, &approved);
            if party == 1
                && let Ok(r) = &reply
            {
                let r = Reply::decode(r).unwrap();
                if !r.done && !r.report.is_empty() {
                    early += 1;
                }
            }
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)));
    assert!(early > 0);
}

#[test]
fn a_triple_that_fails_on_a_late_answer_gets_another_turn() {
    // The caller reports one honest answer as silence (its timer ran out) in the first session of the only triple.
    // The coordinator goes through its order again, and the triple signs on its second turn.
    let mut world = World::generate(Seeds::Run(21));
    let approved = formatted(b"", b"turns").unwrap();
    let mut c = calm(&world, &approved, vec![[0, 1, 2]]);
    let requests = c.requests();
    let mut replies = Vec::new();
    for (party, bytes) in requests {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        replies.push((party, bytes, if party == 1 { Err(Abort::Link) } else { reply }));
    }
    for (party, bytes, reply) in replies {
        c.take(party, &bytes, reply);
    }
    run_out(&mut world, &mut c, &approved);
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)), "{:?}", c.status());
    assert_eq!(c.counts().failed_triples, 1);
}

#[test]
fn a_triple_that_fails_and_then_signs_leaves_the_memory_of_failed_triples() {
    // The memory of failed triples only orders later messages. The only triple fails once on a late answer, is kept
    // there, and leaves it when it signs on its next turn.
    let mut world = World::generate(Seeds::Run(22));
    let approved = formatted(b"", b"memory").unwrap();
    let mut c = calm(&world, &approved, vec![[0, 1, 2]]);
    let requests = c.requests();
    let mut replies = Vec::new();
    for (party, bytes) in requests {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        replies.push((party, bytes, if party == 1 { Err(Abort::Link) } else { reply }));
    }
    for (party, bytes, reply) in replies {
        let taken = c.take(party, &bytes, reply);
        // The refusal is taken and ends the session; the answers after it find no session.
        assert_eq!(taken, party <= 1, "party {party}");
    }
    assert_eq!(c.failed(), &[[0, 1, 2]]);
    run_out(&mut world, &mut c, &approved);
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)));
    assert!(c.failed().is_empty());
    assert_eq!(c.signer(), Some([0, 1, 2]));
}

/// A run in which party j spoils its messages once and then refuses at once, so that an honest party's refusal of the
/// spoiled round arrives after the next session has started. With named, every answer goes back with the digest of
/// the request it names (Party::answer_named); without, a refusal goes with the last request sent to its party, as a
/// caller that cannot tell them apart would pair it. One pass over the order.
fn late_refusal(j: usize, named: bool) -> nunatak_stateless::coordinator::Status {
    use nunatak_stateless::link::{Reply, Stop};
    use std::collections::VecDeque;
    let mut world = World::generate(Seeds::Run(24));
    let approved = formatted(b"", b"named").unwrap();
    let mut c = calm(&world, &approved, four_triples()).with_passes(1);
    let mut queue: VecDeque<(usize, Result<Vec<u8>, Stop>)> = VecDeque::new();
    let mut last: [Vec<u8>; 4] = Default::default();
    let mut spoiled = false;
    for _ in 0..100_000 {
        for (party, bytes) in c.requests() {
            last[party] = bytes.clone();
            if party == j {
                if bytes[STAMP.len()] == 0 {
                    spoiled = false;
                }
                if spoiled {
                    let stop = Stop {
                        reason: Abort::Order,
                        answers: nunatak_stateless::link::answers(&world.kd, &bytes),
                    };
                    queue.push_front((party, Err(stop)));
                    continue;
                }
                let reply = world.parties[j].named_on(&bytes, &approved).map(|x| {
                    let mut y = Reply::decode(&x).unwrap();
                    for o in y.out.iter_mut().flatten() {
                        o[0] ^= 1;
                        spoiled = true;
                    }
                    y.encode()
                });
                queue.push_back((party, reply));
            } else {
                let reply = world.parties[party].named_on(&bytes, &approved);
                queue.push_back((party, reply));
            }
        }
        match queue.pop_front() {
            Some((party, Err(stop))) if !named => {
                let with = nunatak_stateless::link::answers(&world.kd, &last[party]);
                c.take_named(party, Err(Stop { reason: stop.reason, answers: with }));
            }
            Some((party, reply)) => {
                c.take_named(party, reply);
            }
            None => break,
        }
    }
    c.status().clone()
}

#[test]
fn a_late_refusal_that_names_its_request_is_not_taken_for_a_later_one() {
    use nunatak_stateless::coordinator::Status;
    let mut control = 0;
    for j in 0..4 {
        assert!(matches!(late_refusal(j, true), Status::Signed(_)), "J = {j}");
        if late_refusal(j, false) == Status::Failed {
            control += 1;
        }
    }
    // The control: paired with the last request sent, the same late refusals end the signing.
    assert!(control > 0);
}

/// Party 3 is silent, and party 0 approves the message only after the first pass over the order. With repeat, the
/// network keeps each refusal of party 0 and hands it in again before each later answer of this party, as a refusal
/// and as the bytes of a reply.
fn late_approval(repeat: bool) -> Coordinator {
    use nunatak_stateless::link::{Stop, answers};
    let mut world = World::generate(Seeds::Run(26));
    let (approved, other) = (formatted(b"c", b"again").unwrap(), formatted(b"d", b"again").unwrap());
    let mut c = calm(&world, &approved, four_triples()).with_passes(4);
    let mut kept = Vec::new();
    loop {
        let requests = c.requests();
        if requests.is_empty() {
            return c;
        }
        let approves = c.counts().failed_triples >= 4;
        for (party, bytes) in requests {
            let answer = match party {
                3 => Err(Stop { reason: Abort::Link, answers: answers(&world.kd, &bytes) }),
                0 if !approves => world.parties[0].named_on(&bytes, &other),
                _ => world.parties[party].named_on(&bytes, &approved),
            };
            if party == 0 && repeat {
                for &old in &kept {
                    c.take_named(0, Err(old));
                    c.take_named(0, Ok(old.encode()));
                }
                kept.extend(answer.as_ref().err());
            }
            c.take_named(party, answer);
        }
    }
}

#[test]
fn an_old_refusal_that_comes_again_does_not_fail_a_later_pass() {
    for repeat in [false, true] {
        let c = late_approval(repeat);
        assert_eq!(
            (c.signer(), c.counts().failed_triples),
            (Some([0, 1, 2]), 4),
            "{repeat} {:?}",
            c.refusals()
        );
        assert_eq!(c.refusals()[0], (0, Abort::Unapproved));
    }
}

#[test]
fn each_request_bears_the_next_stamp_of_its_coordinator() {
    let world = World::generate(Seeds::Run(26));
    let mu = sign::mu(&world.parties[0].keys().tr(), &formatted(b"c", b"m").unwrap());
    for fresh in [[1; 32], [2; 32]] {
        let mut c =
            Coordinator::new(&world.pk, world.kd, b"c", b"m", &fresh, 1, 1, 0, 2, four_triples()).unwrap();
        for turn in 0..5 {
            let requests = c.requests();
            for (k, (_, bytes)) in requests.iter().enumerate() {
                assert_eq!(bytes[..32], stamp(&fresh, &world.kd, &mu, 3 * turn + k as u64));
            }
            c.take(requests[0].0, &requests[0].1, Err(Abort::Link));
        }
    }
}

#[test]
fn a_reply_that_names_another_request_is_dropped_and_the_request_stays_open() {
    let mut world = World::generate(Seeds::Run(25));
    let approved = formatted(b"", b"open").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    // Round 0, then round 1: party 1's answer to round 0 comes back once more, paired with its round-1 request.
    let mut old = None;
    for round in 0..2 {
        let requests = c.requests();
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, &approved);
            if party == 1 && round == 0 {
                old = Some(reply.clone());
            }
            if party == 1 && round == 1 {
                // The stale reply is not taken, and party 1's request stays open with the others of the round.
                assert!(!c.take(party, &bytes, old.clone().unwrap()));
                assert_eq!(c.open(), vec![0, 1, 2]);
            }
            replies.push((party, bytes, reply));
        }
        let mut left = vec![0, 1, 2];
        for (party, bytes, reply) in replies {
            assert!(c.take(party, &bytes, reply));
            left.retain(|x| *x != party);
            // Each answer taken closes its request; the last one ends the round.
            if !left.is_empty() {
                assert_eq!(c.open(), left);
            }
        }
    }
    assert!(c.refusals().is_empty(), "{:?}", c.refusals());
    run_out(&mut world, &mut c, &approved);
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)));
    assert_eq!(c.counts().failed_triples, 0);
}

#[test]
fn a_filed_fact_of_another_form_is_dropped_and_causes_no_panic() {
    // A caller that resumes from stored reports files roundings of another form: no values, a value of 8, and 1281
    // values. The coordinator drops them, plans its sessions and signs.
    use nunatak_stateless::link::Fact;
    let mut world = World::generate(Seeds::Run(27));
    let approved = formatted(b"", b"filed").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    c.file_cookie(1, Fact::Rounding(0, vec![]), [0; 32]);
    c.file_cookie(2, Fact::Rounding(0, vec![8; 1280]), [0; 32]);
    c.file_cookie(3, Fact::Rounding(0, vec![7; 1281]), [0; 32]);
    assert!(c.facts_of(1).is_empty() && c.facts_of(2).is_empty() && c.facts_of(3).is_empty());
    run_out(&mut world, &mut c, &approved);
    assert!(matches!(c.status(), nunatak_stateless::coordinator::Status::Signed(_)));
}

#[test]
fn take_says_what_it_took_and_signer_names_only_a_signing_triple() {
    let mut world = World::generate(Seeds::Run(28));
    let approved = formatted(b"", b"taken").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    let requests = c.requests();
    assert_eq!(c.signer(), None);
    // Party 3 is not in the triple [0, 1, 2]: nothing of it is taken.
    assert!(!c.take(3, &requests[0].1, Err(Abort::Link)));
    // Round 0 answered honestly, then round 1: party 0 answers Next with Cache, which is taken and asks for a replay.
    for (party, bytes) in requests {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        assert!(c.take(party, &bytes, reply));
    }
    let requests = c.requests();
    let (p0, b0) = requests[0].clone();
    assert!(c.take(p0, &b0, Err(Abort::Cache)));
    assert_eq!(c.counts().failed_triples, 0);
    // Bytes that do not decode are dropped, unless they start with the digest of the request: then the session ends.
    let (p1, b1) = requests[1].clone();
    let digest = nunatak_stateless::link::answers(&world.kd, &b1);
    assert!(!c.take(p1, &b1, Ok(vec![1, 2, 3])) && !c.take(p1, &b1, Ok(digest[..63].to_vec())));
    assert!(!c.take(p1, &b1, Ok([&[0], &digest[..]].concat())));
    assert!(c.take(p1, &b1, Ok(digest.to_vec())));
    assert_eq!((c.counts().failed_triples, c.refusals()), (1, &[(p1, Abort::Malformed)][..]));
    assert_eq!(c.signer(), None);
}

#[test]
fn a_list_with_no_attempt_left_fails_its_triple_and_causes_no_panic() {
    // Every attempt of nonce 0 failed at both evaluators, with no fact that the nonce failed (honest reports never
    // give this; a caller that files stored reports could). The triple fails, and the signing ends Failed.
    use nunatak_stateless::link::Fact;
    let mut world = World::generate(Seeds::Run(29));
    let approved = formatted(b"", b"empty").unwrap();
    let mut c = calm(&world, &approved, vec![[0, 1, 2]]).with_passes(1);
    for party in 1..3 {
        c.file_cookie(party, Fact::Rounding(0, vec![0; 1280]), [0; 32]);
        for a in 0..1024 {
            c.file_cookie(party, Fact::Low(0, a), [0; 32]);
        }
    }
    run_out(&mut world, &mut c, &approved);
    assert_eq!(*c.status(), nunatak_stateless::coordinator::Status::Failed);
    assert_eq!(c.signer(), None);
}

#[test]
fn open_names_parties_a_second_answer_is_dropped_and_cache_at_the_start_fails_the_triple() {
    let mut world = World::generate(Seeds::Run(31));
    let approved = formatted(b"", b"places").unwrap();
    // The triple [2, 3, 0] puts every party in another place than its number.
    let mut c = calm(&world, &approved, vec![[2, 3, 0], [0, 1, 2]]);
    let requests = c.requests();
    assert_eq!(c.open(), vec![2, 3, 0]);
    // A party's second answer to its request, after the first was taken, is dropped.
    let (p, b) = requests[0].clone();
    let reply = world.parties[p].answer_on(&b, &approved);
    assert!(c.take(p, &b, reply.clone()));
    assert!(!c.take(p, &b, reply));
    assert_eq!(c.open(), vec![3, 0]);
    // Cache in answer to Start is taken, and fails the triple; in answer to Next it asks for a replay (see
    // take_says_what_it_took_and_signer_names_only_a_signing_triple).
    let (q, bq) = requests[1].clone();
    assert!(c.take(q, &bq, Err(Abort::Cache)));
    assert_eq!(c.counts().failed_triples, 1);
    assert_eq!(c.refusals(), &[(3, Abort::Cache)][..]);
}

#[test]
fn a_rounding_is_well_formed_only_with_1280_values_below_8() {
    use nunatak_stateless::link::Fact;
    let good = vec![7u8; 1280];
    assert!(Fact::Rounding(0, good.clone()).well_formed());
    for (at, v) in [(0usize, 8u8), (1279, 8), (640, 16), (3, 255)] {
        let mut bad = good.clone();
        bad[at] = v;
        assert!(!Fact::Rounding(0, bad).well_formed(), "value {v} at {at}");
    }
    assert!(!Fact::Rounding(0, vec![0; 1279]).well_formed());
    assert!(Fact::Low(1, 2).well_formed() && Fact::High(3).well_formed());
}

#[test]
fn cache_in_answer_to_a_replay_fails_the_triple() {
    use nunatak_stateless::link::Request;
    let mut world = World::generate(Seeds::Run(32));
    let approved = formatted(b"", b"replay").unwrap();
    let mut c = calm(&world, &approved, four_triples());
    for (party, bytes) in c.requests() {
        let reply = world.parties[party].answer_on(&bytes, &approved);
        assert!(c.take(party, &bytes, reply));
    }
    // Cache in answer to Next asks for a replay and fails nothing.
    let (p, b) = c.requests()[0].clone();
    assert!(c.take(p, &b, Err(Abort::Cache)));
    assert_eq!(c.counts().failed_triples, 0);
    let again = c.requests();
    assert_eq!(again.len(), 1);
    assert_eq!(again[0].0, p);
    assert!(matches!(Request::decode(&again[0].1), Ok(Request::Replay(_, _, _))));
    // Cache in answer to the replay is taken, and fails the triple.
    assert!(c.take(p, &again[0].1, Err(Abort::Cache)));
    assert_eq!(c.counts().failed_triples, 1);
}
