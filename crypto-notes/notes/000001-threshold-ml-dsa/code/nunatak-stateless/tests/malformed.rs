//! Malformed requests and replies. One real request holds the start and four deliveries of a session for a nonce: a
//! party refuses every cut of it, a byte more, and three changes of each byte of its start, of each byte of its last
//! slots and of some 600 bytes between, but for the stamp, which only the digest reads, and the one slot that it
//! cannot test. Of five real replies, and one made up with a fact of each kind and a signature, no cut decodes, nor
//! a copy with a byte more or a last flag of 2.
mod common;

use common::{Approves, CALM, STAMP, World, four_triples};
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::link::{Fact, Reply, Reported, Request, formatted};

/// The requests to party 1 and its replies in the first rounds of an honest signing.
fn transcript(world: &mut World, rounds: usize) -> Vec<(Vec<u8>, Vec<u8>)> {
    let approved = formatted(b"", b"malformed").unwrap();
    let s = CALM;
    let mut c = common::coordinator(
        &world.pk,
        world.kd,
        &approved,
        s.plan,
        s.nonces,
        s.spare,
        s.attempts,
        four_triples(),
    )
    .unwrap();
    let mut out = Vec::new();
    while out.len() < rounds {
        let requests = c.requests();
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, &approved);
            if party == 1 {
                out.push((bytes.clone(), reply.clone().unwrap()));
            }
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
    out
}

#[test]
fn cut_and_changed_requests_and_cut_replies_are_refused() {
    let mut world = World::generate(Seeds::Run(14));
    let approved = formatted(b"", b"malformed").unwrap();
    let rounds = transcript(&mut world, 5);
    // The whole session so far as one request. A changed copy stops at the decoder, a rule, a slot or a MAC.
    let (session, given) = match Request::decode(&rounds[0].0).unwrap() {
        Request::Start(s, g) => (s, g),
        _ => panic!("a start"),
    };
    let mut deliveries = Vec::new();
    for (request, _) in &rounds[1..] {
        if let Request::Next(_, d) = Request::decode(request).unwrap() {
            deliveries.push(d);
        }
    }
    let start = 32 + 1 + 4 + session.encode().len() + 4 + 4;
    let whole = Request::Replay(session, given, deliveries).encode(&STAMP);
    let honest = world.parties[1].answer_on(&whole, &approved).unwrap();
    for cut in 0..whole.len() {
        assert_eq!(world.parties[1].answer_on(&whole[..cut], &approved), Err(Abort::Malformed), "cut {cut}");
    }
    let long = [&whole[..], &[0]].concat();
    assert_eq!(world.parties[1].answer_on(&long, &approved), Err(Abort::Malformed));
    // The message follows the stamp, the kinds, the lengths, the plan and the roles; counts holds the request's kind
    // and the lengths and counts of its start. The last slots are those of D to E2, of E1 to E2 and of E2 to E1, each
    // a mark and 64 bytes, with a mark alone for each of the three empty slots.
    let message = 46..46 + approved.len();
    let counts = [32..37, 42..46, message.end..message.end + 4, start - 8..start];
    let slots = whole.len() - (3 * 65 + 3);
    let unseen = slots + 2..slots + 66;
    let between = (start..slots).step_by(1 + (slots - start) / 600);
    for at in (0..start).chain(between).chain(slots..whole.len()) {
        for flip in [0x01u8, 0x80, 0xff] {
            let mut changed = whole.clone();
            changed[at] ^= flip;
            let answer = world.parties[1].answer_on(&changed, &approved);
            if at < 32 {
                // Only the digest that the reply names reads the stamp.
                let answer = answer.unwrap();
                assert!(answer[..64] != honest[..64] && answer[64..] == honest[64..], "byte {at}");
            } else if message.contains(&at) {
                assert_eq!(answer, Err(Abort::Unapproved), "byte {at}");
            } else if counts.iter().any(|range| range.contains(&at)) {
                assert_eq!(answer, Err(Abort::Malformed), "byte {at}");
            } else if unseen.contains(&at) {
                // E1 cannot test the slot of D to E2. It enters the view, so the messages of the reply change.
                let (reply, before) =
                    (Reply::decode(&answer.unwrap()).unwrap(), Reply::decode(&honest).unwrap());
                assert!(reply.out[0] != before.out[0] && reply.out[2] != before.out[2], "byte {at}");
            } else if at >= start {
                assert!(matches!(answer, Err(Abort::Link | Abort::Malformed)), "byte {at}: {answer:?}");
            } else {
                // The session's kind, plan, roles and item: another session, or one that breaks a rule.
                let fits = matches!(answer, Err(Abort::Malformed | Abort::Order | Abort::Fact | Abort::Link));
                assert!(fits, "byte {at}: {answer:?}");
            }
        }
    }
    let mut full = Reply { signature: Some(vec![7; 3309]), done: true, ..Reply::default() };
    for fact in [Fact::Rounding(1, vec![5; 1280]), Fact::Low(1, 2), Fact::High(3)] {
        full.report.push(Reported { fact, cookie: [1; 32], directed: [[2; 32]; 4] });
    }
    let full = full.encode();
    for reply in rounds.iter().map(|round| &round.1).chain([&full]) {
        for cut in 0..reply.len() {
            assert_eq!(Reply::decode(&reply[..cut]), Err(Abort::Malformed), "cut {cut}");
        }
        assert_eq!(Reply::decode(&[&reply[..], &[0]].concat()), Err(Abort::Malformed));
        assert_eq!(Reply::decode(&[&reply[..reply.len() - 1], &[2]].concat()), Err(Abort::Malformed));
        assert!(Reply::decode(reply).is_ok());
    }
}
