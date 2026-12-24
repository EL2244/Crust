//! A nonce whose 1,024 attempts all fail (T1) or (T2) counts as failed, so the pass of a later nonce is released
//! in the same session; while any of its attempts is still open, the later pass waits. No such nonce can be
//! found, so the test forges the first 1,022 or 1,023 failures under the evaluators' cookie keys. About a
//! quarter of them are false, so the signature need not be sig(mu). The coordinator's own limits are here
//! too: the triples that it takes, and a triple that has no item left to list.
mod common;

use common::{Approves, World};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{Fact, Request, cookie, formatted};
use nunatak_stateless::reference::{rounding_in_clear, verdict_in_clear};
use nunatak_stateless::sign;

/// A message on which attempts 1022 and 1023 of nonce 0 fail (T1) or (T2), and attempt 0 of nonce 1 passes all.
fn message(keys: &[Keys; 4]) -> Vec<u8> {
    for i in 0..400 {
        let m = format!("limit {i}").into_bytes();
        let f = formatted(b"", &m).unwrap();
        let ok = verdict_in_clear(keys, &f, 0, 1022) == Some((false, false))
            && verdict_in_clear(keys, &f, 0, 1023) == Some((false, false))
            && verdict_in_clear(keys, &f, 1, 0) == Some((true, true));
        if ok {
            return m;
        }
    }
    panic!("no message fits")
}

/// Signs with facts filed for E1 and E2 of the triple [0, 1, 2]: the roundings of nonces 0 and 1, and the failure of
/// attempts 0 to known - 1 of nonce 0. It gives whether a signature came and the number of sessions.
fn run(world: &mut World, keys: &[Keys; 4], m: &[u8], known: u32) -> (bool, usize) {
    let f = formatted(b"", m).unwrap();
    let mu = sign::mu(&keys[0].tr(), &f);
    let mut c = common::coordinator(&world.pk, world.kd, &f, 1, 2, 0, 1, vec![[0, 1, 2]]).unwrap();
    for e in [1usize, 2] {
        for nu in [0u32, 1] {
            let fact = Fact::Rounding(nu, rounding_in_clear(keys, &f, nu).unwrap());
            c.file_cookie(e, fact.clone(), cookie(&keys[e].cookie, &keys[e].kd, &mu, &fact));
        }
        for a in 0..known {
            let fact = Fact::Low(0, a);
            c.file_cookie(e, fact.clone(), cookie(&keys[e].cookie, &keys[e].kd, &mu, &fact));
        }
    }
    let mut meter = Meter::new(4);
    match world.drive(&mut meter, &mut c, b"", m) {
        Ok((sig, counts)) => {
            harness::stock::assert_verifies(&world.pk, b"", m, &sig);
            (true, counts.sessions)
        }
        Err(_) => (false, c.counts().sessions),
    }
}

#[test]
fn a_nonce_whose_every_attempt_failed_frees_the_next_release() {
    let mut world = World::generate(Seeds::Run(12));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let m = message(&keys);
    // Attempts 0 to 1022 filed as failed: one session lists (0, 1023), which fails, and (1, 0), which signs.
    assert_eq!(run(&mut world, &keys, &m, 1023), (true, 1));
    // The twin, with attempt 1022 still open: the first session lists (0, 1022) and (1, 0); (1, 0) passes but waits,
    // and only the second session, after (0, 1023) fails too, releases it.
    assert_eq!(run(&mut world, &keys, &m, 1022), (true, 2));
}

/// The last attempts of the last four nonces need the most facts, and both evaluators start on them.
#[test]
fn the_session_with_the_most_facts_starts() {
    let mut world = World::generate(Seeds::Run(14));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let f = formatted(b"", b"most").unwrap();
    let mu = sign::mu(&keys[0].tr(), &f);
    let mut facts: Vec<Fact> = (0..1020).map(Fact::High).collect();
    for nu in 1020..1024 {
        facts.push(Fact::Rounding(nu, vec![0; 1280]));
        facts.extend((0..1023).map(|a| Fact::Low(nu, a)));
    }
    let mut c = common::coordinator(&world.pk, world.kd, &f, 1, 4, 0, 1, vec![[0, 1, 2]]).unwrap();
    for (e, fact) in [1, 2].into_iter().flat_map(|e| facts.iter().map(move |x| (e, x))) {
        c.file_cookie(e, fact.clone(), cookie(&keys[e].cookie, &keys[e].kd, &mu, fact));
    }
    for (party, request) in c.requests() {
        let Ok(Request::Start(_, given)) = Request::decode(&request) else { panic!("no start for {party}") };
        assert_eq!(given.len(), if party == 0 { 0 } else { 5116 });
        assert!(world.parties[party].answer(&request, b"", b"most").is_ok());
    }
}

#[test]
fn a_triple_must_hold_three_distinct_parties_below_four() {
    let world = World::generate(Seeds::Run(13));
    let f = formatted(b"", b"triples").unwrap();
    for bad in [[0, 1, 7], [4, 1, 2], [0, 4, 2], [0, 1, 4], [1, 1, 2], [0, 2, 2], [3, 1, 3]] {
        let c = common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, vec![[0, 1, 2], bad]);
        assert_eq!(c.err(), Some(Abort::Order), "{bad:?}");
        let first = common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, vec![bad, [0, 1, 2]]);
        assert_eq!(first.err(), Some(Abort::Order), "{bad:?} first");
    }
    // The twin: every choice of three distinct parties is taken.
    assert!(common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, common::all_roles()).is_ok());
}

#[test]
fn a_schedule_out_of_range_is_refused_with_no_panic() {
    let world = World::generate(Seeds::Run(13));
    let f = formatted(b"", b"schedule").unwrap();
    let new = |live, spare, attempts| {
        common::coordinator(&world.pk, world.kd, &f, 1, live, spare, attempts, vec![[0, 1, 2]]).err()
    };
    let huge = usize::MAX;
    for (live, spare, attempts) in
        [(0, 0, 1), (5, 0, 1), (huge, 1, 1), (1, 8, 1), (4, 5, 1), (1, huge, 1), (1, 0, 0), (1, 0, 17)]
    {
        assert_eq!(new(live, spare, attempts), Some(Abort::Order), "{live} {spare} {attempts}");
    }
    // The twins, at the edges of each range.
    for (live, spare, attempts) in [(1, 0, 1), (4, 4, 16), (1, 7, 1)] {
        assert_eq!(new(live, spare, attempts), None, "{live} {spare} {attempts}");
    }
}

/// A coordinator with one live nonce, whose rounding and whose failed attempts 0 to known - 1 count for
/// parties 1 and 2, with no word that the nonce failed. The coordinator does not check cookies, so any will do.
fn with_failed_attempts(world: &World, known: u32, order: Vec<[usize; 3]>) -> Coordinator {
    let f = formatted(b"", b"no item").unwrap();
    let mut c = common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, order).unwrap();
    for e in [1usize, 2] {
        c.file_cookie(e, Fact::Rounding(0, vec![0; 1280]), [1; 32]);
        for a in 0..known {
            c.file_cookie(e, Fact::Low(0, a), [1; 32]);
        }
    }
    c
}

#[test]
fn a_triple_with_no_attempt_left_to_list_fails() {
    let world = World::generate(Seeds::Run(14));
    // With another triple in the order, the signing goes on there.
    let mut next = with_failed_attempts(&world, 1024, vec![[0, 1, 2], [3, 0, 1]]);
    assert_eq!(next.requests().len(), 3);
    assert_eq!(*next.status(), Status::Going);
    assert_eq!((next.counts().failed_triples, next.counts().nonce_sessions), (1, 1));
    // With none, the signing fails, though its passes have no limit.
    let mut c = with_failed_attempts(&world, 1024, vec![[0, 1, 2]]);
    assert!(c.requests().is_empty());
    assert_eq!(*c.status(), Status::Failed);
    assert_eq!((c.counts().sessions, c.failed()), (0, &[[0, 1, 2]][..]));
    // The twin, with attempt 1023 still open: a session for it starts.
    let mut twin = with_failed_attempts(&world, 1023, vec![[0, 1, 2]]);
    assert_eq!(twin.requests().len(), 3);
    assert_eq!(*twin.status(), Status::Going);
    assert_eq!((twin.counts().sessions, twin.counts().attempts), (1, 1));
}

#[test]
fn a_cap_of_no_session_fails_the_signing_rather_than_turn_for_ever() {
    let world = World::generate(Seeds::Run(16));
    let f = formatted(b"", b"caps").unwrap();
    let order = vec![[0, 1, 2], [3, 0, 1]];
    let mut c =
        common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, order.clone()).unwrap().with_sessions(0);
    assert!(c.requests().is_empty());
    assert_eq!(*c.status(), Status::Failed);
    assert_eq!((c.counts().sessions, c.counts().failed_triples), (0, 3));
    // The twin, with a cap of one session: the first triple starts one.
    let mut twin = common::coordinator(&world.pk, world.kd, &f, 1, 1, 0, 1, order).unwrap().with_sessions(1);
    assert_eq!(twin.requests().len(), 3);
    assert_eq!(*twin.status(), Status::Going);
}

#[test]
fn a_triple_at_its_cap_gets_its_next_turn_after_triples_that_list_nothing() {
    let mut world = World::generate(Seeds::Run(17));
    // Parties 1 and 2 hold facts that leave nothing to list, so [0, 1, 2] and [3, 2, 1] start no session; [1, 0, 3]
    // may run one session a turn.
    let order = vec![[1, 0, 3], [0, 1, 2], [3, 2, 1]];
    let mut c = with_failed_attempts(&world, 1024, order).with_sessions(1);
    let approved = formatted(b"", b"no item").unwrap();
    let mut requests = c.requests();
    // The first session rounds nonce 0 for parties 0 and 3; the requests that follow it start the next session.
    while c.counts().sessions == 1 && !requests.is_empty() {
        for (party, bytes) in requests {
            let reply = world.parties[party].answer_on(&bytes, &approved);
            c.take(party, &bytes, reply);
        }
        requests = c.requests();
    }
    // Three triples in a row started nothing (the first at its cap, then the two with nothing to list), and the
    // first then takes its next turn, since one more triple than the order holds may pass.
    assert_eq!(*c.status(), Status::Going);
    assert_eq!((c.counts().sessions, c.counts().failed_triples), (2, 3));
    let mut asked = Vec::new();
    for (party, _) in &requests {
        asked.push(*party);
    }
    asked.sort();
    assert_eq!(asked, vec![0, 1, 3]);
}
