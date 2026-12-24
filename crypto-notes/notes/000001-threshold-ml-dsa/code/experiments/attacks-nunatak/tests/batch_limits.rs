//! Limits on batches that hold under all rules: work and memory that others can cost a party.
use attacks_nunatak::frame::{self, Item};
use attacks_nunatak::group::{Host, ROLES, batch, formatted, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::{report, turns};
use harness::seed::Seeds;
use nunatak::engine::{self, OldNonce, Plan};
use nunatak::{Roles, hash};

fn plan(count: usize) -> Plan {
    Plan { roles: ROLES, fresh: count, old: Vec::new(), attempts: (0..count).collect() }
}

/// A stranger gets the tag of E2 by a plan of its own, and the tag of E1 by an answer of its own, but not both on one
/// request.
#[test]
fn the_dealer_works_on_each_replay_and_on_no_request_of_a_stranger() {
    let seeds = Seeds::Fixed("attacks-nunatak/limits/replay");
    let shares = generated(seeds);
    let mut hosts = Host::all(&shares, seeds);
    let sent = batch(&mut hosts, plan(2)).unwrap();
    let again = (0..3).filter(|_| hosts[2].party.deal(ROLES, &sent[2]).as_ref() == Ok(&sent[3])).count();
    let answer = hosts[1].join(ROLES, &engine::begin(&plan(2), &[1; 32])).unwrap();
    let tr = mldsa::hash::tr(shares[0].pk());
    let rq = engine::request(&tr, &plan(2), &[1; 32], answer[..32].try_into().unwrap());
    let old = &sent[2][rq.len()..];
    hosts[0].begin(plan(2)).unwrap();
    let with_first = hosts[0].party.ask(&[&[2; 32], &old[32..]].concat()).unwrap();
    let with_second = [&rq, &old[..32], &answer[32..]].concat();
    let [one, two] = [with_first, with_second].map(|request| hosts[2].party.deal(ROLES, &request).err());
    let outcome =
        format!("{again} of 3 replays answered; with the tag of E1 alone {one:?}, of E2 alone {two:?}");
    let expected = "3 of 3 replays answered; with the tag of E1 alone Some(Mac), of E2 alone Some(Mac)";
    report("requests", &outcome, expected);
}

/// A stranger starts attempts 0 and 1 under a MAC of its own, names a free nonce in a plan, and sends an old first
/// message of E1 for it. It then starts attempt 2 inside a session of E1, which costs the live attempt alone.
#[test]
fn a_stranger_uses_up_no_attempt_that_is_not_live() {
    let seeds = Seeds::Fixed("attacks-nunatak/limits/stranger");
    let shares = generated(seeds);
    let mut hosts = Host::all(&shares, seeds);
    let sent = batch(&mut hosts, plan(3)).unwrap();
    let live = hosts[0].party.sign(ROLES, b"", b"m", 1).unwrap();
    let (sid, e2) = (hash::sid(&sent[2][..sent[2].len() - 64]), &mut hosts[1]);
    let mut approval = e2.party.approve(ROLES, b"", b"m").unwrap();
    let start = |begins, t| frame::write(begins, &[Item::start(sid, t, vec![0; 832])]);
    let starts = [0, 1].map(|t| e2.party.cosign(&mut approval, &start(true, t)).err());
    let named = Plan { roles: ROLES, fresh: 0, old: vec![OldNonce { sid, number: 0 }], attempts: vec![0] };
    e2.join(ROLES, &engine::begin(&named, &[1; 32])).unwrap();
    let first = e2.party.exchange(&sent[4]).err();
    let before = e2.party.ready(ROLES);
    e2.party.cosign(&mut approval, &live).unwrap();
    let inside = e2.party.cosign(&mut approval, &start(false, 2)).err();
    let outcome = format!(
        "starts {starts:?}, first message {first:?}, ready at E2 {before}; inside a session {inside:?}, ready {}",
        e2.party.ready(ROLES)
    );
    let expected = "starts [Some(Mac), Some(Mac)], first message Some(Mac), ready at E2 3; \
                    inside a session Some(Mac), ready 2";
    report("stranger", &outcome, expected);
}

#[test]
fn a_corrupt_first_signer_fills_the_store_of_the_second() {
    let seeds = Seeds::Fixed("attacks-nunatak/limits/store");
    let shares = generated(seeds);
    let (mut e1, mut e2, d) =
        (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
    let (empty, mut sizes) = (e2.party.store(), Vec::new());
    for number in 1..=8 {
        e1.batch_as_first(&mut e2, &d, &plan(1), &[number; 32]).unwrap();
        sizes.extend(number.is_power_of_two().then(|| e2.party.store() - empty));
    }
    e2.party.discard(ROLES);
    let outcome =
        format!("bytes after 1, 2, 4 and 8 batches {sizes:?}, after a discard {}", e2.party.store() - empty);
    report(
        "store",
        &outcome,
        "bytes after 1, 2, 4 and 8 batches [8452, 16904, 33808, 67616], after a discard 512",
    );
}

/// A session has a closed attempt 0 and a live attempt 1. After each event E1 closes attempt 1, which needs the
/// session, and starts attempt 0 again, which E2 refuses as Used while it remembers it and as Order once it forgets.
#[test]
fn an_open_session_outlasts_what_anyone_can_send() {
    for (event, expected) in [
        ("a plan", "close Ok(()), used attempt Some(Used)"),
        ("a replayed request to deal", "close Ok(()), used attempt Some(Used)"),
        ("a refused message of a batch", "close Ok(()), used attempt Some(Used)"),
        ("a timeout", "close Err(Order), used attempt Some(Order)"),
    ] {
        let seeds = Seeds::Fixed("attacks-nunatak/limits/session");
        let shares = generated(seeds);
        let (mut e1, mut e2, d) =
            (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
        let b = e1.batch_as_first(&mut e2, &d, &plan(2), &[1; 32]).unwrap();
        let mut approval = e2.party.approve(ROLES, b"", b"m").unwrap();
        turns::start(&e1, &mut e2, &mut approval, &b, 0, b"m")
            .unwrap()
            .close(&mut e2, &mut approval)
            .unwrap();
        let mut live = e1.attempt(&b, 1, &formatted(b"m"));
        let start = frame::write(false, &[Item::start(b.sid, 1, live.start())]);
        live.challenged(&frame::read(&e2.party.cosign(&mut approval, &start).unwrap())[0].message);
        match event {
            "a plan" => assert!(e2.join(ROLES, &engine::begin(&plan(1), &[5; 32])).is_ok()),
            "a replayed request to deal" => {
                let roles = Roles::new(1, 0, 2).unwrap();
                let sent = batch(&mut Host::all(&shares, seeds), Plan { roles, ..plan(1) }).unwrap();
                assert!(e2.party.deal(roles, &sent[2]).is_ok());
            }
            "a refused message of a batch" => assert!(e2.party.exchange(&[0; 200]).is_err()),
            _ => e2.party.abandon(),
        }
        let close = frame::write(false, &[Item::at(frame::Kind::Close, 1, live.close())]);
        let closed = e2.party.cosign(&mut approval, &close).map(|_| ());
        let again = Item::start(b.sid, 0, e1.attempt(&b, 0, &formatted(b"m")).start());
        let used = e2.party.cosign(&mut approval, &frame::write(closed.is_err(), &[again])).err();
        report(event, &format!("close {closed:?}, used attempt {used:?}"), expected);
    }
}

#[test]
fn a_batch_in_work_outlasts_a_refused_frame() {
    let seeds = Seeds::Fixed("attacks-nunatak/limits/frame");
    let shares = generated(seeds);
    let mut hosts = Host::all(&shares, seeds);
    let begin = hosts[0].begin(plan(1)).unwrap();
    let answer = hosts[1].join(ROLES, &begin).unwrap();
    let request = hosts[0].party.ask(&answer).unwrap();
    let reply = hosts[2].party.deal(ROLES, &request).unwrap();
    let (mut next, mut to, mut refused) = (Some(hosts[0].party.dealt(&reply).unwrap()), 1, 0);
    let mut approval = hosts[1].party.approve(ROLES, b"", b"m").unwrap();
    while let Some(message) = next {
        refused += usize::from(hosts[1].party.cosign(&mut approval, &[1, 0, 0, 0, 0]).is_err());
        (next, to) = (hosts[to].party.exchange(&message).unwrap(), 1 - to);
    }
    let outcome = format!("{refused} frames refused, ready at E2 {}", hosts[1].party.ready(ROLES));
    report("frames", &outcome, "43 frames refused, ready at E2 1");
}
