//! Limits of signing that hold under all rules: what the network, a corrupt dealer or a corrupt E2 can stop, use up
//! or blur. A call of abandon is the caller's timeout.
use attacks_nunatak::bounds::sum;
use attacks_nunatak::frame::{self, Item, Kind};
use attacks_nunatak::group::{Host, ROLES, batch, formatted, generated, session};
use attacks_nunatak::insider::{Insider, in_range, opened, window};
use attacks_nunatak::report;
use harness::seed::Seeds;
use nunatak::engine::{self, Plan};
use nunatak::keygen::Share;
use nunatak::party::{Approval, Signed};
use nunatak::{Abort, hash};

fn plan(count: usize) -> Plan {
    Plan { roles: ROLES, fresh: count, old: Vec::new(), attempts: (0..count).collect() }
}

fn group(name: &'static str) -> (Vec<Share>, Vec<Host>) {
    let shares = generated(Seeds::Fixed(name));
    let hosts = Host::all(&shares, Seeds::Fixed(name));
    (shares, hosts)
}

fn approval(hosts: &[Host], message: &[u8]) -> Approval {
    hosts[1].party.approve(ROLES, b"", message).unwrap()
}

fn ready(hosts: &[Host]) -> String {
    format!("ready at E1 {}, at E2 {}", hosts[0].party.ready(ROLES), hosts[1].party.ready(ROLES))
}

/// Runs a session up to the first frame of E1 that opens an attempt, and gives this frame.
fn until_open(hosts: &mut [Host], under: &mut Approval, message: &[u8], width: usize) -> Vec<u8> {
    let mut sent = hosts[0].party.sign(ROLES, b"", message, width).unwrap();
    while frame::read(&sent).iter().all(|item| item.kind != Kind::Open) {
        let reply = hosts[1].party.cosign(under, &sent).unwrap();
        let Ok(Signed::Send(next)) = hosts[0].party.signing(&reply) else { panic!("an attempt opens") };
        sent = next;
    }
    sent
}

fn free(hosts: &[Host]) -> String {
    let at = |i: usize| hosts[i].party.plan(ROLES, 8).old.len();
    format!("free nonces at E1 {}, at E2 {}", at(0), at(1))
}

/// Two attempts wait on each of eight nonces, and E1 starts one on each. The counts are read before any timeout, and
/// at E2 again after its timeout.
#[test]
fn one_changed_byte_drops_every_attempt_in_flight() {
    for (change, expected) in [
        (0, "Ok(()); ready at E1 6, at E2 8"),
        (1, "Err(Mac), again Err(Order); ready at E1 0, at E2 8; after the timeout of E2 0"),
    ] {
        let (_, mut hosts) = group("attacks-nunatak/stalls/byte");
        batch(&mut hosts, Plan { attempts: (0..16).map(|t| t % 8).collect(), ..plan(8) }).unwrap();
        let mut under = approval(&hosts, b"m");
        let starts = hosts[0].party.sign(ROLES, b"", b"m", 8).unwrap();
        let answers = hosts[1].party.cosign(&mut under, &starts).unwrap();
        let mut items = frame::read(&answers);
        items[0].message[0] ^= change;
        let taken = hosts[0].party.signing(&frame::write(false, &items)).map(|_| ());
        let mut outcome = format!("{taken:?}; {}", ready(&hosts));
        if taken.is_err() {
            let (again, held) = (hosts[0].party.signing(&answers).map(|_| ()), ready(&hosts));
            hosts[1].party.abandon();
            let after = hosts[1].party.ready(ROLES);
            outcome = format!("{taken:?}, again {again:?}; {held}; after the timeout of E2 {after}");
        }
        report(&format!("eight starts, changed bytes {change}"), &outcome, expected);
    }
}

/// The network takes one close out of a frame, and E2 times out on that attempt.
#[test]
fn a_nonce_free_at_the_first_signer_and_spent_at_the_second_fails_the_next_plan() {
    for (lost, expected) in [
        (0, "free nonces at E1 6, at E2 6; next batch Ok(()), ready at E1 8, at E2 8"),
        (1, "free nonces at E1 6, at E2 5; next batch Err(Order), free nonces at E1 0, at E2 5"),
    ] {
        let (_, mut hosts) = group("attacks-nunatak/stalls/byte");
        batch(&mut hosts, plan(8)).unwrap();
        let mut under = approval(&hosts, b"m");
        let starts = hosts[0].party.sign(ROLES, b"", b"m", 8).unwrap();
        let answers = hosts[1].party.cosign(&mut under, &starts).unwrap();
        let Ok(Signed::Send(next)) = hosts[0].party.signing(&answers) else { panic!("E1 goes on") };
        let mut items = frame::read(&next);
        let close = items.iter().position(|item| item.kind == Kind::Close).unwrap();
        items.drain(close..close + lost);
        hosts[1].party.cosign(&mut under, &frame::write(false, &items)).unwrap();
        hosts.iter_mut().for_each(|h| h.party.abandon());
        let (before, next) = (free(&hosts), hosts[0].party.plan(ROLES, 8));
        let ran = batch(&mut hosts, next).map(|_| ());
        hosts[0].party.abandon();
        let after = if ran.is_ok() { ready(&hosts) } else { free(&hosts) };
        report(&format!("closes lost {lost}"), &format!("{before}; next batch {ran:?}, {after}"), expected);
    }
}

/// Two attempts wait on one nonce and one on another. E1 starts the first, and both signers time out.
#[test]
fn a_lost_start_leaves_the_attempt_at_the_second_signer() {
    for (lost, expected) in [
        (false, "ready at E1 2, at E2 2; after the timeouts ready at E1 1, at E2 1; after a discard 0 and 0"),
        (true, "ready at E1 2, at E2 3; after the timeouts ready at E1 1, at E2 3; after a discard 0 and 0"),
    ] {
        let (_, mut hosts) = group("attacks-nunatak/stalls/start");
        batch(&mut hosts, Plan { attempts: vec![0, 0, 1], ..plan(2) }).unwrap();
        let (start, mut under) = (hosts[0].party.sign(ROLES, b"", b"m", 1).unwrap(), approval(&hosts, b"m"));
        if !lost {
            hosts[1].party.cosign(&mut under, &start).unwrap();
        }
        let before = ready(&hosts);
        hosts.iter_mut().for_each(|h| h.party.abandon());
        let after = ready(&hosts);
        hosts.iter_mut().for_each(|h| h.party.discard(ROLES));
        let left = format!("{} and {}", hosts[0].party.ready(ROLES), hosts[1].party.ready(ROLES));
        let outcome = format!("{before}; after the timeouts {after}; after a discard {left}");
        report(&format!("start lost {lost}"), &outcome, expected);
    }
}

#[test]
fn a_lost_last_body_leaves_a_batch_at_the_first_signer_alone() {
    for (fate, expected) in [
        ("taken", "ready at E1 24, at E2 24; signed Ok(true)"),
        ("lost", "ready at E1 24, at E2 0; signed Err(Order)"),
        ("changed", "ready at E1 24, at E2 0; signed Err(Order)"),
    ] {
        let (_, mut hosts) = group("attacks-nunatak/stalls/last");
        let begin = hosts[0].begin(plan(24)).unwrap();
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let request = hosts[0].party.ask(&answer).unwrap();
        let reply = hosts[2].party.deal(ROLES, &request).unwrap();
        let mut message = hosts[0].party.dealt(&reply).unwrap();
        while hosts[0].party.awaits_reply() {
            let body = hosts[1].party.exchange(&message).unwrap().unwrap();
            message = hosts[0].party.exchange(&body).unwrap().unwrap();
        }
        message[0] ^= u8::from(fate == "changed");
        match fate {
            "taken" => assert_eq!(hosts[1].party.exchange(&message), Ok(None)),
            "changed" => assert_eq!(hosts[1].party.exchange(&message), Err(Abort::Mac)),
            _ => hosts[1].party.abandon(),
        }
        let (held, mut under) = (ready(&hosts), approval(&hosts, b"m"));
        let ended = session(&mut hosts, ROLES, &mut under, b"m", 1).map(|s| s.signature.is_some());
        report(&format!("last body {fate}"), &format!("{held}; signed {ended:?}"), expected);
    }
}

/// One item behind an open that passes, or a dropped release. The network cannot tell which open passes, so it plays
/// on each frame with an open, and the judge ends the play when the approval is used up.
#[test]
fn the_network_uses_up_an_approval_with_no_signature() {
    for (play, expected) in [
        ("nothing", "last reply Ok(()), signed true, a new session Err(Order)"),
        ("an item added", "last reply Err(Order), signed false, a new session Err(Order)"),
        ("the release dropped", "last reply Ok(()), signed false, a new session Err(Order)"),
    ] {
        let (_, mut hosts) = group("attacks-nunatak/stalls/approval");
        batch(&mut hosts, plan(48)).unwrap();
        let (mut under, mut signed, mut last) = (approval(&hosts, b"m"), false, Ok(()));
        while !under.released() {
            let mut items = frame::read(&until_open(&mut hosts, &mut under, b"m", 1));
            if play == "an item added" {
                items.push(Item::at(Kind::Close, 999, vec![0; 32]));
            }
            let reply = hosts[1].party.cosign(&mut under, &frame::write(false, &items));
            last = reply.clone().map(|_| ());
            let dropped =
                |reply: &[u8]| play == "the release dropped" && frame::read(reply)[0].kind == Kind::Release;
            if let Some(reply) = reply.ok().filter(|reply| !dropped(reply)) {
                signed = matches!(hosts[0].party.signing(&reply), Ok(Signed::Signature(_)));
            }
            hosts.iter_mut().for_each(|h| h.party.abandon());
        }
        let again = session(&mut hosts, ROLES, &mut under, b"m", 1).map(|s| s.signature.is_some());
        let outcome = format!("last reply {last:?}, signed {signed}, a new session {again:?}");
        report(&format!("approval, {play}"), &outcome, expected);
    }
}

/// E1 takes the release. To the caller of E2 the approval looks as after a dropped release, so it approves again.
#[test]
fn a_new_approval_gives_a_second_signature() {
    let (shares, mut hosts) = group("attacks-nunatak/stalls/again");
    batch(&mut hosts, plan(48)).unwrap();
    let mut signatures = Vec::new();
    for _ in 0..2 {
        let mut under = approval(&hosts, b"m");
        signatures.extend(session(&mut hosts, ROLES, &mut under, b"m", 1).unwrap().signature);
        assert!(under.released());
    }
    signatures.retain(|sig| harness::stock::verifies(shares[0].pk(), b"", b"m", sig));
    signatures.dedup();
    report("two approvals of one message", &format!("signatures {}", signatures.len()), "signatures 2");
}

/// A batch names six old nonces, and the network changes a byte in the second message of E1. E2 drops them at once.
#[test]
fn one_changed_byte_ends_a_batch_and_drops_its_old_nonces() {
    for (change, expected) in
        [(0, "Ok(()); ready at E1 8, at E2 8"), (1, "Err(Mac); free nonces at E1 6, at E2 0")]
    {
        let (_, mut hosts) = group("attacks-nunatak/stalls/byte");
        batch(&mut hosts, plan(8)).unwrap();
        let mut under = approval(&hosts, b"m");
        session(&mut hosts, ROLES, &mut under, b"m", 8).unwrap();
        let next = hosts[0].party.plan(ROLES, 8);
        assert_eq!(next.old.len(), 6);
        let begin = hosts[0].begin(next).unwrap();
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let request = hosts[0].party.ask(&answer).unwrap();
        let reply = hosts[2].party.deal(ROLES, &request).unwrap();
        let (mut next, mut count) = (hosts[0].party.dealt(&reply).map(Some), 0);
        while let Ok(Some(mut message)) = next {
            message[0] ^= if count == 2 { change } else { 0 };
            (next, count) = (hosts[1 - count % 2].party.exchange(&message), count + 1);
        }
        let held = if next.is_ok() { ready(&hosts) } else { free(&hosts) };
        report(
            &format!("batch, changed bytes {change}"),
            &format!("{:?}; {held}", next.map(|_| ())),
            expected,
        );
    }
}

/// The dealer flips the lowest bit of a value of each nonce tag in its part for E1, under its own pad and MAC.
#[test]
fn false_tags_of_the_dealer_end_attempts_of_honest_signers() {
    for (change, expected) in
        [(0, "ready at E1 24, at E2 24; signed Ok(true)"), (1, "ready at E1 24, at E2 24; signed Err(Tag)")]
    {
        let (shares, mut hosts) = group("attacks-nunatak/stalls/tags");
        let dealer = Insider::new(&shares[2]);
        let begin = hosts[0].begin(plan(24)).unwrap();
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let request = hosts[0].party.ask(&answer).unwrap();
        let (mut one, two) = engine::dealer(&dealer.keys(), &request).unwrap();
        let (sid, end) = (hash::sid(&request[..request.len() - 64]), one.len() - 32);
        for t in 0..24 {
            one[end - 86 * t - 54] ^= change;
        }
        let mut link = [0; 32];
        hash::stream(&dealer.pair[ROLES.a()], &sid, b"nunatak/link-mac", 0).squeeze(&mut link);
        let mac = hash::mac(&link, b"nunatak/dealer", &one[..end]);
        one[end..].copy_from_slice(&mac);
        let reply = [&(one.len() as u32).to_le_bytes()[..], &one, &two].concat();
        let (mut next, mut to) = (Some(hosts[0].party.dealt(&reply).unwrap()), 1);
        while let Some(message) = next {
            (next, to) = (hosts[to].party.exchange(&message).unwrap(), 1 - to);
        }
        let (held, mut under) = (ready(&hosts), approval(&hosts, b"m"));
        let ended = session(&mut hosts, ROLES, &mut under, b"m", 1).map(|s| s.signature.is_some());
        report(&format!("changed tags {change}"), &format!("{held}; signed {ended:?}"), expected);
    }
}

#[test]
fn a_corrupt_second_signer_releases_two_attempts_in_one_frame() {
    for (play, expected) in [
        ("in order", "signature of release 2, again Err(Order)"),
        ("frame reversed", "signature of release 1, again Err(Order)"),
        ("a false tag on release 1", "Tag, again Err(Order)"),
    ] {
        let (shares, mut hosts) = group("attacks-nunatak/stalls/two");
        let mut e2 = Insider::new(&shares[1]);
        let (first, rest) = hosts.split_at_mut(1);
        let b = e2.batch_as_second(&mut first[0], &rest[1], &plan(32), &[3; 32]).unwrap();
        let (mut live, mut answers) = (Vec::new(), Vec::new());
        for (at, item) in frame::read(&hosts[0].party.sign(ROLES, b"", b"m", 32).unwrap()).iter().enumerate()
        {
            let mut attempt = e2.attempt(&b, item.number as usize, &formatted(b"m"));
            let challenged = attempt.challenged(&item.message);
            answers.push(Item::at(Kind::Answer, at, attempt.answer(&challenged.psi2[0])));
            live.push((attempt, challenged));
        }
        let Ok(Signed::Send(opens)) = hosts[0].party.signing(&frame::write(false, &answers)) else {
            panic!()
        };
        let (mut ends, mut released) = (Vec::new(), Vec::new());
        for item in frame::read(&opens).iter().filter(|item| item.kind == Kind::Open) {
            let (attempt, at) = &mut live[item.number as usize];
            attempt.took(&item.message);
            let (psi, psi2) = opened(&item.message);
            let (psi, psi2) = (sum(&psi, &at.psi[0], &at.psi[1]), sum(&psi2, &at.psi2[0], &at.psi2[1]));
            ends.push(if window(&psi2, &psi2, &at.w1, &at.ct0) && in_range(&psi) && released.len() < 2 {
                let tag = if released.is_empty() && play.starts_with("a false") { [0; 9] } else { at.tag };
                released.push(at.c_tilde);
                Item::at(Kind::Release, item.number as usize, attempt.release(&at.psi[0], &at.psi2[0], &tag))
            } else {
                Item::at(Kind::Reject, item.number as usize, attempt.reject())
            });
        }
        assert_eq!(released.len(), 2);
        if play == "frame reversed" {
            ends.reverse();
        }
        let ended = match hosts[0].party.signing(&frame::write(false, &ends)) {
            Ok(Signed::Signature(sig)) if harness::stock::verifies(&e2.pk, b"", b"m", &sig) => {
                format!(
                    "signature of release {}",
                    released.iter().position(|c| c[..48] == sig[..48]).unwrap() + 1
                )
            }
            other => format!("{:?}", other.unwrap_err()),
        };
        let again = hosts[0].party.signing(&frame::write(false, &ends)).map(|_| ());
        report(&format!("two releases, {play}"), &format!("{ended}, again {again:?}"), expected);
    }
}
