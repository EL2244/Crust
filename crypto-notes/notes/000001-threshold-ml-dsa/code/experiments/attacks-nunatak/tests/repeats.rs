//! A signer whose source and clock both repeat, as after a restored snapshot. The new process has no marks. The old
//! request returns, the dealer, which keeps nothing, gives its old message again, and the signer holds the old batch
//! once more, so it also stands for a copy that holds this batch.
use attacks_nunatak::bounds::sum;
use attacks_nunatak::frame::{self, Item, Kind};
use attacks_nunatak::group::{Host, ROLES, batch, generated, session};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::ring::{SET, quotient};
use attacks_nunatak::{judge, report, tops, turns};
use harness::seed::{Seeds, fixed};
use mldsa::encode::sig_decode;
use mldsa::sample::challenge;
use nunatak::engine::Plan;
use nunatak::keygen::Share;
use nunatak::party::Signed;
use rayon::prelude::*;

/// What repeats at a restart: the source, the clock. The last two are controls.
const EVENTS: [(&str, bool, bool); 3] =
    [("source and clock", true, true), ("source alone", true, false), ("clock alone", false, true)];

fn restart(host: &mut Host, share: &Share, source: bool, clock: bool) {
    host.restart(share);
    host.draw *= u64::from(!source);
    host.clock *= u64::from(!clock);
}

fn plan(count: usize) -> Plan {
    Plan { roles: ROLES, fresh: count, old: Vec::new(), attempts: (0..count).collect() }
}

#[test]
fn two_messages_2_of_one_attempt() {
    for (event, source, clock) in EVENTS {
        let mut counts = Vec::new();
        for name in ["attacks-nunatak/repeats/0", "attacks-nunatak/repeats/1", "attacks-nunatak/repeats/2"] {
            let seeds = Seeds::Fixed(name);
            let shares = generated(seeds);
            let (mut e1, mut e2, dealer) =
                (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
            let mut runs = Vec::new();
            for message in [b"one", b"two"] {
                let b = e1.batch_as_first(&mut e2, &dealer, &plan(16), &fixed(name, 0)).unwrap();
                let mut approval = e2.party.approve(ROLES, b"", message).unwrap();
                let shown = |t| tops::shown(&e1, &mut e2, &mut approval, &b, t, message).unwrap();
                runs.push((0..16).map(shown).collect::<Vec<tops::Shown>>());
                assert!(!approval.released());
                restart(&mut e2, &shares[1], source, clock);
            }
            let found = tops::key(&e1, &runs[0].iter().cloned().zip(runs[1].clone()).collect::<Vec<_>>());
            let key = judge::key(&e1.pk, found.as_ref().map(|f| &f.0[..]));
            counts.push(format!("{key} from {}", found.map_or(16, |f| f.1)));
        }
        let expected = match source && clock {
            true => "key from 6, key from 5, key from 6",
            false => "no key from 16, no key from 16, no key from 16",
        };
        report(&format!("E2 hit, E1 corrupt, {event}, attempts"), &counts.join(", "), expected);
    }
}

/// E1 opens the first attempt that E2 releases, and the same attempt again after the restart.
#[test]
fn two_releases_of_one_attempt() {
    for (event, source, clock) in EVENTS {
        let seeds = Seeds::Fixed("attacks-nunatak/repeats/second");
        let shares = generated(seeds);
        let (mut e1, mut e2, dealer) =
            (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
        let (mut names, mut releases, mut from) = (Vec::new(), Vec::new(), 0);
        for message in [b"one", b"two"] {
            let b = e1.batch_as_first(&mut e2, &dealer, &plan(32), &[5; 32]).unwrap();
            let mut approval = e2.party.approve(ROLES, b"", message).unwrap();
            for t in from..32 {
                let mut a = turns::start(&e1, &mut e2, &mut approval, &b, t, message).unwrap();
                let (psi, psi2, tag) = (a.at.psi[0].clone(), a.at.psi2[0].clone(), a.at.tag);
                if let Some(r) = a.open(&mut e2, &mut approval, &psi, &psi2, &tag).unwrap() {
                    releases.push((r.psi, a.at.c));
                    from = t;
                    break;
                }
            }
            names.push(b.sid);
            restart(&mut e2, &shares[1], source, clock);
        }
        let piece = quotient(&releases[0].0, &releases[1].0, 8, &releases[0].1, &releases[1].1).unwrap();
        let key = judge::key(&e1.pk, Some(&sum(&piece, &e1.s1[ROLES.a()], &e1.s1[ROLES.c()])));
        let expected = if source && clock { "key, same sid true" } else { "no key, same sid false" };
        let outcome = format!("{key}, same sid {}", names[0] == names[1]);
        report(&format!("E2 hit, E1 corrupt, {event}, two releases"), &outcome, expected);
    }
}

/// E2 rejects each opened attempt, so nothing is signed.
#[test]
fn two_messages_3_of_one_attempt() {
    for (event, source, clock) in EVENTS {
        let seeds = Seeds::Fixed("attacks-nunatak/repeats/first");
        let shares = generated(seeds);
        let (mut e1, mut e2, dealer) =
            (Host::start(&shares[0], seeds), Insider::new(&shares[1]), Host::start(&shares[2], seeds));
        let mut runs = Vec::new();
        for message in [b"one", b"two"] {
            let b = [e2.batch_as_second(&mut e1, &dealer, &plan(32), &[7; 32]).unwrap()];
            let mut seen = Vec::new();
            let end = |o: &mut turns::Opened| {
                seen.push((o.name.1, o.psi.clone(), o.at.c));
                o.attempt.reject()
            };
            assert_eq!(turns::serve(&e2, &b, &mut e1, message, |at| at.psi2[0].clone(), end), Ok(None));
            runs.push(seen);
            restart(&mut e1, &shares[0], source, clock);
        }
        let (mut pairs, mut keys) = (0, 0);
        for (t, psi, c) in &runs[0] {
            for (_, psi2, c2) in runs[1].iter().filter(|other| other.0 == *t) {
                let piece = quotient(psi, psi2, 8, c, c2).unwrap();
                let s1 = sum(&piece, &e2.s1[ROLES.b()], &e2.s1[ROLES.c()]);
                (pairs, keys) = (pairs + 1, keys + usize::from(judge::signs(&e2.pk, &s1)));
            }
        }
        let expected = if source && clock { "key from 3 of 3 pairs" } else { "key from 0 of 2 pairs" };
        report(
            &format!("E1 hit, E2 corrupt, {event}"),
            &format!("key from {keys} of {pairs} pairs"),
            expected,
        );
    }
}

/// s1 from two signatures on one nonce, as anyone can form it.
fn from_signatures(a: &[u8], b: &[u8]) -> Vec<u32> {
    let z = |sig| {
        let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(sig_decode(SET, sig, &mut z, &mut h));
        z.as_flattened().to_vec()
    };
    quotient(&z(a), &z(b), 1, &challenge(SET, a), &challenge(SET, b)).unwrap()
}

/// Nobody is corrupt and the network only carries. Each pair is one signature before a restart and one after it.
#[test]
fn two_signatures_after_both_signers_repeat() {
    let seeds = Seeds::Fixed("attacks-nunatak/repeats/both");
    let shares = generated(seeds);
    let pair = |start: u64, back: [bool; 2]| {
        let (mut hosts, mut signatures) = (Host::all(&shares, seeds), Vec::new());
        hosts.iter_mut().for_each(|h| (h.draw, h.clock) = (start, start));
        for message in [format!("one {start}"), format!("two {start}")] {
            batch(&mut hosts, plan(24)).unwrap();
            let mut approval = hosts[1].party.approve(ROLES, b"", message.as_bytes()).unwrap();
            let ended = session(&mut hosts, ROLES, &mut approval, message.as_bytes(), 1).unwrap();
            signatures.push(ended.signature?);
            for i in 0..2 {
                hosts[i].restart(&shares[i]);
                if back[i] {
                    (hosts[i].draw, hosts[i].clock) = (start, start);
                }
            }
        }
        Some(judge::signs(shares[0].pk(), &from_signatures(&signatures[0], &signatures[1])))
    };
    for (hit, back, count, expected) in [
        ("both signers", [true, true], 16, "key from 15 of 16 pairs"),
        ("E1 alone", [true, false], 4, "key from 0 of 4 pairs"),
        ("E2 alone", [false, true], 4, "key from 0 of 4 pairs"),
    ] {
        let pairs: Vec<bool> = (0..count).into_par_iter().filter_map(|i| pair(2 * i, back)).collect();
        let keys = pairs.iter().filter(|&&key| key).count();
        let outcome = format!("key from {keys} of {} pairs", pairs.len());
        report(&format!("{hit} hit, nobody corrupt"), &outcome, expected);
    }
}

/// The network replays the recorded messages of the good E1 to a twin of E2, under one consent that both processes
/// hold. It hands the opens of one frame to the twin in the other order.
#[test]
fn twins_of_the_second_signer_beside_a_good_first_signer() {
    let seeds = Seeds::Fixed("attacks-nunatak/repeats/twins");
    let shares = generated(seeds);
    let mut hosts = Host::all(&shares, seeds);
    let mut twin = Host::start(&shares[1], seeds);
    let sent = batch(&mut hosts, plan(32)).unwrap();
    assert_eq!(twin.join(ROLES, &sent[0]).unwrap(), sent[1]);
    for (i, message) in sent.iter().enumerate().skip(4).step_by(2) {
        assert_eq!(twin.party.exchange(message).unwrap().as_ref(), sent.get(i + 1));
    }
    let starts = hosts[0].party.sign(ROLES, b"", b"one", 32).unwrap();
    let mut other = twin.party.approve(ROLES, b"", b"two").unwrap();
    let refused = twin.party.cosign(&mut other, &starts).unwrap_err();
    let mut approvals = [&hosts[1], &twin].map(|h| h.party.approve(ROLES, b"", b"one").unwrap());
    let answers = hosts[1].party.cosign(&mut approvals[0], &starts).unwrap();
    assert_eq!(twin.party.cosign(&mut approvals[1], &starts).unwrap(), answers);
    let Ok(Signed::Send(opens)) = hosts[0].party.signing(&answers) else { panic!("E1 opens") };
    let turned: Vec<Item> = frame::read(&opens).into_iter().rev().collect();
    let mut ends = frame::read(&hosts[1].party.cosign(&mut approvals[0], &opens).unwrap());
    let from_twin =
        frame::read(&twin.party.cosign(&mut approvals[1], &frame::write(false, &turned)).unwrap());
    let second = from_twin.into_iter().find(|item| item.kind == Kind::Release).unwrap();
    let place = ends.iter().position(|item| item.number == second.number).unwrap();
    ends[place] = second;
    let releases = ends.iter().filter(|item| item.kind == Kind::Release).count();
    let Ok(Signed::Signature(sig)) = hosts[0].party.signing(&frame::write(false, &ends)) else { panic!() };
    assert!(harness::stock::verifies(shares[0].pk(), b"", b"one", &sig));
    let again = hosts[0].party.signing(&frame::write(false, &ends)).unwrap_err();
    let outcome =
        format!("releases {releases}, a second call {again:?}, starts on another message {refused:?}");
    report("E2 hit, E1 good", &outcome, "releases 2, a second call Order, starts on another message Mac");
}
