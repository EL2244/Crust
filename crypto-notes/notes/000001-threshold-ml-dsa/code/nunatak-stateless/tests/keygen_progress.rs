//! An honest coordinator ends the run beside requests of other senders, repeats, late requests and restarts.
mod by_hand;
mod common;

use by_hand::*;
use common::{coordinator_key, first_coordinator, last_step, named, restarting, taking_over};
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};

type Answer = Result<Vec<u8>, Abort>;
type Hook<'a> = dyn FnMut(usize, &[u8], &mut [Party]) -> Answer + 'a;

/// Drives a coordinator until it ends or its bound on rounds is met, and gives the rounds. The hook answers for
/// each party, and party 3 takes no delivery.
fn drive(c: &mut Coordinator, parties: &mut [Party], hook: &mut Hook) -> (Status, usize) {
    let mut rounds = 0;
    loop {
        match c.status() {
            Status::Going => {
                for (p, m) in c.requests() {
                    let reply = hook(p, &m, parties);
                    c.take(p, reply);
                }
                rounds += 1;
            }
            Status::Deliver => {
                for (p, m) in c.deliveries() {
                    let taken = if p == 3 { Err(Abort::Link) } else { parties[p].finish(&m) };
                    c.delivered(p, &common::names(&parties[p], &m), taken);
                }
            }
            status => return (status, rounds),
        }
    }
}

/// Parties 0, 1 and 2 hold one key, within a few rounds, and none of them is named.
fn ended(c: &Coordinator, parties: &[Party], outcome: (Status, usize)) {
    assert_eq!(outcome.0, Status::Done);
    assert!(outcome.1 <= 40, "{} rounds", outcome.1);
    assert_eq!(c.named()[..3], [false; 3]);
    let keys: Vec<Keys> = (0..3).map(|j| Keys::decode(&parties[j].stored().unwrap()).unwrap()).collect();
    assert!(keys.iter().all(|k| k.kd == keys[0].kd && k.pk == keys[0].pk));
}

/// Party 3 answers in part A alone.
fn quits_at_commit(p: usize, m: &[u8], parties: &mut [Party]) -> Answer {
    let early = matches!(last_step(m), Some(Request::Start | Request::Hellos(_) | Request::List { .. }));
    if p == 3 && !early { Err(Abort::Link) } else { parties[p].answer(m) }
}

#[test]
fn a_member_makes_no_mark_and_a_named_coordinator_does() {
    let s = Setup::new();
    let list = s.list(2, 3);
    let commit = |certificate| Request::Commit { certificate, opened: vec![0; VALUES], windows: vec![] };
    let mut parties = s.parties();
    let accepted = accepts(&s, &mut parties, &list, [0, 1, 3]).unwrap();
    let sigs: Signatures = (0..3).map(|k| ([0, 1, 3][k], accepted[k].0.clone())).collect();
    // Signed by a key that nobody named, by a named key on another list, and with two accepts.
    let unnamed = s.certify(&list, sigs.clone(), 9);
    let elsewhere = s.certify(&s.list(1, 3), sigs.clone(), 0);
    let short = s.certify(&list, sigs[..2].to_vec(), 0);
    let mut borrowed = s.certify(&list, sigs.clone(), 9);
    borrowed.as_mut().unwrap().key = coordinator_key(0).0;
    for bad in [unnamed, elsewhere, short, borrowed] {
        assert_eq!(ask(&mut parties[0], &commit(bad)).err(), Some(Abort::Order));
    }
    // With no certificate the party takes the step, and neither marks nor commits.
    assert!(matches!(ask(&mut parties[0], &commit(None)), Ok(Reply::Commit { sig: None, .. })));
    assert!(parties[0].disk().marked.is_none());
    let mut c = first_coordinator(&s.purpose);
    let outcome = drive(&mut c, &mut parties, &mut quits_at_commit);
    ended(&c, &parties, outcome);
    // A named coordinator's certificate makes the mark, also after it was replaced and the party restarted.
    let mut p = s.restart(0, &s.fresh(0));
    accept(&mut p, 0, &list, s.items(0), [0, 1, 3]).unwrap();
    let shown = commit(s.certify(&list, sigs, 0));
    assert!(matches!(ask(&mut p, &shown), Ok(Reply::Commit { sig: Some(_), .. })));
}

#[test]
fn a_members_identity_signature_is_no_certificate() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let list = s.list(2, 3);
    let lambda = seeds::list_digest(&pi, &list);
    let sigs: Signatures = (1..4)
        .map(|j| (j, seeds::sign(&s.secrets[j], &s.purpose.identities, &pi, j, b"accept", &lambda).unwrap()))
        .collect();
    let key = s.purpose.identities[3].clone();
    let names = [ext::identity_hash(&key)];
    let accept = Certificate { accepts: sigs.clone(), key: key.clone(), sig: sigs[2].1.clone() };
    assert!(!accept.valid(&s.purpose.identities, &pi, &names, &lambda));
    let true_one = Certificate::make(&pi, &lambda, sigs, &key, &s.secrets[3]).unwrap();
    assert!(true_one.valid(&s.purpose.identities, &pi, &names, &lambda));
    assert!(!true_one.valid(&s.purpose.identities, &pi, &[], &lambda));
}

/// The first coordinator reads rho and t with parties 0, 1 and 3, and is replaced. Before the requests of the new
/// one it sends party 1, or each party, a request that drops or moves its view.
#[test]
fn a_replaced_coordinator_does_not_stall_an_opened_key() {
    let s = Setup::new();
    let (list, who) = (s.list(0, 1), [0usize, 1, 3]);
    let windows = vec![window(0, [1, 2, 3]), window(1, [1, 2, 3])];
    let drops = [
        Request::Commit { certificate: None, opened: vec![7; VALUES], windows: vec![] },
        Request::Prove { opened: vec![7; VALUES], windows },
        Request::List { list: s.list(2, 3), deals: s.items(2), forwards: vec![], windows: vec![] },
    ];
    for (k, drop) in drops.iter().enumerate() {
        for (every, all) in [(1, false), (1, true), (2, true), (5, false), (usize::MAX, false)] {
            let mut parties = s.parties();
            let accepted = accepts(&s, &mut parties, &list, who).unwrap();
            let cubes = to_cubes(&s, &mut parties, &list, who, &accepted).unwrap();
            let t = to_key(&mut parties, who, &cubes).unwrap();
            let seen = interpolate(&who[..2], &[&t[0].0, &t[1].0], 0);
            let mut c = taking_over(&s.purpose, 1);
            let mut n = 0;
            let outcome = drive(&mut c, &mut parties, &mut |p, m, parties| {
                if p == 3 {
                    return Err(Abort::Link);
                }
                n += 1;
                if (all || p == 1) && (every == 1 || n % every == 0) {
                    let _ = parties[p].answer(&drop.encode());
                }
                parties[p].answer(m)
            });
            ended(&c, &parties, outcome);
            assert_eq!(c.published().unwrap().t, seen, "request {k}");
        }
    }
}

/// Party 3 falls silent at the proof, so the windows are cut anew. The network repeats each earlier request to
/// party 1, or the first request of a proof alone, before each later one.
#[test]
fn repeats_of_old_requests_do_not_stall_the_run() {
    let s = Setup::new();
    for (repeat, each) in [(true, false), (true, true), (false, false)] {
        let mut parties = s.parties();
        let mut c = first_coordinator(&s.purpose);
        let (mut old, mut quiet): (Vec<Vec<u8>>, bool) = (Vec::new(), false);
        let outcome = drive(&mut c, &mut parties, &mut |p, m, parties| {
            let prove = matches!(last_step(m), Some(Request::Prove { .. }));
            quiet = quiet || prove;
            if p == 3 && quiet {
                return Err(Abort::Link);
            }
            if p == 1 && repeat {
                for o in old.iter().rev() {
                    let _ = parties[1].answer(o);
                }
                if each || (prove && old.is_empty()) {
                    old.push(m.to_vec());
                }
            }
            parties[p].answer(m)
        });
        ended(&c, &parties, outcome);
    }
}

/// Party 2 deals late, and party 3 is silent from the list on. The first list, commit and proof requests to party 1
/// are late. It restarts once after its proof, and the late requests then put it on the coordinator's view again.
#[test]
fn late_requests_after_a_restart_do_not_stall_the_run() {
    let s = Setup::new();
    for arrive in [true, false] {
        let mut parties = s.parties();
        let mut c = first_coordinator(&s.purpose);
        let mut held: Vec<Vec<u8>> = Vec::new();
        let mut seen = [false; 3];
        let (mut missed, mut restarted, mut proved) = (false, false, false);
        let outcome = drive(&mut c, &mut parties, &mut |p, m, parties| {
            let step = last_step(m).unwrap();
            if p == 3 && !matches!(step, Request::Start | Request::Hellos(_)) {
                return Err(Abort::Link);
            }
            if p == 2 && matches!(step, Request::Hellos(_)) && !missed {
                missed = true;
                return Err(Abort::Link);
            }
            if p == 1 {
                let k = match &step {
                    Request::List { deals, .. } if deals.iter().all(|d| d.0.from != 2) => 0,
                    Request::Commit { .. } => 1,
                    Request::Prove { .. } => 2,
                    _ => 9,
                };
                if k < 3 && !seen[k] {
                    seen[k] = true;
                    held.push(m.to_vec());
                    return Err(Abort::Link);
                }
                if proved && !restarted {
                    restarted = true;
                    parties[1] = s.restart(1, &parties[1]);
                    for h in held.iter().filter(|_| arrive) {
                        let _ = parties[1].answer(h);
                    }
                }
                proved = proved || k == 2;
            }
            parties[p].answer(m)
        });
        assert!(restarted && seen == [true; 3]);
        ended(&c, &parties, outcome);
    }
}

#[test]
fn parties_that_restart_before_each_request_end_the_run() {
    let s = Setup::new();
    let mut parties = s.parties();
    let mut c = first_coordinator(&s.purpose);
    let outcome = drive(&mut c, &mut parties, &mut |p, m, parties| {
        parties[p] = s.restart(p, &parties[p]);
        quits_at_commit(p, m, parties)
    });
    ended(&c, &parties, outcome);
}

/// The coordinator restarts from its disk after a round, while the listed dealer 0 is corrupt and has fallen silent,
/// and the honest parties restart too. It keeps its list and signs no second certificate.
#[test]
fn a_coordinator_that_restarts_keeps_its_list_and_its_items() {
    let s = Setup::new();
    for after in 1..=9 {
        let mut parties = s.parties();
        let mut c = first_coordinator(&s.purpose);
        let mut disk = c.disk();
        for _ in 0..after {
            let requests = c.requests();
            disk = c.disk();
            for (p, m) in requests {
                // Of the requests of a commit, only that to party 1 arrives before the restart at this round.
                let commit = matches!(last_step(&m), Some(Request::Commit { .. }));
                let reply =
                    if commit && after == 4 && p != 1 { Err(Abort::Link) } else { parties[p].answer(&m) };
                c.take(p, reply);
            }
        }
        let marked = parties[1].disk().mark();
        let mut c = restarting(&s.purpose, 0, &disk).unwrap();
        for p in 1..4 {
            parties[p] = s.restart(p, &parties[p]);
        }
        let (mut rounds, mut next) = (0, 1);
        while matches!(c.status(), Status::Going | Status::Deliver) || next < 4 {
            // At the end the caller repairs each party that has not taken its delivery from this coordinator.
            if c.status() == Status::Done {
                assert!(!c.repair_due(next)[next] || c.repair(next));
                next += 1;
            }
            rounds += 1;
            assert!(rounds <= 40, "after {after}");
            for (p, m) in c.requests() {
                let reply = if p == 0 { Err(Abort::Link) } else { parties[p].answer(&m) };
                c.take(p, reply);
            }
            for (p, m) in c.deliveries() {
                let taken = if p == 0 { Err(Abort::Link) } else { parties[p].finish(&m) };
                c.delivered(p, &common::names(&parties[p], &m), taken);
            }
        }
        let key = c.published().unwrap().ready(&s.purpose);
        assert!(key.is_some(), "after {after}");
        for p in 1..4 {
            assert!(parties[p].published().unwrap().ready(&s.purpose) == key, "after {after}");
            assert!(parties[p].stored().is_some(), "after {after}");
            assert!(marked.is_none() || parties[p].disk().bound() == marked, "after {after}");
        }
    }
}

#[test]
fn a_coordinators_disk_is_whole_and_of_its_purpose() {
    let s = Setup::new();
    let mut parties = s.parties();
    let mut c = first_coordinator(&s.purpose);
    for _ in 0..5 {
        for (p, m) in c.requests() {
            let reply = parties[p].answer(&m);
            c.take(p, reply);
        }
    }
    let disk = c.disk();
    assert_eq!(restarting(&s.purpose, 0, &disk).unwrap().disk(), disk);
    for at in (0..disk.len()).step_by(1499).chain([disk.len() - 1]) {
        let mut bad = disk.clone();
        bad[at] ^= 4;
        assert_eq!(restarting(&s.purpose, 0, &bad).err(), Some(Abort::Key), "place {at}");
    }
    for n in [0, 131, 132, disk.len() - 1] {
        assert_eq!(restarting(&s.purpose, 0, &disk[..n]).err(), Some(Abort::Key), "length {n}");
    }
    let other = Purpose { task: b"another task".to_vec(), ..s.purpose.clone() };
    assert_eq!(restarting(&other, 0, &disk).err(), Some(Abort::Key));
}

#[test]
fn a_coordinator_needs_its_own_secret_and_a_purpose_of_this_version() {
    let s = Setup::new();
    let (key, secret) = coordinator_key(0);
    assert!(Coordinator::new(&s.purpose, &key, &secret, &[1; 32]).is_ok());
    assert_eq!(Coordinator::new(&s.purpose, &key, &coordinator_key(1).1, &[1; 32]).err(), Some(Abort::Key));
    let later = Purpose { rules: RULES + 1, ..s.purpose.clone() };
    assert_eq!(Coordinator::new(&later, &key, &secret, &[1; 32]).err(), Some(Abort::Key));
}

/// A party whose callers have not yet named the coordinator refuses its certificate, and commits once they have.
#[test]
fn a_party_commits_once_its_caller_names_the_coordinator() {
    let s = Setup::new();
    let mut parties = s.parties();
    parties[2] = Party::new(2, &s.purpose, &s.secrets[2], &[63; 32]).unwrap();
    let mut c = first_coordinator(&s.purpose);
    let mut refused = 0;
    let outcome = drive(&mut c, &mut parties, &mut |p, m, parties| {
        let reply = quits_at_commit(p, m, parties);
        if p == 2 && reply == Err(Abort::Order) {
            refused += 1;
            if refused == 3 {
                parties[2] = named(s.restart(2, &parties[2]));
            }
        }
        reply
    });
    assert_eq!(refused, 3);
    ended(&c, &parties, outcome);
}
