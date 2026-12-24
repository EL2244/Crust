//! The rules of key generation that guard a share or a key, each beside a twin that passes: a commit needs a
//! certificate of three accepts and a named coordinator, and a party commits to one list alone; the cubes open only after the party's own
//! check passes and on three commits; an opening needs MACs of two other parties; and the last delivery ends on
//! three final signatures. A driver runs the honest coordinator and lets a test change one request on its way, as a lying
//! coordinator would.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod lies;

use common::Ends;
use common::{COORDINATORS, certificate, first_coordinator, keygen_parties};
use harness::seed::Seeds;
use lies::{Lie, tell};
use nunatak_stateless::Abort;
use nunatak_stateless::engine::{self, Window};
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::key::VALUES;
use nunatak_stateless::keygen::seeds::{self, Header, Listed, Purpose};
use nunatak_stateless::keygen::wire::{Delivery, Reply, Request};

/// What one party was asked and what it answered.
type Exchange = (usize, Request, Result<Reply, Abort>);

/// The honest coordinator and four parties, run round by round.
struct Drive {
    purpose: Purpose,
    c: Coordinator,
    parties: Vec<Party>,
    log: Vec<Exchange>,
    delivered: Vec<(usize, Result<Vec<u8>, Abort>)>,
}

impl Drive {
    fn new(label: &'static str, lies: &[(usize, Lie)]) -> Drive {
        let (purpose, mut parties) = keygen_parties(Seeds::Fixed(label));
        for &(i, l) in lies {
            tell(&mut parties[i], l);
        }
        let c = first_coordinator(&purpose);
        Drive { purpose, c, parties, log: Vec::new(), delivered: Vec::new() }
    }

    /// One round, or the last delivery, with each request or delivery passed through change first. False at the end.
    fn step(&mut self, change: &mut dyn FnMut(usize, &mut Request, &mut Delivery)) -> bool {
        match self.c.status() {
            Status::Going => {
                for (p, m) in self.c.requests() {
                    let (at, mut r) = match Request::decode(&m).unwrap() {
                        Request::At { at, request } => (Some(at), *request),
                        r => (None, r),
                    };
                    let mut none = Delivery { finals: Vec::new(), given: Vec::new(), last: false };
                    match &mut r {
                        Request::Whole(steps) => steps.iter_mut().for_each(|s| change(p, s, &mut none)),
                        single => change(p, single, &mut none),
                    }
                    let sent = match at {
                        Some(at) => Request::At { at, request: Box::new(r.clone()) },
                        None => r.clone(),
                    };
                    let reply = self.parties[p].answer(&common::restamped(&m, &sent));
                    self.log.push((p, r, reply.clone().and_then(|b| Reply::decode_named(&b).map(|x| x.1))));
                    self.c.take(p, reply);
                }
                true
            }
            Status::Deliver => {
                for (p, m) in self.c.deliveries() {
                    let mut d = Delivery::decode(&m).unwrap();
                    change(p, &mut Request::Start, &mut d);
                    let out = self.parties[p].end(&d.encode());
                    self.c.delivered(p, &common::names(&self.parties[p], &m), out.clone().map(|_| ()));
                    self.delivered.push((p, out.map(|keys| keys.to_vec())));
                }
                true
            }
            _ => false,
        }
    }

    /// Runs to the end.
    fn run(&mut self, change: &mut dyn FnMut(usize, &mut Request, &mut Delivery)) {
        for _ in 0..200 {
            if !self.step(change) {
                return;
            }
        }
    }

    /// The reply of a party to the first request of a kind.
    fn reply(&self, party: usize, kind: fn(&Request) -> bool) -> &Result<Reply, Abort> {
        &self.log.iter().find(|(p, r, _)| *p == party && kind(r)).expect("a request of that kind").2
    }
}

fn no_change(_: usize, _: &mut Request, _: &mut Delivery) {}

fn is_commit(r: &Request) -> bool {
    matches!(r, Request::Commit { .. })
}

fn is_cubes(r: &Request) -> bool {
    matches!(r, Request::Cubes { .. })
}

fn is_key(r: &Request) -> bool {
    matches!(r, Request::Key { .. })
}

#[test]
fn a_commit_needs_three_accepts() {
    let mut d = Drive::new("keygen rules", &[]);
    d.run(&mut |p, r, _| {
        if let (1, Request::Commit { certificate: Some(c), .. }) = (p, r) {
            c.accepts.truncate(2);
        }
    });
    assert_eq!(d.reply(1, is_commit), &Err(Abort::Order));
    assert!(d.parties[1].disk().marked.is_none());
    assert!(matches!(d.reply(2, is_commit), Ok(Reply::Commit { sig: Some(_), .. })));
    assert_eq!(d.c.status(), Status::Done);
}

#[test]
fn a_commit_needs_the_signature_of_a_named_coordinator_on_this_list() {
    // Party 1 is shown the true accepts under another signature: of a named coordinator or of one that is not named,
    // on this list or on another, or with the key of one and the signature of another.
    let cases = [
        (1, true, false, true),
        (COORDINATORS, true, false, false),
        (1, false, false, false),
        (1, true, true, false),
    ];
    for (signer, same, swapped, holds) in cases {
        let mut d = Drive::new("keygen rules", &[]);
        let pi = d.purpose.digest();
        let mut lambda = [0; 64];
        d.run(&mut |p, r, _| match r {
            Request::List { list, .. } => lambda = seeds::list_digest(&pi, list),
            Request::Commit { certificate: Some(c), .. } if p == 1 => {
                let key = c.key.clone();
                *c = certificate(&pi, &if same { lambda } else { [7; 64] }, c.accepts.clone(), signer);
                if swapped {
                    c.key = key;
                }
            }
            _ => {}
        });
        assert_eq!(d.reply(1, is_commit).is_ok(), holds, "{signer} {same} {swapped}");
        assert_eq!(d.parties[1].disk().marked.is_some(), holds);
    }
}

#[test]
fn the_cubes_open_on_three_commits_alone() {
    let mut d = Drive::new("keygen rules", &[]);
    d.run(&mut |p, r, _| {
        if let (3, Request::Cubes { commits, .. }) = (p, r) {
            commits.truncate(2);
        }
    });
    assert_eq!(d.reply(3, is_cubes), &Err(Abort::Order));
    assert!(matches!(d.reply(0, is_cubes), Ok(Reply::Vector { .. })));
}

#[test]
fn an_opening_needs_macs_of_two_other_parties() {
    let mut d = Drive::new("keygen rules", &[]);
    d.run(&mut |p, r, _| {
        if let (2, Request::Key { vector, .. }) = (p, r) {
            vector.1[7] = (vector.1[7] + 1) % 8_380_417;
        }
    });
    assert_eq!(d.reply(2, is_key), &Err(Abort::Tag));
    assert!(matches!(d.reply(1, is_key), Ok(Reply::Vector { .. })));
}

#[test]
fn the_last_delivery_ends_on_three_final_signatures_with_the_partys_own() {
    // Party 0 is shown its own signature and one more, and party 1 those of two others.
    let mut d = Drive::new("keygen rules", &[]);
    d.run(&mut |p, _, delivery| match p {
        0 => delivery.finals.retain(|s| s.0 == 0 || s.0 == 3),
        1 => delivery.finals.retain(|s| s.0 >= 2),
        _ => {}
    });
    let first = |party| d.delivered.iter().find(|x| x.0 == party).unwrap().1.clone();
    assert_eq!(first(0), Err(Abort::Order));
    assert!(d.parties[0].stored().is_none());
    assert!(first(1).is_ok());
}

/// The ends and commits that the honest coordinator gathered, and a request of the cubes for party me from them.
fn cubes_for(d: &Drive, me: usize) -> Request {
    let mut commits = Vec::new();
    let mut ends = Vec::new();
    for (p, _, reply) in &d.log {
        match reply {
            Ok(Reply::Commit { sig: Some(sig), .. })
                if commits.len() < 3 && !commits.iter().any(|c: &(usize, Vec<u8>)| c.0 == *p) =>
            {
                commits.push((*p, sig.clone()))
            }
            Ok(Reply::Ends { ends: e, tags }) if *p != me => ends.push((*p, e.clone(), tags[me])),
            _ => {}
        }
    }
    Request::Cubes { commits, ends }
}

#[cfg(feature = "cheat")]
#[test]
fn the_cubes_wait_for_the_check() {
    // A prover whose share of a cube is false holds a proof that fits its points and fails the check. The honest
    // coordinator names it; a lying one asks for the cubes anyway, and an honest party refuses them.
    for (lie, refused) in [(None, false), (Some(Lie::FalseShare(2)), true)] {
        let lies: Vec<(usize, Lie)> = lie.into_iter().map(|l| (0, l)).collect();
        let mut d = Drive::new("keygen check", &lies);
        while !d.log.iter().any(|(_, r, _)| matches!(r, Request::Ends { .. })) {
            assert!(d.step(&mut no_change));
        }
        let request = cubes_for(&d, 1);
        let reply = d.parties[1].answer(&request.encode());
        if refused {
            assert_eq!(reply, Err(Abort::Proof));
        } else {
            assert!(matches!(Reply::decode_named(&reply.unwrap()).map(|x| x.1), Ok(Reply::Vector { .. })));
        }
    }
}

#[test]
fn a_party_commits_to_one_list() {
    // After a commit to the first list, a second list that the party accepts draws no commit from it; a party that
    // holds no mark commits to the second list.
    let mut d = Drive::new("keygen marks", &[]);
    while !d.log.iter().any(|(_, r, _)| is_commit(r)) {
        assert!(d.step(&mut no_change));
    }
    let mut dealings: Vec<Header> = Vec::new();
    let mut items = vec![Vec::new(); 4];
    for (_, _, reply) in &d.log {
        if let Ok(Reply::Deal(x)) = reply {
            dealings.push(x.header.clone());
            for it in &x.items {
                items[it.to].push((x.header.clone(), it.clone()));
            }
        }
    }
    dealings.sort_by_key(|h| h.from);
    let second: Listed = vec![dealings[2].clone(), dealings[3].clone()];
    let windows: Vec<Window> = engine::windows_for(&[0, 1, 2, 3], &[VALUES]);
    let mut accepts = Vec::new();
    for j in 0..4 {
        let list = Request::List {
            list: second.clone(),
            deals: items[j].clone(),
            forwards: Vec::new(),
            windows: windows.clone(),
        };
        match Reply::decode_named(&d.parties[j].answer(&list.encode()).unwrap()).unwrap().1 {
            Reply::Accept { sig, .. } => accepts.push((j, sig)),
            other => panic!("an accept of the second list, not {other:?}"),
        }
    }
    accepts.truncate(3);
    let pi = d.purpose.digest();
    let certificate = Some(certificate(&pi, &seeds::list_digest(&pi, &second), accepts, 0));
    let mut cubes_windows = windows.clone();
    for w in &mut cubes_windows {
        w.segment = 1;
    }
    let commit = Request::Commit { certificate, opened: vec![0; VALUES], windows: cubes_windows };
    // It still sends its points of the second list's cubes, and withholds its signature.
    match Reply::decode_named(&d.parties[0].answer(&commit.encode()).unwrap()).unwrap().1 {
        Reply::Commit { sig, .. } => assert!(sig.is_none(), "no commit to a second list"),
        other => panic!("points with no commit, not {other:?}"),
    }
    let mut fresh = Drive::new("keygen marks", &[]);
    let list = Request::List { list: second.clone(), deals: items[0].clone(), forwards: Vec::new(), windows };
    assert!(fresh.parties[0].answer(&list.encode()).is_ok());
    match Reply::decode_named(&fresh.parties[0].answer(&commit.encode()).unwrap()).unwrap().1 {
        Reply::Commit { sig, .. } => assert!(sig.is_some(), "a party with no mark commits"),
        other => panic!("a commit, not {other:?}"),
    }
    let (first, other) = (d.parties[0].disk().mark(), fresh.parties[0].disk().mark());
    assert_eq!(other, Some(seeds::list_digest(&pi, &second)));
    assert!(first.is_some() && first != other);
}

#[test]
fn a_party_refuses_another_proof_under_its_own_name() {
    let mut d = Drive::new("keygen rules", &[]);
    let mut other = None;
    d.run(&mut |p, r, _| {
        if let Request::Ends { proofs } = r {
            if p == 2 && other.is_none() {
                other = Some(proofs[0].1.clone());
            }
            if p == 3
                && let Some(o) = &other
            {
                for k in 0..proofs.len() {
                    if proofs[k].0 == 3 {
                        proofs[k].1 = o.clone();
                    }
                }
            }
        }
    });
    assert_eq!(d.reply(3, |r| matches!(r, Request::Ends { .. })), &Err(Abort::Order));
    assert!(matches!(d.reply(2, |r| matches!(r, Request::Ends { .. })), Ok(Reply::Ends { .. })));
}
