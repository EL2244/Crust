//! A party that ends with no key tags of its honest givers stays named for repair. Party 3 is silent but for one
//! hello, the coordinator restarts once, and party 1 misses each request to deal. From the repair of party 3 on, all honest
//! answers come in time, and party 1's dealing in that repair ends the exchange of parts. Plays with a foreign
//! request of repair and random plays follow.
mod common;
mod drive;

use drive::*;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator as Signing, Status as Signed};
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::seeds::{Header, Item};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::party::Party as Signer;

/// The play up to the repair of party 3, in which party 3 says hello if hello holds.
fn play(hello: bool) -> Drive {
    let mut d = Drive::new(&[]);
    while d.c.status() == Status::Going {
        d.step(&mut dropping(|p, _| p == 3));
    }
    assert_eq!(d.c.status(), Status::Deliver);
    d.restart_coordinator();
    d.run(&mut dropping(|p, _| p == 3));
    assert_eq!(d.c.status(), Status::Done);
    for l in 0..3 {
        assert!(d.c.owes_repair(l) && d.c.repair(l));
        d.run(&mut dropping(|p, q| p == 3 || (p == 1 && matches!(q, Request::Hellos(_)))));
    }
    assert!(d.c.owes_repair(1) && d.c.owes_repair(3) && d.c.repair(3));
    d.run(&mut dropping(move |p, q| p == 3 && !(hello && *q == Request::Start)));
    d
}

/// Whether party 1 holds the set of giver 0 about party 2.
fn holds_set(d: &Drive) -> bool {
    let keys = Keys::decode(&d.parties[1].stored().expect("stored keys")).unwrap();
    !keys.key_tags[2][0].is_empty()
}

/// Three passes of a signing in which party 3 is silent: whether it signs, and how often party 1 refuses with Key.
fn sign(d: &Drive) -> (bool, usize) {
    let mut signers: Vec<Signer> =
        (0..3).map(|i| Signer::decode(&d.parties[i].stored().unwrap()).unwrap()).collect();
    let (pk, kd) = (signers[0].keys().pk.clone(), signers[0].keys().kd);
    let c = Signing::new(&pk, kd, b"", b"m", &[9; 32], 1, 1, 0, 2, common::four_triples());
    let mut c = c.unwrap().with_passes(3);
    while *c.status() == Signed::Going {
        for (p, m) in c.requests() {
            let answer = if p < 3 { signers[p].answer(&m, b"", b"m") } else { Err(Abort::Link) };
            c.take(p, &m, answer);
        }
    }
    let refused = c.refusals().iter().filter(|r| **r == (1, Abort::Key)).count();
    (*c.status() != Signed::Failed, refused)
}

#[test]
fn a_party_with_no_key_tags_stays_named_for_repair() {
    let mut d = play(true);
    let (signs, refused) = sign(&d);
    assert!(!holds_set(&d) && !signs && refused >= 3, "signs {signs}, refusals {refused}");
    assert!(d.c.owes_repair(1));
    must(d.settle(3, &mut dropping(|p, _| p == 3)));
    assert!(holds_set(&d) && sign(&d).0);
    assert_eq!([0, 1, 2].map(|i| d.c.owes_repair(i)), [false; 3]);
}

/// The twin: with no hello of party 3, the exchange of parts stays due.
#[test]
fn with_no_hello_the_party_stays_named_for_repair() {
    let d = play(false);
    assert!(!holds_set(&d) && d.c.owes_repair(1));
}

/// The deals that party p was handed with its first list.
fn first_deals(d: &Drive, p: usize) -> Vec<(Header, Item)> {
    let found = d.log.iter().find_map(|(q, r, _)| match r {
        Request::List { deals, .. } if *q == p => Some(deals.clone()),
        _ => None,
    });
    found.expect("a list")
}

/// The deals of these dealers to the present hello of party p, which anyone can ask for.
fn deals_to(parties: &mut [Party], p: usize, from: &[usize]) -> Vec<(Header, Item)> {
    let reply = |p: &mut Party, r: Request| Reply::decode_named(&p.answer(&r.encode()).unwrap()).unwrap().1;
    let Reply::Hello(h) = reply(&mut parties[p], Request::Start) else { panic!("a hello") };
    let deal = |&i: &usize| match reply(&mut parties[i], Request::Hellos(vec![h.clone()])) {
        Reply::Deal(x) => (x.header.clone(), x.items[0].clone()),
        _ => panic!("a dealing"),
    };
    from.iter().map(deal).collect()
}

/// Party 0 sends party p a request of repair with these deals, formed from public values.
fn foreign_repair(parties: &mut [Party], p: usize, deals: Vec<(Header, Item)>) {
    let shown = [0, 1].map(|i| parties[i].disk().last.as_ref().unwrap().finals[0].clone()).to_vec();
    let disk = parties[0].disk();
    let (committed, last) = (disk.committed.as_ref().unwrap(), disk.last.as_ref().unwrap());
    let request = Request::Repair {
        list: committed.list.clone(),
        deals,
        forwards: Vec::new(),
        replies: last.replies.clone(),
        finals: shown,
        commits: committed.commits.clone(),
    };
    let reply = parties[p].answer(&request.encode()).unwrap();
    assert!(matches!(Reply::decode_named(&reply).unwrap().1, Reply::Final { .. }));
}

/// Party 2 loses its writes or draws anew, gets a final state from party 0 with too few parts or under a hello that
/// the coordinator has not seen, and misses one request of its own repair. It then takes a delivery in the repair of
/// party 0.
#[test]
fn a_repair_that_was_cut_short_stays_due_after_another_delivery() {
    for draws in [false, true] {
        let mut d = Drive::new(&[]);
        d.deaf = Some(0);
        d.run(&mut ask);
        let mut deals = first_deals(&d, 2);
        deals.retain(|x| x.0.from != 3);
        if draws {
            redraw(&d.purpose, 2, 1, 77, &mut d.parties);
            deals = deals_to(&mut d.parties, 2, &[0, 1, 3]);
        } else {
            lose(&d.purpose, 2, &mut d.parties);
        }
        foreign_repair(&mut d.parties, 2, deals);
        assert!(d.c.repair(2));
        d.run(&mut dropping(|p, q| p == 2 && *q == Request::Start));
        assert!(d.c.repair(0));
        d.run(&mut ask);
        assert!(d.judge(0).is_err() && d.c.owes_repair(2));
        must(d.settle(0, &mut ask));
    }
}

/// Party 3 draws anew, its repair is cut short, and the coordinator restarts. Party 0 gives it a final state with the
/// parts of parties 0 and 1 alone, so that it can sign the key under a hello that the coordinator has not seen. This
/// comes after its marks, or before them while it misses each request for its hello.
#[test]
fn a_restart_hides_no_new_draw() {
    for early in [false, true] {
        let mut d = Drive::new(&[]);
        d.lose = [(99, Abort::Link); 4];
        d.run(&mut ask);
        d.lose = [(0, Abort::Link); 4];
        redraw(&d.purpose, 3, 1, 77, &mut d.parties);
        assert!(d.c.repair(3));
        d.run(&mut dropping(|p, q| p == 3 && *q == Request::Start));
        d.restart_coordinator();
        d.deaf = Some(0);
        let mut sent = false;
        d.run(&mut |p, m, parties| {
            let q = bare(m)?;
            if p == 3 && (early || q != Request::Marks) && !std::mem::replace(&mut sent, true) {
                let deals = deals_to(parties, 3, &[0, 1]);
                foreign_repair(parties, 3, deals);
            }
            if p == 0 || (early && p == 3 && q == Request::Start) {
                Err(Abort::Link)
            } else {
                parties[p].answer(m)
            }
        });
        assert!(d.judge(0).is_ok() || d.c.owes_repair(3));
        must(d.settle(0, &mut dropping(|p, _| p == 0)));
    }
}

/// Party 0 spoils its key tags. Party 1 draws anew, and party 3 misses the pairing. In its own repair party 3 loses
/// its writes, takes the old item of party 1 from party 0, and gives a set under the old key.
#[test]
fn a_set_under_an_old_key_is_asked_for_again() {
    let mut zero = changed(0, |_, r| {
        Some(match r {
            Reply::Final { sig, mut given } => {
                given.iter_mut().for_each(|g| g.body[0] ^= 1);
                Reply::Final { sig, given }
            }
            Reply::Given(mut g) => {
                g.body[0] ^= 1;
                Reply::Given(g)
            }
            r => r,
        })
    });
    let mut d = Drive::new(&[]);
    d.run(&mut zero);
    must(d.settle(0, &mut zero));
    let old = first_deals(&d, 3);
    redraw(&d.purpose, 1, 1, 77, &mut d.parties);
    assert!(d.c.repair(1));
    d.run(&mut |p, m, parties| match bare(m)? {
        Request::PairWith { .. } if p == 3 => Err(Abort::Link),
        _ => zero(p, m, parties),
    });
    assert!(d.c.repair(3));
    let (purpose, mut lost) = (d.purpose.clone(), false);
    d.run(&mut |p, m, parties| {
        if p == 3 && bare(m)? == (Request::Tags { to: 1, about: 2 }) && !std::mem::replace(&mut lost, true) {
            lose(&purpose, 3, parties);
            foreign_repair(parties, 3, old.clone());
        }
        zero(p, m, parties)
    });
    assert!(lost && d.c.repair(3));
    d.run(&mut zero);
    must(d.settle(0, &mut zero));
}

/// The twin: the tags that a giver gave before it fell silent still reach a party that missed its delivery.
#[test]
fn a_repair_keeps_the_tags_of_a_silent_giver() {
    let mut d = Drive::new(&[]);
    d.lose[2] = (3, Abort::Link);
    d.run(&mut ask);
    d.deaf = Some(0);
    assert!(d.c.repair(2));
    d.run(&mut dropping(|p, _| p == 0));
    assert!(!d.c.owes_repair(2));
}

/// A random play: the coordinator restarts, honest parties miss kinds of requests, lose their writes or draw anew, and
/// repairs are cut short. Then all honest answers come, and the caller repairs those that the coordinator names.
fn random_repairs(seed: u64) -> Result<(), String> {
    let (mut dice, mut net) = (Dice(seed * 2654435761 + 12345), Dice(seed * 40503 + 977));
    let c = dice.below(4) as usize;
    let (mode, rough) = (dice.below(4), [1 << 20, 1 << 20, 12, 5][dice.below(4) as usize]);
    let (mut restart, rough_repairs) = (dice.below(3) != 0, 3 + dice.below(6));
    let (mut slow, mut kinds, mut draws, mut repairs) = ((c + 1) % 4, 0u64, [0u8; 4], 0);
    let mut d = Drive::new(&[]);
    d.most_lists = 9;
    for step in 0..3000 {
        let calm = repairs >= rough_repairs || step > 400;
        let ended = d.parties.iter().filter(|p| p.disk().last.is_some()).count() >= 2;
        let net = &mut net;
        let mut hook = dropping(move |p, q| {
            let kind = q.encode()[0] % 16;
            if p != c {
                return !calm && ended && (net.below(rough) == 0 || (p == slow && kinds >> kind & 1 == 1));
            }
            match mode {
                0 | 1 => !(calm && *q == Request::Start),
                2 => !(ended && kinds >> (16 + kind) & 1 == 1),
                _ => net.below(2) == 0,
            }
        });
        match d.c.status() {
            Status::Deliver if std::mem::take(&mut restart) => d.restart_coordinator(),
            Status::Going | Status::Deliver if !calm && dice.below(60) == 0 => d.restart_coordinator(),
            Status::Going | Status::Deliver => {
                for p in 0..4 {
                    d.lose[p].0 = ((p == c && mode < 2) || (!calm && dice.below(rough) == 0)) as usize;
                }
                d.step(&mut hook);
            }
            Status::Failed => assert!(d.c.resume()),
            Status::Done => {
                repairs += 1;
                kinds = dice.below(1 << 16) & dice.below(1 << 16) | dice.below(4) | dice.below(1 << 16) << 16;
                slow = if seed.is_multiple_of(2) { slow } else { (c + 1 + dice.below(3) as usize) % 4 };
                let owed: Vec<usize> = (0..4).filter(|&i| i != c && d.c.owes_repair(i)).collect();
                let p = (repairs + seed) as usize % 4;
                let whole = (0..4).all(|i| i == c || d.parties[i].disk().last.is_some());
                if repairs == rough_repairs {
                    d.c.repair(c);
                } else if calm && (owed.is_empty() || repairs > rough_repairs + 9) {
                    return d.judge(c).map_err(|e| format!("play {seed}, named for repair {owed:?}: {e}"));
                } else if calm {
                    d.c.repair(owed[repairs as usize % owed.len()]);
                } else if p != c && whole && dice.below(9) == 0 {
                    if dice.below(2) == 0 && draws[p] < 3 {
                        draws[p] += 1;
                        redraw(&d.purpose, p, draws[p], seed as u8, &mut d.parties);
                    } else {
                        lose(&d.purpose, p, &mut d.parties);
                    }
                    assert!(d.c.repair(p));
                } else if d.c.owes_repair(p) {
                    d.c.repair(p);
                }
            }
        }
    }
    Err(format!("play {seed} does not end"))
}

fn sweep(seeds: &[u64]) {
    let faults = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for part in seeds.chunks(seeds.len().div_ceil(6)) {
            let faults = &faults;
            scope.spawn(move || {
                for fault in part.iter().filter_map(|&seed| random_repairs(seed).err()) {
                    faults.lock().unwrap().push(fault);
                }
            });
        }
    });
    assert_eq!(faults.into_inner().unwrap(), Vec::<String>::new());
}

/// Plays in which a giver cannot be asked for its set at a last delivery.
#[test]
fn random_repairs_end_with_all_keys() {
    sweep(&[40, 156, 252, 302, 604, 670]);
}

#[test]
#[ignore = "a sweep of some minutes"]
fn many_random_repairs_end_with_all_keys() {
    sweep(&(1..=1000).collect::<Vec<u64>>());
}
