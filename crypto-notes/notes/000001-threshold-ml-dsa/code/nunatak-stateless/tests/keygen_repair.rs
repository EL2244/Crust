//! Repair: a party that missed the run, or lost its writes or its purpose seed, takes its contributions by its hello,
//! rebuilds its pieces from the public replies, which it tests against final signatures, and gets its pair keys and
//! key tags; then it signs with two of the others. A party that lost its writes signs no accept or commit,
//! and false replies are refused beside a twin that passes.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{CALM, World, drive_keygen, first_coordinator, four_triples, keygen_parties};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::seeds;
use nunatak_stateless::keygen::wire::{Reply, Request};
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::{Lie, Step};
use nunatak_stateless::keys::{Keys, givers};
use nunatak_stateless::party::Party as Signer;
use nunatak_stateless::tags;
use zeroize::Zeroizing;

const SEEDS: Seeds = Seeds::Fixed("keygen repair");

/// Checks four parties' stored keys: one kd and public key, each piece and seed alike at its holders, pair keys that
/// agree, and key tags of the definition; then signs through the stateless signer with the triple in which party l
/// proves its values to the first evaluator.
fn check_four(stored: &[Zeroizing<Vec<u8>>], l: usize) {
    let mut keys = Vec::new();
    for i in 0..4 {
        keys.push(Keys::decode(&stored[i]).expect("stored keys decode"));
    }
    for j in 0..4 {
        for i in 0..4 {
            if i != j {
                assert_eq!(keys[i].pieces[j], keys[(j + 1) % 4].pieces[j], "piece {j} at {i}");
                assert_eq!(keys[i].seeds[j], keys[(j + 1) % 4].seeds[j], "seed {j} at {i}");
                assert_eq!(keys[i].pair[j], keys[j].pair[i], "pair key of {i} and {j}");
                assert_ne!(keys[i].pair[j], [0; 32]);
                let (chi, masks) = tags::lasting(&keys[(i + 1) % 4].seeds[i], &keys[0].kd, keys[0].rules, j);
                let truth = tags::key_tags(&chi, &masks, &keys[i].pieces[j]);
                for g in givers(i, j) {
                    assert!(keys[i].key_tags[j][g] == truth, "key tags of {i} for {j} from {g}");
                }
            }
        }
        assert_eq!((keys[j].kd, &keys[j].pk), (keys[0].kd, &keys[0].pk));
    }
    let mut parties = Vec::new();
    for i in 0..4 {
        parties.push(Signer::decode(&stored[i]).unwrap());
    }
    let mut world = World {
        parties,
        pk: keys[0].pk.clone(),
        kd: keys[0].kd,
        failed: Vec::new(),
        stored: stored.to_vec(),
        lose_caches: false,
        refusals: Vec::new(),
        passes: None,
        tested: 0,
        timed_out: 0,
        fresh: (SEEDS, 0),
    };
    let mut meter = Meter::new(4);
    let mut triple = [0; 3];
    for t in four_triples() {
        if t[2] == l {
            triple = t;
        }
    }
    let (sig, _) = world.sign(&mut meter, b"", b"after repair", CALM, &[triple]).expect("a signature");
    harness::stock::assert_verifies(&world.pk, b"", b"after repair", &sig);
}

/// A run without party l, then its repair, with the party replaced before it if a replacement is given; the four
/// parties' stored keys, with the others' as they stand after it.
#[cfg(feature = "cheat")]
fn run_and_repair(
    parties: &mut [Party],
    purpose: &seeds::Purpose,
    l: usize,
    back: Option<Party>,
) -> Vec<Zeroizing<Vec<u8>>> {
    let mut meter = Meter::new(4);
    let mut c = first_coordinator(purpose);
    let mut stored = vec![None; 4];
    let first = drive_keygen(&mut meter, &mut c, parties, &mut stored);
    assert!(first.done && first.stored[l].is_none(), "a key without party {l}");
    parties[l].honest();
    if let Some(p) = back {
        parties[l] = p;
    }
    assert!(c.repair(l));
    let second = drive_keygen(&mut meter, &mut c, parties, &mut stored);
    assert!(second.done, "the repair ends");
    let mut out = Vec::new();
    for i in 0..4 {
        out.push(if i == l {
            stored[l].clone().expect("the repaired keys")
        } else {
            parties[i].stored().unwrap()
        });
    }
    out
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_missed_the_run_is_repaired_and_all_four_sign() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    parties[3].cheat(Lie::Silent(Step::Hello));
    let stored = run_and_repair(&mut parties, &purpose, 3, None);
    check_four(&stored, 3);
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_lost_its_purpose_seed_is_repaired_under_a_new_one() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let (_, sk) = ext::identity(&SEEDS.get("identity", 1, 0));
    parties[1].cheat(Lie::Silent(Step::Hello));
    let back = Party::redraw(1, &purpose, &sk, 1, &[5; 32]).unwrap();
    let stored = run_and_repair(&mut parties, &purpose, 1, Some(back));
    check_four(&stored, 1);
}

#[test]
fn a_party_that_lost_its_writes_deals_signs_no_accept_or_commit_and_is_repaired() {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let (_, sk) = ext::identity(&SEEDS.get("identity", 2, 0));
    parties[2] = Party::after_loss(2, &purpose, &sk, &parties[2].disk().encode()).unwrap();
    let mut meter = Meter::new(4);
    let mut c = first_coordinator(&purpose);
    let mut stored = vec![None; 4];
    let g = drive_keygen(&mut meter, &mut c, &mut parties, &mut stored);
    assert!(g.done && g.stored[2].is_none() && g.stored[0].is_some());
    assert!(g.refusals.contains(&(2, Abort::Order)));
    assert!(c.repair(2));
    drive_keygen(&mut meter, &mut c, &mut parties, &mut stored);
    let mut four = Vec::new();
    for i in 0..4 {
        four.push(if i == 2 {
            stored[2].clone().expect("the repaired keys")
        } else {
            parties[i].stored().unwrap()
        });
    }
    check_four(&four, 2);
    // Its twin with the same seed and no loss accepts and commits.
    let (purpose2, mut twins) = keygen_parties(SEEDS);
    let h = common::run_keygen(&mut Meter::new(4), &purpose2, &mut twins);
    assert!(h.done && h.stored[2].is_some());
}

#[cfg(feature = "cheat")]
#[test]
fn repair_tests_the_replies_against_final_signatures() {
    // A coordinator that shows the repaired party one false cube: the party finds no final signature on the key
    // that it computes, and refuses. The twin with the true replies is repaired.
    for lie in [false, true] {
        let (purpose, mut parties) = keygen_parties(SEEDS);
        parties[0].cheat(Lie::Silent(Step::Hello));
        let mut meter = Meter::new(4);
        let mut c = first_coordinator(&purpose);
        let mut stored = vec![None; 4];
        assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done);
        parties[0].honest();
        assert!(c.repair(0));
        let mut answer = None;
        for _ in 0..10 {
            if c.status() != Status::Going {
                break;
            }
            for (p, m) in c.requests() {
                let mut r = Request::decode(&m).unwrap();
                if let Request::Repair { replies, .. } = &mut r {
                    if lie {
                        replies[2][3] = (replies[2][3] + 1) % 8_380_417;
                    }
                    answer = Some(parties[p].answer(&r.encode()));
                }
                let reply = parties[p].answer(&common::restamped(&m, &r));
                c.take(p, reply);
            }
        }
        let answer = answer.expect("a request of repair");
        if lie {
            assert_eq!(answer, Err(Abort::Order));
        } else {
            assert!(matches!(Reply::decode_named(&answer.unwrap()).map(|x| x.1), Ok(Reply::Final { .. })));
        }
    }
}

#[test]
fn a_party_that_lost_its_writes_refuses_to_accept_beside_one_that_did_not() {
    // The request of the list that party 2 met in an honest run, shown to a party with the same purpose seed that
    // lost its writes: it refuses, where its twin accepts.
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let mut c = first_coordinator(&purpose);
    let mut list = None;
    for _ in 0..4 {
        for (p, m) in c.requests() {
            if p == 2 && list.is_none() && matches!(Request::decode(&m), Ok(Request::List { .. })) {
                list = Some(m.clone());
            }
            let reply = parties[p].answer(&m);
            c.take(p, reply);
        }
    }
    let list = list.expect("a request of the list");
    let (_, sk) = ext::identity(&SEEDS.get("identity", 2, 0));
    let mut lost = Party::after_loss(2, &purpose, &sk, &parties[2].disk().encode()).unwrap();
    let mut twin = Party::new(2, &purpose, &sk, &SEEDS.get("purpose", 2, 0)).unwrap();
    let before = lost.disk().encode();
    assert_eq!(lost.answer(&list), Err(Abort::Order));
    assert!(lost.disk().encode() == before, "a refused list keeps no part");
    assert!(matches!(
        Reply::decode_named(&twin.answer(&list).unwrap()).map(|x| x.1),
        Ok(Reply::Accept { .. })
    ));
}
