//! Two givers' key tags that differ. The design (proofs/stateless-keygen.md, section 2,
//! "Four parties") says that P keeps both sets and uses those of the session's dealer, so among the three honest
//! parties it uses the honest giver's set.
mod common;

use common::Ends;
use common::{CALM, World, all_roles, first_coordinator, keygen_parties, run_keygen};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::keygen::Lie;
use nunatak_stateless::party::Party;

/// Key generation on fixed seeds, with party 0 giving false key tags if lies is true, and the signing world of its keys.
fn world_after(lies: bool) -> (World, [bool; 4]) {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("keygen givers"));
    if lies {
        parties[0].cheat(Lie::FalseKeyTags);
    }
    let g = run_keygen(&mut Meter::new(4), &purpose, &mut parties);
    assert!(g.done, "key generation ends");
    let mut stored = Vec::new();
    let mut signers = Vec::new();
    for i in 0..4 {
        let bytes = g.stored[i].clone().expect("keys of every party");
        signers.push(Party::decode(&bytes).expect("stored keys"));
        stored.push(bytes);
    }
    let pk = signers[0].keys().pk.clone();
    let kd = signers[0].keys().kd;
    let world = World {
        parties: signers,
        pk,
        kd,
        failed: Vec::new(),
        stored,
        lose_caches: false,
        refusals: Vec::new(),
        passes: None,
        tested: 0,
        timed_out: 0,
        fresh: (Seeds::Fixed("keygen givers"), 0),
    };
    (world, g.named)
}

/// All choices of roles among parties 1, 2 and 3.
fn without_zero() -> Vec<[usize; 3]> {
    all_roles().into_iter().filter(|t| !t.contains(&0)).collect()
}

#[test]
fn false_key_tags_of_the_lower_giver_leave_the_three_honest_parties_able_to_sign() {
    let (mut w, named) = world_after(true);
    let r = w.sign(&mut Meter::new(4), b"", b"the honest three", CALM, &without_zero());
    assert!(
        r.is_ok(),
        "no signature from parties 1, 2 and 3; refusals {:?}; named at key generation {named:?}",
        w.refusals
    );
}

/// The honest twin: the same seeds and the same triples sign.
#[test]
fn with_true_key_tags_the_three_sign() {
    let (mut w, named) = world_after(false);
    assert_eq!(named, [false; 4]);
    let r = w.sign(&mut Meter::new(4), b"", b"the honest three", CALM, &without_zero());
    assert!(r.is_ok(), "refusals {:?}", w.refusals);
}

/// The key tags in Keys at each honest prover P for each honest verifier W from the honest giver, against the
/// definition.
fn false_sets(liar: usize) -> Vec<(usize, usize)> {
    use nunatak_stateless::keys::Keys;
    use nunatak_stateless::tags;
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("keygen givers"));
    parties[liar].cheat(Lie::FalseKeyTags);
    let g = run_keygen(&mut Meter::new(4), &purpose, &mut parties);
    assert!(g.done);
    let mut out = Vec::new();
    for p in 0..4 {
        if p == liar {
            continue;
        }
        let k = Keys::decode(g.stored[p].as_ref().unwrap()).unwrap();
        let holder = if (p + 1) % 4 == liar { (p + 2) % 4 } else { (p + 1) % 4 };
        let seed_p = Keys::decode(g.stored[holder].as_ref().unwrap()).unwrap().seeds[p];
        for w in 0..4 {
            if w != p && w != liar {
                let (chi, masks) = tags::lasting(&seed_p, &k.kd, k.rules, w);
                if k.key_tags[w][6 - p - w - liar] != tags::key_tags(&chi, &masks, &k.pieces[w]) {
                    out.push((p, w));
                }
            }
        }
    }
    out
}

/// Party 0 is the lower giver for every pair of honest parties, and its false set must not stand for the other giver.
#[test]
fn the_lower_givers_false_key_tags_are_not_kept() {
    let bad = false_sets(0);
    assert!(bad.is_empty(), "honest (prover, verifier) pairs that hold false key tags in Keys: {bad:?}");
}

/// The twin: the same lie told by party 3, the higher giver for every pair, leaves every pair the true set.
#[test]
fn the_higher_givers_false_key_tags_are_not_kept() {
    assert!(false_sets(3).is_empty());
}

/// Signing among the honest three after the lower giver's false key tags, over several messages: the refusals.
#[test]
fn signing_after_false_key_tags_of_the_lower_giver() {
    for lies in [false, true] {
        let (mut w, _) = world_after(lies);
        let mut failed = 0;
        let mut refusals = Vec::new();
        for m in 0..8u8 {
            let r = w.sign(&mut Meter::new(4), b"", &[b'm', m], CALM, &without_zero());
            failed += r.is_err() as usize;
            refusals.extend(w.refusals.clone());
        }
        assert_eq!(failed, 0, "lies {lies}: refusals {refusals:?}; failed triples {:?}", w.failed);
    }
}

/// Party 3, the higher giver, gives false key tags, and the coordinator takes the hashes out of the last delivery if
/// drop is true. The honest (prover, verifier) pairs whose stored key tags are false.
fn false_sets_without_hashes(drop: bool) -> Vec<(usize, usize)> {
    use nunatak_stateless::keygen::coordinator::Status;
    use nunatak_stateless::keygen::wire::Delivery;
    use nunatak_stateless::keys::Keys;
    use nunatak_stateless::tags;
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("keygen givers"));
    parties[3].cheat(Lie::FalseKeyTags);
    let mut c = first_coordinator(&purpose);
    let mut stored = vec![Vec::new(); 4];
    for _ in 0..100 {
        match c.status() {
            Status::Going => {
                let mut replies = Vec::new();
                for (p, bytes) in c.requests() {
                    replies.push((p, parties[p].answer(&bytes)));
                }
                for (p, r) in replies {
                    c.take(p, r);
                }
            }
            Status::Deliver => {
                for (p, bytes) in c.deliveries() {
                    let mut d = Delivery::decode(&bytes).unwrap();
                    if drop {
                        d.given.retain(|g| g.full);
                    }
                    let r = parties[p].end(&d.encode());
                    if let Ok(b) = &r {
                        stored[p] = b.to_vec();
                    }
                    c.delivered(p, &common::names(&parties[p], &bytes), r.map(|_| ()));
                }
            }
            Status::Done | Status::Failed => break,
        }
    }
    let mut out = Vec::new();
    for p in 0..3 {
        let k = Keys::decode(&stored[p]).expect("keys of an honest party");
        let seed_p = Keys::decode(&stored[(p + 1) % 3]).unwrap().seeds[p];
        for w in 0..3 {
            if w != p {
                let (chi, masks) = tags::lasting(&seed_p, &k.kd, k.rules, w);
                let truth = tags::key_tags(&chi, &masks, &k.pieces[w]);
                if k.key_tags[w][3 - p - w] != truth {
                    out.push((p, w));
                }
            }
        }
    }
    out
}

/// With the hashes absent, a false set does not stand for the other giver, whose set is then asked for.
#[test]
fn a_set_with_no_hash_beside_it_does_not_stand_for_the_other_giver() {
    let bad = false_sets_without_hashes(true);
    assert!(bad.is_empty(), "honest pairs with no true set of key tags from the honest giver: {bad:?}");
}

/// The twin: with the hashes delivered, the dispute gives each prover the true set.
#[test]
fn with_the_hashes_each_prover_holds_the_true_set() {
    assert!(false_sets_without_hashes(false).is_empty());
}
