//! The coordinator's own checks: it ends a signing only on a signature that verifies, it fails a triple whose session
//! gives no new fact to both evaluators, and it gives a party a fact only on that party's own cookie or on the MACs of
//! both other parties; a pair with one false MAC is refused by the party that it is given to. A cheater here answers truly on the links and changes what it tells the coordinator.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{Approves, CALM, SIGNS, World, four_triples};
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{Fact, Given, Proof, Reply, Request, formatted};
#[cfg(feature = "cheat")]
use nunatak_stateless::party::Lie;
use nunatak_stateless::reference::{rounding_in_clear, sign_in_clear};

/// Four parties, their keys, the formatted message and its one signature. The first attempt signs, so a triple needs
/// two sessions, and the second adds no fact. The keys are large, so they leave in a box.
#[inline(never)]
fn setting() -> (World, Box<[Keys; 4]>, Vec<u8>, Vec<u8>) {
    let world = World::generate(Seeds::Run(40));
    let approved = formatted(b"", &world.message_with("coordinator", &[(0, 0, SIGNS)])).unwrap();
    let keys = Box::new([0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap()));
    let (signature, _, _) = sign_in_clear(&keys, &approved).unwrap();
    (world, keys, approved, signature)
}

fn coordinator(world: &World, approved: &[u8], order: Vec<[usize; 3]>) -> Coordinator {
    let s = CALM;
    common::coordinator(&world.pk, world.kd, approved, s.plan, s.nonces, s.spare, s.attempts, order).unwrap()
}

/// Runs the coordinator for at most turns rounds, with each reply of party 1 changed by edit. It gives the facts
/// that each start of a session gave to a party.
fn run(
    world: &mut World,
    c: &mut Coordinator,
    approved: &[u8],
    turns: usize,
    edit: fn(&mut Reply),
) -> Vec<(usize, Given)> {
    let mut given = Vec::new();
    for _ in 0..turns {
        let requests = c.requests();
        if requests.is_empty() {
            break;
        }
        let mut replies = Vec::new();
        for (party, bytes) in requests {
            if let Request::Start(_, facts) = Request::decode(&bytes).unwrap() {
                given.extend(facts.into_iter().map(|g| (party, g)));
            }
            let mut reply = world.parties[party].answer_on(&bytes, approved);
            if party == 1
                && let Ok(r) = &reply
            {
                let mut r = Reply::decode(r).unwrap();
                edit(&mut r);
                reply = Ok(r.encode());
            }
            replies.push((party, bytes, reply));
        }
        for (party, bytes, reply) in replies {
            c.take(party, &bytes, reply);
        }
    }
    given
}

fn honest(_: &mut Reply) {}

fn changed_signature(r: &mut Reply) {
    if let Some(s) = &mut r.signature {
        s[100] ^= 1;
    }
}

fn no_signature(r: &mut Reply) {
    r.signature = None;
}

fn nothing_told(r: &mut Reply) {
    r.signature = None;
    r.report.clear();
}

/// Whether a signing gave the one signature, the triple that signed, the failed triples and the refusals.
type Ending = (bool, Option<[usize; 3]>, usize, Vec<(usize, Abort)>);

/// The end of a signing in which party 1, E1 of the first triple and absent from the second, changes its replies.
fn ending(edit: fn(&mut Reply)) -> Ending {
    let (mut world, _, approved, signature) = setting();
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2], [2, 3, 0]]);
    run(&mut world, &mut c, &approved, 400, edit);
    let signed = *c.status() == Status::Signed(signature);
    (signed, c.signer(), c.counts().failed_triples, c.refusals().to_vec())
}

#[test]
fn a_signature_that_does_not_verify_is_not_taken() {
    // No party refuses: the coordinator's own test of the signature fails the triple and counts as a refusal by party 1,
    // and the next triple gives the one signature.
    assert_eq!(ending(changed_signature), (true, Some([2, 3, 0]), 1, vec![(1, Abort::Verify)]));
    assert_eq!(ending(honest), (true, Some([0, 1, 2]), 0, vec![]));
}

#[test]
fn a_session_with_no_signature_and_no_new_fact_fails_its_triple() {
    assert_eq!(ending(no_signature), (true, Some([2, 3, 0]), 1, vec![]));
    assert_eq!(ending(nothing_told), (true, Some([2, 3, 0]), 1, vec![]));
    // With nothing told, the first session already leaves E1 with no fact, and its triple fails there.
    let (mut world, _, approved, signature) = setting();
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]).with_passes(1);
    run(&mut world, &mut c, &approved, 40, nothing_told);
    assert_eq!((c.status(), c.counts().sessions, c.refusals()), (&Status::Failed, 1, &[][..]));
    let mut twin = coordinator(&world, &approved, vec![[0, 1, 2]]).with_passes(1);
    run(&mut world, &mut twin, &approved, 400, honest);
    assert_eq!(*twin.status(), Status::Signed(signature));
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_rounding_of_one_party_is_given_to_no_other() {
    // Party 1 reports a false rounding under its own valid cookie and MACs. One MAC does not make a fact count, so
    // no honest party is given it or refuses; both triples in which party 1 evaluates fail on unlike reports.
    let (mut world, keys, approved, signature) = setting();
    world.parties[1].cheat(Lie::FalseRounding);
    let mut c = coordinator(&world, &approved, four_triples());
    let given = run(&mut world, &mut c, &approved, 400, honest);
    assert_eq!(*c.status(), Status::Signed(signature));
    assert_eq!((c.signer(), c.counts().failed_triples, c.refusals()), (Some([2, 3, 0]), 2, &[][..]));
    let truth = Fact::Rounding(0, rounding_in_clear(&keys, &approved, 0).unwrap());
    let false_filed = |f: &Fact| matches!(f, Fact::Rounding(0, _)) && *f != truth;
    // The control: the false rounding did reach the honest parties' jars.
    for party in [0, 2, 3] {
        assert!(c.facts_of(party).iter().any(false_filed), "party {party}");
    }
    let mut roundings = 0;
    for (party, g) in &given {
        if let Fact::Rounding(nu, values) = &g.fact {
            assert_eq!(Some(values), rounding_in_clear(&keys, &approved, *nu).as_ref(), "party {party}");
            roundings += 1;
        }
    }
    assert!(roundings > 0);
}

/// One session a turn for the triple [0, 1, 2] and a second one: parties 1 and 2 round nonce 0, and party 0 then
/// evaluates on their MACs, which come in the order of their roles. It gives whether party 0 was given a pair of MACs, the refusals, and whether the signing
/// gave the one signature.
#[cfg(feature = "cheat")]
fn on_a_pair_of_macs(second: [usize; 3], lie: Option<Lie>) -> (bool, Vec<(usize, Abort)>, bool) {
    let (mut world, _, approved, signature) = setting();
    if let Some(lie) = lie {
        world.parties[2].cheat(lie);
    }
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2], second]).with_sessions(1);
    let given = run(&mut world, &mut c, &approved, 400, honest);
    let pair = given.iter().any(|(party, g)| *party == 0 && matches!(g.proof, Proof::Pair(_, _)));
    (pair, c.refusals().to_vec(), *c.status() == Status::Signed(signature))
}

#[cfg(feature = "cheat")]
#[test]
fn false_macs_of_one_party_are_refused_by_the_party_they_name_and_outlasted() {
    // Party 2's false MAC is the second of the pair in the one triple, and the first in the other.
    for second in [[1, 0, 2], [2, 0, 1]] {
        let (pair, refusals, signed) = on_a_pair_of_macs(second, Some(Lie::FalseMacs));
        assert!(pair && signed && !refusals.is_empty(), "{second:?}");
        assert!(refusals.iter().all(|r| *r == (0, Abort::Fact)), "{second:?} {refusals:?}");
        assert_eq!(on_a_pair_of_macs(second, None), (true, vec![], true), "{second:?}");
    }
}
