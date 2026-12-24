//! Faults of the machine while a validator signs a vote again, against SignBody of specs/simplex-lists.md, section 3.
//!
//! The adversary reads the votes on the network and sees no secret. It picks the place of a fault, starts and ends it,
//! restarts the process, and has it sign other statements. It holds the good signature on a vote, and hopes for a
//! spoiled one on the same nonce. It runs no lattice reduction. A play counts a key only if a finalize vote that is
//! forged from it passes three stock verifiers. The variants votes-uncompared, votes-unverified and votes-unremembered
//! each drop one test of SignBody in chain-scheme. The stop after a fault is not played here.

#[path = "common-votes/machine.rs"]
mod machine;
#[path = "common-votes/net.rs"]
mod net;
#[path = "common-votes/recover.rs"]
mod recover;

use chain_attacks::played;
use chain_core::vote::{self, Proposal, Subject};
use chain_scheme::{Backend, Party, Plain};
use machine::{Fault, Machine, Strike, new_process, strike};
use mldsa::Poly;
use net::{Id, Net, run};

/// The number of votes on which each fault is tried.
const VOTES: u64 = 200;
/// A fault that spoils each computation until the adversary ends it.
const LASTING: u64 = u64::MAX;

/// Whether s1 signs a finalize vote of member 0 on a block that nobody proposed.
fn forges<B: Backend>(net: &Net<B>, s1: &[Poly; 5]) -> bool {
    let key = &net.voters.committee().members()[0].key;
    let never = Subject::Finalize(Proposal { epoch: 0, view: 1 << 50, parent: 0, payload: vec![7; 48] });
    let message = vote::message(net.voters.domain(), 0, &vote::body(&never));
    recover::forge(key, s1, &message).is_some_and(|sig| harness::stock::verifies(key, b"", &message, &sig))
}

fn on_member_zero(net: &Net<Machine>, fault: Fault, attempt: Option<u32>, runs: u64) -> Option<Strike> {
    let rho = net.voters.committee().members()[0].key[..32].try_into().unwrap();
    Some(Strike { rho, fault, attempt, runs })
}

/// A bit of the nonce, at a place that moves with n.
fn cell(n: u64) -> Fault {
    Fault::Cell { part: n as usize % 5, place: n as usize * 37 % 256, bit: n as u32 % 12 }
}

/// What happens between the good signature and the repeat.
#[derive(Clone, Copy)]
enum Between {
    Restart,
    /// The same process signs this many other statements.
    Others(u64),
}
use Between::*;

/// For each view, member 0 casts its nullify vote in a new process on a sound machine, and is asked for it again under
/// a fault. The output counts the pairs that show four or five of the five parts of s1. The adversary also joins parts
/// from several faults, in place of lattice reduction.
fn repeat(between: Between, fault: fn(u64) -> Fault, attempt: Option<u32>, runs: u64) -> String {
    run(|context| async move {
        let net = Net::<Machine>::new(context, 4, 0).await;
        let observer = Party::<Id, Machine>::verifier(net.voters.clone());
        let (mut spoiled, mut valid, mut four, mut keys) = (0, 0, 0, 0);
        let mut known = [None; 5];
        let mut together = None;
        for view in 1..=VOTES {
            strike(None);
            new_process();
            let body = vote::body(&Subject::Nullify { epoch: 0, view });
            let mut party = net.party(0);
            let (index, good) = party.sign(&body).unwrap();
            match between {
                Restart => party = net.party(0),
                Others(n) => (0..n).for_each(|h| drop(party.sign(&vote::item(h, &[0; 48])).unwrap())),
            }
            strike(on_member_zero(&net, fault(view), attempt, runs));
            let Some((_, again)) = party.sign(&body).filter(|(_, again)| *again != good) else { continue };
            spoiled += 1;
            valid += u64::from(observer.verify(index, &body, again.as_ref()));
            let parts = recover::parts(good.as_ref(), again.as_ref());
            four += u64::from(parts.iter().flatten().count() == 4);
            keys += u64::from(recover::whole(parts).is_some_and(|s1| forges(&net, &s1)));
            known = std::array::from_fn(|i| known[i].or(parts[i]));
            if together.is_none() && recover::whole(known).is_some_and(|s1| forges(&net, &s1)) {
                together = Some(view);
            }
        }
        strike(None);
        let first = together.map_or("never".into(), |view| format!("at fault {view}"));
        format!(
            "{spoiled} other signatures left, {valid} valid, {four} gave four parts, {keys} the key alone, and it fell {first}"
        )
    })
}

const NOTHING: &str =
    "0 other signatures left, 0 valid, 0 gave four parts, 0 the key alone, and it fell never";

#[test]
fn with_no_fault_the_machine_gives_the_bytes_of_the_crate() {
    let ((machine, key), (plain, other)) = (Machine::generate(&[5; 32]), Plain::generate(&[5; 32]));
    assert_eq!(key, other);
    for n in 0..100u8 {
        assert_eq!(Machine::sign(&machine, &[n]), Plain::sign(&plain, &[n]));
    }
}

/// Step 5 compares the two computations.
#[test]
fn a_passing_fault_in_the_nonce() {
    played("passing fault in the nonce, after a restart", &repeat(Restart, cell, Some(0), 1), NOTHING);
}

/// Step 5 verifies.
#[test]
fn a_lasting_fault_in_the_hash() {
    let gave = repeat(Restart, |n| Fault::Mu(n as usize % 512), None, LASTING);
    played("lasting fault in mu, after a restart", &gave, NOTHING);
}

/// Step 3 returns the remembered signature.
#[test]
fn a_lasting_fault_in_the_nonce_at_a_retry() {
    played("lasting fault in the nonce, at a retry", &repeat(Others(0), cell, None, LASTING), NOTHING);
    played("the same after 15 other statements", &repeat(Others(15), cell, None, LASTING), NOTHING);
}

/// The limit that the specification states: all steps are kept, and the key falls.
#[test]
fn a_lasting_fault_on_a_vote_that_is_no_longer_remembered() {
    let bit =
        "200 other signatures left, 200 valid, 0 gave four parts, 34 the key alone, and it fell at fault 7";
    played("lasting fault in the nonce, after a restart", &repeat(Restart, cell, None, LASTING), bit);
    played("the same after 16 other statements", &repeat(Others(16), cell, None, LASTING), bit);
    let gave = repeat(Restart, |n| Fault::Part(n as usize % 5), None, LASTING);
    let part =
        "200 other signatures left, 200 valid, 28 gave four parts, 0 the key alone, and it fell at fault 14";
    played("a whole polynomial of the nonce, after a restart", &gave, part);
}

/// The network cuts all links but those to member 3, which is corrupt and only listens. Member 0 waits in one view
/// and repeats its nullify vote. Its machine takes up to 60 lasting faults in turn, each with or without a restart.
fn stalled(restarts: bool) -> String {
    run(|context| async move {
        strike(None);
        new_process();
        let mut net = Net::<Machine>::new(context, 4, 1).await;
        let disks: Vec<_> = (0..3).map(|_| net.disk()).collect();
        for i in 0..3 {
            net.start(0, i, &disks[i]).await;
        }
        net.listen(0, 3).await;
        net.reach(0, 0, 5).await;
        net.link(0, |_, to| to != 3, false).await;
        net.sleep(3000).await;
        for n in 1..=60 {
            strike(on_member_zero(&net, cell(n), None, LASTING));
            if restarts {
                net.stop(0, 0).await;
                net.start(0, 0, &disks[0]).await;
            }
            net.sleep(1000).await;
            let votes = net.heard(0, 3, 0);
            let newest = votes.last().unwrap();
            let mut pairs = votes.iter().map(|old| recover::parts(&old.signature, &newest.signature));
            if pairs.any(|parts| recover::whole(parts).is_some_and(|s1| forges(&net, &s1))) {
                strike(None);
                return format!("the key falls at fault {n}");
            }
        }
        strike(None);
        let repeats =
            net.heard(0, 3, 0).iter().filter(|v| matches!(v.subject, Subject::Nullify { .. })).count();
        format!("nothing, from {} repeats", if repeats > 100 { "over 100" } else { "few" })
    })
}

#[test]
fn simplex_repeats_the_vote_in_a_stalled_view() {
    played("Simplex, lasting faults at retries", &stalled(false), "nothing, from over 100 repeats");
    played("Simplex, lasting faults and restarts", &stalled(true), "the key falls at fault 2");
}
