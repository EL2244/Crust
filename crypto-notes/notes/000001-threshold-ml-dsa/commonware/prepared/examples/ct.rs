//! The calls that hold secrets: keys for sessions, and the fields of a dealer and of a late party.

use chain_prepared::{
    Fields, Opened, Prepared, mocks,
    service::{identity, setup},
};
use chain_scheme::Digest48;
use commonware_consensus::{
    simplex::types::Subject,
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    Signer,
    certificate::{Membership, Scheme, Verifier},
    ed25519::PrivateKey,
};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, non_empty, ordered::Set, test_rng};
use harness::seed::fresh;
use std::sync::Arc;
use varve::Plan;

fn main() {
    let (identities, listings): (Vec<_>, Vec<_>) = (0..4).map(|_| identity(&fresh())).unzip();
    let setup = setup(Plan { count: 1, ..Plan::plain(2) }, &[1; 48], 1, &listings).unwrap();
    let (done, joins) = mocks::joined(&setup, &identities, &[2], 0);
    let prepared = Arc::new(Prepared { setup: setup.into(), table: done.table });
    let members = Set::from_iter_dedup((0..4).map(|i| PrivateKey::from_seed(i).public_key()));
    let side = |i: usize| {
        let voter = mocks::voter(&prepared, &joins, i as u16 + 1, &identities[i]);
        let me = Some(Membership::Signer(Participant::from_usize(i)));
        Fields::<_, 2>::new(Epoch::new(1), members.clone(), me, prepared.clone(), voter, Opened::default())
            .unwrap()
    };
    let sides: Vec<_> = (0..3).map(side).collect();
    for view in 1..4 {
        let subject = || Subject::Nullify::<Digest48> { round: Round::new(Epoch::new(1), View::new(view)) };
        let votes: Vec<_> = sides.iter().map(|side| side.sign(subject()).unwrap()).collect();
        assert!(votes.iter().all(|vote| sides[0].verify_attestation(
            &mut test_rng(),
            subject(),
            vote,
            &Sequential
        )));
        let certificate = sides[0].assemble(non_empty![@votes.into_iter()], &Sequential).unwrap();
        assert!(sides[1].verify_certificate(&mut test_rng(), subject(), &certificate, &Sequential));
    }
}
