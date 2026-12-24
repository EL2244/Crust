//! What the types of the pair read of each half.

#[path = "all/common/mod.rs"]
mod common;

use chain_seeded::{Pair, pair};
use common::{Digest, Doubled, Keys, Marked, round};
use commonware_codec::types::lazy::Lazy;
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::certificate::{Attestation, Scheme, Verifier};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, non_empty, test_rng};
use std::hash::{BuildHasher, Hash, RandomState};

#[test]
fn a_vote_that_does_not_split_fails() {
    let keys = Keys::new(&mut test_rng(), 4);
    let short =
        Attestation { signer: Participant::new(1), signature: Lazy::deferred(&mut bytes::Bytes::new(), ()) };
    let subject = Subject::Nullify::<Digest> { round: round(5) };
    assert!(!keys.marked_observer().verify_attestation(&mut test_rng(), subject, &short, &Sequential));
}

#[test]
fn one_half_makes_the_pair_batchable() {
    assert!(Marked::is_batchable() && !Doubled::is_batchable());
}

#[test]
fn equality_and_hashes_read_both_halves() {
    fn differ<T: Eq + Hash>(made: impl Fn(usize, usize) -> T) {
        let state = RandomState::new();
        for (side, main) in [(0, 0), (0, 1), (1, 0)] {
            let same = side == main;
            assert_eq!(made(side, main) == made(0, 0), same);
            assert_eq!(state.hash_one(made(side, main)) == state.hash_one(made(0, 0)), same);
        }
    }
    let keys = Keys::new(&mut test_rng(), 4);
    let votes = [5, 6].map(|view| {
        [0, 1, 2].map(|i| keys.marked(i).sign(Subject::Nullify::<Digest> { round: round(view) }).unwrap())
    });
    let halves = |at: usize| votes[at][0].signature.get().unwrap().clone();
    differ(|side, main| pair::Signature { side: halves(side).side, ..halves(main) });
    let formed = |at: usize| keys.marked(0).assemble(non_empty![@votes[at].clone()], &Sequential).unwrap();
    differ(|side, main| pair::Certificate { side: formed(side).side, ..formed(main) });
}

/// The toy as the main half forms its certificate from the lowest signers, and reads no other vote.
#[test]
fn a_main_half_that_assembled_still_gives_its_verdicts() {
    let keys = Keys::new(&mut test_rng(), 4);
    let scheme = |i: usize| Pair::new(keys.toy(i), keys.lists(i)).unwrap();
    let subject = |view| Subject::Nullify::<Digest> { round: round(view) };
    let halves = |i, view| scheme(i).sign(subject(view)).unwrap().signature.get().unwrap().clone();
    let vote = |(i, side, main)| Attestation {
        signer: Participant::new(i as u32),
        signature: pair::Signature { side: halves(i, side).side, ..halves(i, main) }.into(),
    };
    let votes = [(0, 6, 5), (1, 5, 5), (2, 5, 5), (3, 5, 6)].map(vote);
    let refused = scheme(0).optimistic_assemble(&mut test_rng(), subject(5), votes, [], &Sequential);
    assert_eq!(refused.err().unwrap().invalid, vec![Participant::new(0), Participant::new(3)]);
}

#[test]
fn a_vote_that_does_not_split_stops_assembly_and_names_its_signer() {
    let keys = Keys::new(&mut test_rng(), 4);
    let (node, subject) = (keys.marked_observer(), Subject::Nullify::<Digest> { round: round(5) });
    let mut votes: Vec<_> = (0..4).map(|i| keys.marked(i).sign(subject).unwrap()).collect();
    votes[3].signature = Lazy::deferred(&mut bytes::Bytes::new(), ());
    assert!(node.assemble(non_empty![@votes.clone()], &Sequential).is_err());
    let refused = node.optimistic_assemble(&mut test_rng(), subject, votes.split_off(2), [], &Sequential);
    assert_eq!(refused.err().unwrap().invalid, vec![Participant::new(3)]);
}

#[test]
fn verified_votes_count_in_both_halves() {
    let keys = Keys::new(&mut test_rng(), 4);
    let subject = Subject::Nullify::<Digest> { round: round(5) };
    let mut verified: Vec<_> = (0..3).map(|i| keys.doubled(i).sign(subject).unwrap()).collect();
    let pending = verified.split_off(2);
    let formed =
        keys.doubled(3).optimistic_assemble(&mut test_rng(), subject, pending, &verified, &Sequential);
    assert!(formed.is_ok());
}

#[test]
fn a_member_with_no_vote_key_is_no_signer() {
    let keys = Keys::new(&mut test_rng(), 4);
    assert!(Pair::new(keys.lists_member(2), keys.toy(2)).unwrap().me().unwrap().signer().is_none());
}

#[test]
fn certificates_decode_under_the_bounds_of_the_halves() {
    let keys = Keys::new(&mut test_rng(), 4);
    let bound = keys.lists(0).certificate_codec_config();
    assert_eq!(keys.doubled(0).certificate_codec_config(), (bound, bound));
}

#[test]
fn with_no_side_half_the_main_half_is_not_asked() {
    let keys = Keys::new(&mut test_rng(), 4);
    let subject = Subject::Nullify::<Digest> { round: round(5) };
    for (side, signs) in [(keys.lists(1), true), (keys.lists_member(1), false)] {
        let scheme = Pair::new(keys.toy(1), side).unwrap();
        assert_eq!((scheme.sign(subject).is_some(), scheme.main().signed()), (signs, usize::from(signs)));
    }
}

#[test]
fn a_pair_for_certificates_keeps_no_role() {
    let keys = Keys::new(&mut test_rng(), 4);
    assert!(Pair::for_certificates(keys.lists(2), keys.toy_member(2)).me().unwrap().signer().is_none());
}
