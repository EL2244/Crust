//! Repeats, erased keys and the shortest input.

use bytes::Bytes;
use chain_scheme::{Digest48, List, RustCrypto, mocks};
use commonware_codec::{Decode, Error};
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::certificate::Scheme;
use commonware_parallel::Sequential;
use commonware_utils::{Participant, test_rng};

#[test]
fn a_signer_of_two_bad_votes_is_named_once() {
    let rng = &mut test_rng();
    let fixture = mocks::simplex::<RustCrypto, _>(rng, b"chain", 4);
    let proposal =
        |byte| Proposal::new(Round::new(Epoch::new(3), View::new(5)), View::new(4), Digest48([byte; 48]));
    let (p, r, s) = (proposal(1), proposal(2), proposal(3));
    let vote = |i: usize, proposal| fixture.schemes[i].sign(Subject::Finalize { proposal }).unwrap();
    let votes = [vote(2, &r), vote(0, &p), vote(1, &r), vote(2, &s)];
    let result =
        fixture.verifier.verify_attestations(rng, Subject::Finalize { proposal: &p }, votes, &Sequential);
    assert_eq!(result.invalid, [Participant::new(1), Participant::new(2)]);
}

#[test]
fn a_party_is_live_until_its_key_is_erased() {
    let (fixture, secrets) = mocks::parties::<RustCrypto, _>(&mut test_rng(), b"chain", 4);
    assert_eq!(fixture.schemes[1].live(), Some(Participant::new(1)));
    secrets[1].erase();
    assert_eq!(fixture.schemes[1].live(), None);
    assert_eq!(fixture.schemes[2].live(), Some(Participant::new(2)));
    assert_eq!(fixture.verifier.live(), None);
}

#[test]
fn the_count_of_members_is_read_from_two_bytes() {
    let read = |bytes: &'static [u8]| List::decode_cfg(Bytes::from_static(bytes), &4);
    assert!(matches!(read(&[0]), Err(Error::EndOfBuffer)));
    assert!(matches!(read(&[0, 4]), Err(Error::EndOfBuffer)));
    assert!(matches!(read(&[0, 5]), Err(Error::Invalid(..))));
}
