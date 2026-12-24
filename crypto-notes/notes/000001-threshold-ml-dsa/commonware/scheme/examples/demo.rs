//! Four validators vote through Commonware's certificate traits. One assembles a certificate, an observer
//! checks it from its bytes, and stock verifiers accept each signature in it. Then a key is erased.

use chain_core::{hash, list, vote};
use chain_scheme::{Digest48, List, Party, Plain, VoteSecret, Voters, simplex};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    Signer,
    certificate::{Scheme, Verifier},
    ed25519::PrivateKey,
};
use commonware_parallel::Sequential;
use commonware_utils::{iter::NonEmpty, ordered::Map, test_rng};
use harness::{seed, stock};

fn main() {
    let keys: Vec<_> = (0..4)
        .map(|i| (PrivateKey::from_seed(i).public_key(), VoteSecret::<Plain>::from_seed(&seed::fresh())))
        .collect();
    let members = Map::from_iter_dedup(keys.iter().map(|(who, key)| (who.clone(), key.public().clone())));
    let voters = Voters::new(hash::header(b"the header that named this committee"), &members).unwrap();
    let signer =
        |(who, key): &(_, VoteSecret<Plain>)| Party::signer(voters.clone(), who, key.clone()).unwrap();
    let validators: Vec<_> = keys.iter().map(signer).map(simplex::Scheme::new).collect();

    let proposal = Proposal::new(Round::new(Epoch::new(0), View::new(1)), View::new(0), Digest48([1; 48]));
    let subject = Subject::Notarize { proposal: &proposal };
    let votes = validators.iter().map(|v| v.sign(subject).unwrap());
    let bytes = validators[0].assemble(NonEmpty::try_new(votes).unwrap(), &Sequential).unwrap().encode();

    let observer = simplex::Scheme::new(Party::verifier(voters.clone()));
    let certificate = List::decode_cfg(bytes.clone(), &observer.certificate_codec_config()).unwrap();
    assert!(observer.verify_certificate(&mut test_rng(), subject, &certificate, &Sequential));
    for (j, i) in certificate.signers().into_iter().enumerate() {
        let message = vote::message(voters.domain(), i, &simplex::body(&subject));
        let key = &voters.committee().members()[i].key;
        stock::assert_verifies(key, b"", &message, list::signature(4, &bytes, j));
    }
    println!(
        "A certificate of 3 of 4 votes has {} bytes, and stock verifiers accept each vote.",
        bytes.len()
    );

    keys[0].1.erase();
    assert!(validators[0].sign(Subject::Finalize { proposal: &proposal }).is_none());
    println!("A validator whose key is erased signs nothing more.");
}
