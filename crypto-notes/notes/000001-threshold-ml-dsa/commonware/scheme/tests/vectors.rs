//! Pins a vote and a certificate as Commonware encodes them, under each backend.

use chain_core::hash;
use chain_scheme::{AwsLc, Backend, Digest48, Party, Plain, RustCrypto, VoteSecret, Voters, simplex::Scheme};
use commonware_codec::Encode;
use commonware_consensus::{
    simplex::types::{Notarization, Notarize, Proposal},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Signer, ed25519::PrivateKey};
use commonware_parallel::Sequential;
use commonware_utils::{iter::NonEmpty, ordered::Map};
use harness::{Vectors, seed};

fn under<B: Backend>() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/scheme.txt"),
        "Four validators vote on the payload of 48 nines in epoch 3, view 300, on the parent view 299.\n\
         The whole vote and the whole notarization stand as the first 32 bytes of their SHAKE256, all other values in full.",
    );
    let pairs: Vec<_> = (0..4)
        .map(|i| (PrivateKey::from_seed(i).public_key(), VoteSecret::<B>::from_seed(&seed::fixed("vote", i))))
        .collect();
    let members =
        Map::from_iter_dedup(pairs.iter().map(|(who, secret)| (who.clone(), secret.public().clone())));
    let voters = Voters::new(hash::header(b"turn"), &members).unwrap();
    let scheme =
        |(who, secret): &(_, VoteSecret<B>)| Party::signer(voters.clone(), who, secret.clone()).unwrap();
    let schemes: Vec<_> = pairs.iter().map(scheme).map(Scheme::new).collect();
    let proposal =
        Proposal::new(Round::new(Epoch::new(3), View::new(300)), View::new(299), Digest48([9; 48]));
    let votes: Vec<_> = schemes.iter().map(|s| Notarize::sign(s, proposal.clone()).unwrap()).collect();
    let all = NonEmpty::try_new(votes.iter()).unwrap();
    let notarization = Notarization::from_notarizes(&schemes[0], all, &Sequential).unwrap().encode();
    for (i, (who, _)) in pairs.iter().enumerate() {
        v.bytes(&format!("name of validator {i}"), who);
        v.bytes(&format!("seed of validator {i}"), &seed::fixed::<32>("vote", i as u64));
    }
    v.bytes("committee", &voters.committee().digest());
    v.bytes("domain", voters.domain());
    v.bytes("notarize vote of validator 0, start", &votes[0].encode()[..60]);
    v.digest("notarize vote of validator 0", &votes[0].encode());
    v.bytes("notarization, start", &notarization[..60]);
    v.digest("notarization", &notarization);
    v.finish();
}

#[test]
fn vectors() {
    under::<Plain>();
    under::<RustCrypto>();
    under::<AwsLc>();
}
