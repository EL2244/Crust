//! Altered votes and certificates cause no panic, and no false certificate passes.

use bytes::Bytes;
use chain_core::hash;
use chain_scheme::{Digest48, Party, Plain, VoteSecret, Voters, simplex};
use commonware_codec::{Decode, DecodeExt, Encode};
use commonware_consensus::{
    simplex::types::{Notarization, Notarize, Proposal},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    Signer,
    certificate::Verifier,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_parallel::Sequential;
use commonware_utils::{iter::NonEmpty, ordered::Map, test_rng};
use harness::{
    Meter, Phase, To,
    hostile::{Watch, campaign},
    meter::present,
    seed::Seeds,
};

#[global_allocator]
static WATCH: Watch = Watch;

type Scheme = simplex::Scheme<PublicKey, Plain>;

/// Four validators vote, a relay forms a certificate from the valid votes, and an observer checks it.
fn run(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let pair =
        |i| (PrivateKey::from_seed(i as u64).public_key(), VoteSecret::from_seed(&seeds.get("vote", i, 0)));
    let pairs: Vec<(_, VoteSecret<Plain>)> = (0..4).map(pair).collect();
    let members =
        Map::from_iter_dedup(pairs.iter().map(|(who, secret)| (who.clone(), secret.public().clone())));
    let voters = Voters::new(hash::header(b"turn"), &members).unwrap();
    let signer = |(who, secret)| Scheme::new(Party::signer(voters.clone(), &who, secret).unwrap());
    let mut parties: Vec<_> = pairs.into_iter().map(signer).collect();
    parties.push(Scheme::new(Party::verifier(voters.clone())));
    let relay = Scheme::new(Party::verifier(voters));
    let proposal =
        Proposal::new(Round::new(Epoch::new(3), View::new(300)), View::new(299), Digest48([9; 48]));

    meter.begin(Phase::Online);
    let replies = meter.round(&[0, 1, 2, 3], &mut parties, To::All(&[]), |_, party, _| {
        Notarize::sign(party, proposal.clone()).map(|vote| vote.encode().to_vec()).ok_or(())
    });
    let mut votes: Vec<Notarize<Scheme, Digest48>> = Vec::new();
    for bytes in present(replies).into_iter().flatten() {
        let Ok(vote) = Notarize::decode(Bytes::from(bytes)) else { continue };
        let new = votes.iter().all(|v| v.attestation.signer != vote.attestation.signer);
        if new && vote.verify(&mut test_rng(), &relay, &Sequential) {
            assert!(vote.proposal == proposal, "a vote on another proposal passed");
            votes.push(vote);
        }
    }
    let votes = NonEmpty::try_new(votes.iter()).ok_or("no vote")?;
    let formed = Notarization::from_notarizes(&relay, votes, &Sequential).map_err(|_| "no quorum")?.encode();
    let verdict = meter.deliver(&[4], &mut parties, To::All(&formed), |_, observer, bytes| {
        let config = observer.certificate_codec_config();
        let read = Notarization::<Scheme, Digest48>::decode_cfg(Bytes::copy_from_slice(bytes), &config);
        read.ok().filter(|n| n.verify(&mut test_rng(), observer, &Sequential)).ok_or(())
    });
    let passed = present(verdict).pop().flatten().ok_or("the observer refused")?;
    assert!(passed.encode() == formed, "an altered certificate passed");
    Ok(())
}

#[test]
fn each_change_is_refused_or_borne() {
    campaign(|| Meter::new(5), run).assert_clean();
}
