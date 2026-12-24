//! An adversary that holds every secret of the side half and f vote keys sends a certificate on a false block.

use crate::{
    common::*,
    votes::{finalization, proposal},
};
use chain_scheme::{Party, Plain, VoteSecret, Voters};
use chain_seeded::Pair;
use commonware_codec::Encode;
use commonware_consensus::{
    simplex::{
        scheme::Scheme,
        types::{Certificate, Notarization, Notarize},
    },
    types::View,
};
use commonware_p2p::{Recipients, Sender as _};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Runner, deterministic};
use commonware_utils::{non_empty, ordered::Map};
use std::time::Duration;

const FAR: u64 = 1000;

/// The adversary's list signers: its own party with the true key, the other parties with keys that it
/// made up.
fn made_up(keys: &Keys) -> Vec<Lists> {
    let mut secrets = vec![keys.secrets[0].clone()];
    secrets.extend((1..keys.ids.len()).map(|i| VoteSecret::<Plain>::from_seed(&[i as u8; 32])));
    let listed = keys.ids.iter().cloned().zip(secrets.iter().map(|s| s.public().clone()));
    let voters = Voters::new(*keys.voters.domain(), &Map::from_iter_dedup(listed)).unwrap();
    let parties = keys.ids.iter().zip(secrets).map(|(id, s)| Party::signer(voters.clone(), id, s).unwrap());
    parties.map(Lists::new).collect()
}

/// Validator 0 is silent in consensus and sends the forger's two certificates to the others.
/// Returns whether an honest validator took either.
fn taken<S>(honest: fn(&Keys, usize) -> S, forger: fn(&Keys) -> Vec<S>) -> bool
where
    S: Scheme<Digest, PublicKey = Id>,
{
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let oracle = network_for::<S>(&context, &keys.ids).await;
        let relay = relay();
        let mut reporters = Vec::new();
        for i in 1..4 {
            let scheme = honest(&keys, i);
            reporters
                .push(validator(&context, &oracle, &relay, &keys.ids[i], scheme, InTurn::default()).await);
        }
        assert!(reaches(&context, &reporters[0], 3, 60).await);

        let forger = forger(&keys);
        let about = proposal(FAR, 0);
        let votes: Vec<_> = forger.iter().map(|s| Notarize::sign(s, about.clone()).unwrap()).collect();
        let notarization = Notarization::from_notarizes(&forger[0], non_empty![@votes.iter()], &Sequential);
        let (mut sender, _receiver) = channel(&oracle, &keys.ids[0], 1).await;
        let to = |i: usize| Recipients::One(keys.ids[i].clone());
        sender.send(to(1), Certificate::Notarization(notarization.unwrap()).encode(), true);
        sender.send(to(2), Certificate::Finalization(finalization(&forger, &about)).encode(), true);
        context.sleep(Duration::from_millis(30)).await;

        let far = View::new(FAR);
        let notarized = reporters[0].notarizations.lock().contains_key(&far);
        let finalized = reporters[1].finalizations.lock().contains_key(&far);
        assert_eq!(notarized, finalized);
        if !finalized {
            assert_eq!(oracle.blocked().await.unwrap().len(), 2);
            assert!(reaches(&context, &reporters[2], 20, 120).await);
        }
        finalized
    })
}

#[test]
fn the_secrets_of_a_side_half_forge_where_it_runs_alone() {
    assert!(taken(Keys::toy, |keys| (0..3).map(|i| keys.toy(i)).collect()));
    assert!(taken(Keys::second, |keys| (0..3).map(|i| keys.second(i)).collect()));
}

#[test]
fn all_side_secrets_and_f_vote_keys_forge_nothing_under_a_pair() {
    assert!(!taken(Keys::marked, |keys| {
        let pairs = made_up(keys).into_iter().enumerate();
        pairs.map(|(i, lists)| Pair::new(lists, keys.toy(i)).unwrap()).collect()
    }));
    assert!(!taken(Keys::doubled, |keys| {
        let pairs = made_up(keys).into_iter().enumerate();
        pairs.map(|(i, lists)| Pair::new(lists, keys.second(i)).unwrap()).collect()
    }));
}

#[test]
fn a_quorum_of_vote_keys_with_the_side_secrets_forges() {
    assert!(taken(Keys::marked, |keys| (0..3).map(|i| keys.marked(i)).collect()));
    assert!(taken(Keys::doubled, |keys| (0..3).map(|i| keys.doubled(i)).collect()));
}
