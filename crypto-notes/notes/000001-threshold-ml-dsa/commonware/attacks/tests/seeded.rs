//! Lists, alone and in a pair: duties of the application dropped, and limits under all rules. Signatures are the real
//! ones, and the side half is a toy. Each play names what else it runs.
#![cfg(feature = "seeded")]

#[path = "../../seeded/tests/all/common/mod.rs"]
mod common;

use chain_attacks::played;
use chain_core::{KEY, client::Client, header::Header, list, vote};
use chain_links::{identity::NamedKey, links};
use chain_scheme::{Party, VoteKey, VoteSecret, Voters};
use chain_seeded::evidence::evidence;
use common::*;
use commonware_consensus::{
    simplex::types::{Activity, ConflictingNotarize, Notarize, Proposal, Subject},
    types::View,
};
use commonware_cryptography::{
    Hasher, Sha256, Signer,
    certificate::{Scheme as _, Verifier as _},
};
use commonware_parallel::Sequential;
use commonware_runtime::{Runner, Spawner, Supervisor as _, deterministic, mocks};
use commonware_stream::Upgrader;
use commonware_utils::{Participant, ordered::Map, test_rng};
use mldsa::{PublicKey as Expanded, hash, round::high_bits, sample::expand_mask};

fn proposal(view: u64, tag: u8) -> Proposal<Digest> {
    Proposal::new(round(view), View::new(view - 1), Sha256::hash(&[&[tag]]))
}

/// Section 2 of specs/simplex-seeded.md, on the calls of the scheme. Validator 1 votes for two blocks of a view, and
/// puts its side half on another view into the second vote. A node that knows the side certificate of the view takes
/// this vote into a list. Two judges then read the pair of votes.
#[test]
fn a_double_voter_spoils_its_side_half() {
    let (mut rng, blocks) = (test_rng(), [proposal(5, 0), proposal(5, 1)]);
    let keys = Keys::new(&mut rng, 4);
    let sign = |i: usize, about: &Proposal<Digest>| Notarize::sign(&keys.marked(i), about.clone()).unwrap();
    let mut spoiled = sign(1, &blocks[1]);
    let mut halves = spoiled.attestation.signature.get().unwrap().clone();
    halves.side = sign(1, &proposal(6, 0)).attestation.signature.get().unwrap().side.clone();
    spoiled.attestation.signature = halves.into();

    for (name, knows, wanted) in [("knows", true, "counts in a list"), ("lacks", false, "is refused")] {
        let node = keys.marked_observer();
        if knows {
            let skipped = Subject::<Digest>::Nullify { round: round(5) };
            let skips: Vec<_> = [0, 2, 3].map(|i| keys.marked(i).sign(skipped).unwrap()).into();
            assert!(node.optimistic_assemble(&mut rng, skipped, skips, [], &Sequential).is_ok());
        }
        let votes = [spoiled.clone(), sign(2, &blocks[1]), sign(3, &blocks[1])].map(|vote| vote.attestation);
        let subject = Subject::Notarize { proposal: &blocks[1] };
        let formed = node.optimistic_assemble(&mut rng, subject, votes.to_vec(), [], &Sequential).ok();
        let counts = formed.is_some_and(|list| {
            list.main.signers().contains(&1)
                && keys.marked_observer().verify_certificate(&mut rng, subject, &list, &Sequential)
        });
        let gave = if counts { "counts in a list" } else { "is refused" };
        played(&format!("the spoiled vote, at a node that {name} the side certificate"), gave, wanted);
    }

    let judge = keys.marked_observer();
    let word = |passes| if passes { "names the voter" } else { "names nobody" };
    for (name, second, both) in [("true", sign(1, &blocks[1]), true), ("false", spoiled, false)] {
        let fault = Activity::ConflictingNotarize(ConflictingNotarize::new(sign(1, &blocks[0]), second));
        let gave = word(fault.verify(&mut rng, &judge, &Sequential));
        played(&format!("a {name} side half, a judge of both halves"), gave, word(both));
        let gave = word(evidence(&mut rng, &judge, &fault).is_some());
        played(&format!("a {name} side half, a judge of the main halves"), gave, word(true));
    }
}

/// Signs with no secret, as if s1 were zero. The hints come from the public key.
fn with_no_secret(key: &VoteKey, message: &[u8]) -> Vec<u8> {
    let set = mldsa::Set::MlDsa65;
    let key = Expanded::expand(set, key.bytes()).unwrap();
    let mu = hash::mu(&key.tr, b"", message).unwrap();
    let mut signature = vec![0; set.sig_len()];
    (0..100).any(|attempt| {
        let (mut z, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
        expand_mask(set, &[attempt; 64], 0, &mut z);
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(set, &p));
        key.assemble(&hash::commitment_hash(set, &mu, &w1), &z, &w1, &mut signature)
    });
    signature
}

/// On the client of the list scheme. The last members of a committee have no vote key, and the committee lists zeros
/// in its place. Member 0 is corrupt. It signs at their places with no secret, and shows a client a finalization and a
/// judge two votes. Such places count among the f, and 1 of 7 lies within this bound. Past it, a client with no test
/// for blank keys takes a false block.
fn places_with_no_key(n: usize, keyless: usize) -> String {
    let keys = Keys::new(&mut test_rng(), n as u32);
    let entry =
        |i: usize| if i < n - keyless { keys.secrets[i].public().clone() } else { VoteKey::new([0; KEY]) };
    let listed = Map::from_iter_dedup((0..n).map(|i| (keys.ids[i].clone(), entry(i))));
    let committee = Voters::<_, chain_scheme::Plain>::new([0; 48], &listed).unwrap().committee().clone();
    let turn =
        Header { height: 39, parent: [1; 48], domain: [2; 48], next: committee.digest(), body: [3; 48] };
    let voters = Voters::named_by(&turn, &listed).unwrap();
    let block = Header { height: 45, parent: [4; 48], domain: turn.digest(), next: [0; 48], body: [5; 48] };
    let about = vote::Proposal { epoch: 1, view: 3, parent: 2, payload: block.digest().to_vec() };
    let (finalize, skip) = (vote::Subject::Finalize(about), vote::Subject::Nullify { epoch: 1, view: 3 });
    let body = vote::body(&finalize);
    let own =
        Party::signer(voters.clone(), &keys.ids[0], keys.secrets[0].clone()).unwrap().sign(&body).unwrap().1;
    let forged = |i| (i, with_no_secret(&entry(i), &vote::message(&turn.digest(), i, &body)));
    let votes: Vec<_> =
        [(0, own.as_ref().to_vec())].into_iter().chain((n - keyless..n).map(forged)).collect();
    let checker = Party::verifier(voters);
    let valid =
        votes[1..].iter().filter(|(i, s)| checker.verify(Participant::new(*i as u32), &body, s)).count();
    let mut bytes = vec![0; list::head(n)];
    bytes[1] = n as u8;
    for (i, signature) in &votes {
        bytes[2 + i / 8] |= 1 << (i % 8);
        bytes.extend(signature);
    }
    let taken = Client::start(40, &turn, &committee.encode()).unwrap().step(&block, 3, 2, &bytes);
    let other = with_no_secret(&entry(n - 1), &vote::message(&turn.digest(), n - 1, &vote::body(&skip)));
    let last = &votes[keyless].1;
    let framed =
        chain_core::evidence::check(&committee, &turn.digest(), n - 1, &finalize, last, &skip, &other);
    format!(
        "{valid} votes pass there, evidence names the last peer {framed}, the client takes the block {taken}"
    )
}

#[test]
fn a_cheater_signs_at_places_with_no_key() {
    for (n, keyless) in [(7, 1), (4, 2), (7, 4)] {
        let nothing =
            "0 votes pass there, evidence names the last peer false, the client takes the block false";
        played(&format!("{keyless} of {n} with no key"), &places_with_no_key(n, keyless), nothing);
    }
}

fn identities<S: Signer>(n: u64) -> Vec<S> {
    let mut keys: Vec<S> = (0..n).map(S::from_seed).collect();
    keys.sort_by_key(|key| key.public_key());
    keys
}

/// Whether a dialer under one namespace links with a listener under another.
fn linked(dialer: &'static [u8], listener: &'static [u8]) -> &'static str {
    deterministic::Runner::timed(LIMIT).start(|context| async move {
        let [d, l] = [0, 1].map(|i| links(identities::<NamedKey>(2)[i].clone()));
        let ((sink_d, stream_l), (sink_l, stream_d)) = (mocks::Channel::init(), mocks::Channel::init());
        let name = l.public_key();
        let listen = context.child("listener").spawn(move |context| async move {
            l.listen(context, listener, 1 << 16, |_| async { true }, stream_l, sink_l).await.is_ok()
        });
        let dialed = d.dial(context.child("dialer"), dialer, 1 << 16, name, stream_d, sink_d).await.is_ok();
        if listen.await.unwrap() && dialed { "linked" } else { "refused" }
    })
}

/// The peers that block peer 0, on the engine of Simplex, if the node behind its links runs this chain or another.
fn blocked(other_chain: bool) -> String {
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let (oracle, relay) = (network_for::<Lists>(&context, &keys.ids).await, relay());
        let secrets: Vec<_> = (0..4).map(|i| VoteSecret::from_seed(&[i; 32])).collect();
        let listed = keys.ids.iter().cloned().zip(secrets.iter().map(|s| s.public().clone()));
        let other = Voters::new([9; 48], &Map::from_iter_dedup(listed)).unwrap();
        let stray = Lists::new(Party::signer(other, &keys.ids[0], secrets[0].clone()).unwrap());
        let mut reporters = Vec::new();
        for i in 0..4 {
            let scheme = if i == 0 && other_chain { stray.clone() } else { keys.lists(i) };
            let turns = InTurn::default();
            reporters.push(validator(&context, &oracle, &relay, &keys.ids[i], scheme, turns).await);
        }
        assert!(reaches(&context, &reporters[3], 10, 120).await);
        let count = oracle.blocked().await.unwrap().iter().filter(|(_, peer)| *peer == keys.ids[0]).count();
        format!("{count} peers block it")
    })
}

/// Peer 0 is honest and serves two chains under one identity key, with a vote key for each. The network leads
/// the links of its second node to the peers of the first chain. The simulated network has no handshake, so the two
/// steps are played apart: whether such a link forms, and what the votes that then cross it draw. The second chain lists
/// the same four names, and in the event the first node does not run.
#[test]
fn a_node_of_a_second_chain_is_led_to_the_first() {
    played("a handshake under the same namespace", linked(b"chain", b"chain"), "linked");
    played("a handshake under another namespace", linked(b"other", b"chain"), "refused");
    played("votes of the node of the second chain", &blocked(true), "3 peers block it");
    played("votes of the node of the first chain", &blocked(false), "0 peers block it");
}
