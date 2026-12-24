//! Honest validators that are blocked or named, on Commonware's Simplex with lists.
//!
//! Each play drops one demand of specs/simplex-lists.md: deterministic signing (section 3), checked votes for
//! assemble (section 8), and the check Evidence on a reported pair (section 5). The theorem on framing does not rest
//! on links, so the last play grants a stolen key for links. The variant votes-unremembered-hedged also drops the
//! memory of signatures.

#[path = "common-votes/machine.rs"]
mod machine;
#[path = "common-votes/net.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_core::{SIGNATURE, vote::Subject as Core};
use chain_scheme::{Backend, Digest48, Plain, Signature, simplex};
use commonware_codec::{Encode, ReadExt};
use commonware_consensus::{
    simplex::types::{Activity, Certificate, Notarization, Notarize, Proposal, Subject, Vote},
    types::{Epoch, Round, View},
};
use commonware_cryptography::certificate::{Attestation, Scheme as _, Verifier as _};
use commonware_p2p::{Recipients, Sender};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, iter::NonEmpty, test_rng};
use machine::{Hedged, new_process};
use net::{Cast, Net, Scheme, run};

/// Member 0 is down, and nobody cheats. The network cuts member 1 off for six seconds, so members 2 and 3 wait in one
/// view and repeat their nullify votes to each other. Member 2 may restart in this time.
fn repeats<B: Backend>(restart: bool) -> String {
    run(|context| async move {
        new_process();
        let mut net = Net::<B>::new(context, 4, 1).await;
        let disks: Vec<_> = (0..4).map(|_| net.disk()).collect();
        for i in 1..4 {
            net.start(0, i, &disks[i]).await;
        }
        net.reach(0, 1, 5).await;
        net.link(0, |from, to| from == 1 || to == 1, false).await;
        net.sleep(3000).await;
        if restart {
            net.stop(0, 2).await;
            net.start(0, 2, &disks[2]).await;
        }
        net.sleep(3000).await;
        net.link(0, |from, to| from == 1 || to == 1, true).await;
        let before = net.top(0, 3);
        net.sleep(20_000).await;
        let blocked = if net.blocked(0).await.is_empty() { "nobody" } else { "an honest member" };
        let made = match net.top(0, 3) - before {
            0 => "no",
            1..20 => "under 20",
            20..100 => "under 100",
            _ => "100 or more",
        };
        format!("{blocked} is blocked, {made} blocks in the next 20 s")
    })
}

#[test]
fn hedged_votes_block_an_honest_validator() {
    let calm = "nobody is blocked, 100 or more blocks in the next 20 s";
    played("deterministic votes, retries", &repeats::<Plain>(false), calm);
    played("deterministic votes, retries and a restart", &repeats::<Plain>(true), calm);
    played("hedged votes, retries", &repeats::<Hedged>(false), calm);
    let slow = "an honest member is blocked, under 20 blocks in the next 20 s";
    played("hedged votes, retries and a restart", &repeats::<Hedged>(true), slow);
}

type Cast48 = Notarize<Scheme<Plain>, Digest48>;

/// A notarize vote under this index whose signature is bytes of the sender's choice.
fn junk(proposal: Proposal<Digest48>, index: usize) -> Cast48 {
    let signature = Signature::new(Bytes::from(vec![0; SIGNATURE])).unwrap().into();
    Notarize { proposal, attestation: Attestation { signer: Participant::from_usize(index), signature } }
}

/// What the corrupt leader gives member 0 as its vote.
#[derive(Clone, Copy, PartialEq)]
enum Gives {
    TrueVote,
    FalseSignature,
    VoteOnARival,
}

/// What the caller of assemble tests.
#[derive(Clone, Copy, PartialEq)]
enum Tests {
    Nothing,
    EachVoteOnItsOwnBody,
    EachVoteOnOneBody,
    TheResult,
}

/// Member 1 is corrupt and leads view 1. Members 0 and 2 vote for its block. A service of member 0 assembles the
/// votes that it holds for this view, and sends the list to member 3, which lacks it.
fn assembled(gives: Gives, tests: Tests) -> &'static str {
    run(|context| async move {
        let mut net = Net::<Plain>::new(context, 4, 1).await;
        let disk = net.disk();
        net.start(0, 3, &disk).await;
        let (_, mut certificates) = net.listen(0, 0).await;
        let [proposal, rival] = [(); 2].map(|_| {
            let block = Digest48(net.blocks.build(&net.genesis).digest());
            Proposal::new(Round::new(Epoch::new(0), View::new(1)), View::new(0), block)
        });
        let vote =
            |i, on: &Proposal<Digest48>| Notarize::sign(&Scheme::new(net.party(i)), on.clone()).unwrap();
        let given = match gives {
            Gives::TrueVote => vote(1, &proposal),
            Gives::FalseSignature => junk(proposal.clone(), 1),
            Gives::VoteOnARival => vote(1, &rival),
        };
        let service = Scheme::new(net.party(0));
        let passes = |v: &Cast48, proposal: &Proposal<Digest48>| {
            let subject = Subject::Notarize { proposal };
            service.verify_attestation(&mut test_rng(), subject, &v.attestation, &Sequential)
        };
        let held = [vote(0, &proposal), given, vote(2, &proposal)].into_iter().filter(|v| match tests {
            Tests::EachVoteOnItsOwnBody => passes(v, &v.proposal),
            Tests::EachVoteOnOneBody => passes(v, &proposal),
            _ => true,
        });
        let held = NonEmpty::try_new(held.map(|v| v.attestation).collect::<Vec<_>>().into_iter()).unwrap();
        let Ok(certificate) = service.assemble(held, &Sequential) else { return "no list is sent" };
        let subject = Subject::Notarize { proposal: &proposal };
        if tests == Tests::TheResult
            && !service.verify_certificate(&mut test_rng(), subject, &certificate, &Sequential)
        {
            return "no list is sent";
        }
        let list = Certificate::<Scheme<Plain>, _>::Notarization(Notarization { proposal, certificate });
        certificates.send(Recipients::All, list.encode(), true);
        net.sleep(300).await;
        let blocked = net.blocked(0).await.contains(&(3, 0));
        if blocked { "the honest sender is blocked" } else { "the list is sent, and nobody is blocked" }
    })
}

#[test]
fn a_list_of_unchecked_votes_blocks_its_honest_sender() {
    use {Gives::*, Tests::*};
    let (fine, none, blocked) =
        ("the list is sent, and nobody is blocked", "no list is sent", "the honest sender is blocked");
    for (name, gives, tests, wanted) in [
        ("a true vote, no test", TrueVote, Nothing, fine),
        ("a true vote, votes tested on one body", TrueVote, EachVoteOnOneBody, fine),
        ("a true vote, result tested", TrueVote, TheResult, fine),
        ("a false signature, no test", FalseSignature, Nothing, blocked),
        ("a false signature, votes tested on one body", FalseSignature, EachVoteOnOneBody, none),
        ("a false signature, result tested", FalseSignature, TheResult, none),
        ("a vote on a rival, each vote tested on its own body", VoteOnARival, EachVoteOnItsOwnBody, blocked),
        ("a vote on a rival, votes tested on one body", VoteOnARival, EachVoteOnOneBody, none),
        ("a vote on a rival, result tested", VoteOnARival, TheResult, none),
    ] {
        played(&format!("assemble, {name}"), assembled(gives, tests), wanted);
    }
}

/// Member 0 is honest and down. A thief holds the key of its links and not its vote key, and sends two rival votes
/// with false signatures. The application of member 1 names the signer of each reported pair on which it acts.
fn reported(acts: fn(&Net<Plain>, &Cast, &Cast) -> bool) -> String {
    run(|context| async move {
        let mut net = Net::<Plain>::new(context, 4, 1).await;
        for i in 1..4 {
            let disk = net.disk();
            net.start(0, i, &disk).await;
        }
        let (mut votes, _) = net.listen(0, 0).await;
        net.reach(0, 1, 5).await;
        // As soon as it hears of a new view, the thief aims at the next one, which another member leads.
        let newest = |net: &Net<Plain>| {
            let views = (1..4).flat_map(|from| net.heard(0, 0, from)).map(|cast| match cast.subject {
                Core::Notarize(p) => p.view,
                _ => 0,
            });
            views.max().unwrap()
        };
        let old = newest(&net);
        while newest(&net) == old || newest(&net) % 4 == 3 {
            net.sleep(1).await;
        }
        let view = newest(&net) + 1;
        for byte in [1, 2] {
            let round = Round::new(Epoch::new(0), View::new(view));
            let vote = junk(Proposal::new(round, View::new(view - 1), Digest48([byte; 48])), 0);
            votes.send(Recipients::All, Vote::Notarize(vote).encode(), true);
        }
        net.sleep(1000).await;
        let rivals = |report: &Activity<_, _>| matches!(report, Activity::ConflictingNotarize(_));
        let pairs = net.reports(0, 1).into_iter().filter(rivals).map(|report| {
            // A pair is encoded as its two votes in turn.
            let mut bytes = report.encode().slice(1..);
            [(); 2].map(|_| {
                let vote = Cast48::read(&mut bytes).unwrap();
                Cast {
                    signer: vote.attestation.signer.into(),
                    subject: simplex::subject(&Subject::Notarize { proposal: &vote.proposal }),
                    signature: vote.attestation.signature.get().unwrap().as_ref().to_vec(),
                }
            })
        });
        let pairs: Vec<_> = pairs.collect();
        let named: Vec<_> = pairs.iter().filter(|[x, y]| acts(&net, x, y)).map(|[x, _]| x.signer).collect();
        format!("pairs reported {}, members named {named:?}", pairs.len())
    })
}

#[test]
fn a_reported_pair_is_no_evidence_before_the_check() {
    played("reports are checked", &reported(Net::evidence), "pairs reported 1, members named []");
    played("reports are not checked", &reported(|_, _, _| true), "pairs reported 1, members named [0]");
}
