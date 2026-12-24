//! One calm view among four validators, with the bytes of each object.
#![allow(dead_code)]

use bytes::Bytes;
use chain_locked::{Deliver, Locks, Outbox, locks::members, mocks::Always, mocks::Dealt};
use chain_scheme::{Digest48, Party, Plain, mocks::parties};
use commonware_codec::Encode;
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    certificate::{Scheme as _, Verifier},
    ed25519::PublicKey,
};
use commonware_p2p::{Message, Receiver};
use commonware_parallel::Sequential;
use commonware_runtime::IoBuf;
use commonware_utils::test_rng;
use freshet::{card, members::retirement};
use futures::FutureExt;
use std::{num::NonZeroUsize, sync::Arc};

pub type Scheme = chain_locked::Scheme<PublicKey, Plain>;

/// A channel that gives these messages, and then nothing.
#[derive(Debug)]
pub struct Queue(pub PublicKey, pub Vec<Vec<u8>>);

impl Receiver for Queue {
    type Error = std::io::Error;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<Message<PublicKey>, Self::Error> {
        match self.1.pop() {
            Some(message) => Ok((self.0.clone(), IoBuf::from(message))),
            None => std::future::pending().await,
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

pub struct Four {
    pub who: Vec<PublicKey>,
    pub parties: Vec<Party<PublicKey, Plain>>,
    pub dealt: Dealt,
    pub proposal: Proposal<Digest48>,
    /// The votes of validator 1 to skip, to notarize and to finalize.
    pub votes: [Bytes; 3],
    /// The notarization and the finalization.
    pub certificates: [Bytes; 2],
    /// The card with three vouches, and two calls to retire.
    pub card: Vec<u8>,
    pub calls: Bytes,
}

impl Four {
    pub fn scheme(&self, i: usize, outbox: Outbox) -> Scheme {
        let (session, domain) = (Arc::new(self.dealt.session(Some(i))), self.parties[i].voters().domain());
        let locks = Locks::new(session, domain, 7, Arc::<Always>::default(), Some(outbox), [3; 32].into());
        Scheme::new(self.parties[i].clone(), locks)
    }

    pub fn subjects(&self) -> [Subject<'_, Digest48>; 3] {
        let proposal = &self.proposal;
        [
            Subject::Nullify { round: proposal.round },
            Subject::Notarize { proposal },
            Subject::Finalize { proposal },
        ]
    }

    pub fn new() -> Self {
        let fixture = parties::<Plain, _>(&mut test_rng(), b"chain", 4).0;
        let (voters, parties) = (fixture.verifier.voters(), fixture.schemes);
        let dealt = Dealt::new(4, voters.domain(), 7, 16, &[1; 32], |_, _| ());
        let list =
            |count, body: &[u8]| voters.assemble(count, parties.iter().filter_map(|p| p.sign(body))).unwrap();
        let members = members(&dealt.setting, voters.committee(), voters.domain()).unwrap();
        let vouches = list(3, &card::statement(&members, &dealt.table.tab, &dealt.table.terms));
        let (card, calls) = ([&dealt.card()[..], &vouches].concat(), list(2, &retirement(&dealt.table.tab)));
        let proposal =
            Proposal::new(Round::new(Epoch::new(7), View::new(3)), View::new(2), Digest48([5; 48]));
        let (who, votes, certificates) = (fixture.participants, Default::default(), Default::default());
        let mut four = Four { who, parties, dealt, proposal, votes, certificates, card, calls };
        let (outbox, inbox) = Outbox::new(false);
        let mut formed = Deliver::new(Queue(four.who[0].clone(), Vec::new()), four.who[0].clone(), inbox);
        let schemes: Vec<_> = (0..3).map(|i| four.scheme(i, outbox.clone())).collect();
        let (mut votes, mut certificates) = (Vec::new(), Vec::new());
        for (k, subject) in four.subjects().into_iter().enumerate() {
            let cast: Vec<_> = schemes.iter().map(|scheme| scheme.sign(subject).unwrap()).collect();
            votes.push(cast[1].signature.get().unwrap().encode());
            for scheme in schemes.iter().filter(|_| k > 0) {
                scheme.verify_attestations::<_, Digest48, _>(
                    &mut test_rng(),
                    subject,
                    cast.clone(),
                    &Sequential,
                );
            }
            while let Some(message) = formed.recv().now_or_never() {
                certificates.truncate(k - 1);
                certificates.push(Bytes::copy_from_slice(&message.unwrap().1.as_ref()[1 + 3 + 48..]));
            }
        }
        (four.votes, four.certificates) = (votes.try_into().unwrap(), certificates.try_into().unwrap());
        four
    }
}

pub fn passes(
    scheme: &Scheme,
    subject: Subject<'_, Digest48>,
    certificate: &chain_locked::Certificate,
) -> bool {
    scheme.verify_certificate(&mut test_rng(), subject, certificate, &Sequential)
}
