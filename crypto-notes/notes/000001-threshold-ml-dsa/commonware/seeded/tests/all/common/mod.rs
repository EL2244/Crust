//! Keys, a simulated network and single-epoch validators for the tests.
#![allow(dead_code)]

pub mod toy;

use chain_scheme::{Party, Plain, VoteSecret, Voters};
use chain_seeded::Pair;
use commonware_consensus::{
    Monitor,
    simplex::{
        Engine, ForwardPolicy, SkipBudget, SkipPolicy,
        config::{Config, Floor},
        elector, max_payload_size, mocks,
        scheme::Scheme,
    },
    types::{Epoch, Round, View, ViewDelta},
};
use commonware_cryptography::{PublicKey, Sha256, certificate::Membership, ed25519, sha256};
use commonware_macros::select;
use commonware_p2p::{
    Receiver as ReceiverTrait, Sender as SenderTrait,
    simulated::{self, Link, Network, Oracle, Receiver, Sender},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock, Quota, Supervisor as _,
    buffer::paged::{CacheRef, page_size},
    deterministic::Context,
};
use commonware_utils::{
    NZDuration, NZU32, NZUsize, Participant,
    ordered::{Map, Set},
    probability,
};
use rand_core::CryptoRng;
use std::{num::NonZeroUsize, sync::Arc, time::Duration};
use toy::Toy;

pub type Id = ed25519::PublicKey;
pub type Digest = sha256::Digest;
pub type Lists = chain_scheme::simplex::Scheme<Id>;
/// Lists beside the toy half, which marks the round alone.
pub type Marked = Pair<Lists, Toy>;
/// Lists beside a second list under other keys, which signs the whole subject.
pub type Doubled = Pair<Lists, Lists>;
pub type InTurn = elector::RoundRobin<Sha256>;
pub type Channel<P> = (Sender<P, Context>, Receiver<P>);
pub type Reporter<S, L> = mocks::reporter::Reporter<Context, S, L, Digest>;

pub const NAMESPACE: &[u8] = b"seeded-tests";
pub const EPOCH: Epoch = Epoch::new(7);
pub const QUOTA: Quota = Quota::per_second(NZU32!(512));

/// Simulated time after which a run counts as hung.
pub const LIMIT: Duration = Duration::from_secs(1200);
pub const LINK: Link = Link {
    latency: Duration::from_millis(20),
    jitter: Duration::from_millis(2),
    success_rate: probability!(1.0),
};

pub fn round(view: u64) -> Round {
    Round::new(EPOCH, View::new(view))
}

/// A committee with vote keys, and with the keys of two side halves.
pub struct Keys {
    pub ids: Vec<Id>,
    pub voters: Voters<Id, Plain>,
    pub secrets: Vec<VoteSecret<Plain>>,
    pub toy_key: [u8; 32],
    pub second_voters: Voters<Id, Plain>,
    pub second_secrets: Vec<VoteSecret<Plain>>,
}

impl Keys {
    pub fn new(rng: &mut impl CryptoRng, n: u32) -> Self {
        let (parties, secrets) = chain_scheme::mocks::parties::<Plain, _>(rng, NAMESPACE, n);
        let (ids, voters) = (parties.participants, parties.verifier.voters().clone());
        let mut draw = || {
            let mut bytes = [0; 32];
            rng.fill_bytes(&mut bytes);
            bytes
        };
        let toy_key = draw();
        let second_secrets: Vec<_> = (0..n).map(|_| VoteSecret::from_seed(&draw())).collect();
        let listed = ids.iter().cloned().zip(second_secrets.iter().map(|s| s.public().clone()));
        let second_voters = Voters::new(*voters.domain(), &Map::from_iter_dedup(listed)).unwrap();
        Self { ids, voters, secrets, toy_key, second_voters, second_secrets }
    }

    pub fn set(&self) -> Set<Id> {
        self.voters.participants().clone()
    }

    pub fn lists(&self, i: usize) -> Lists {
        Lists::new(Party::signer(self.voters.clone(), &self.ids[i], self.secrets[i].clone()).unwrap())
    }

    /// A member with no vote key.
    pub fn lists_member(&self, i: usize) -> Lists {
        Lists::new(Party::member(self.voters.clone(), &self.ids[i]).unwrap())
    }

    pub fn lists_observer(&self) -> Lists {
        Lists::new(Party::verifier(self.voters.clone()))
    }

    pub fn toy(&self, i: usize) -> Toy {
        Toy::new(self.set(), self.toy_key, Some(Membership::Signer(Participant::new(i as u32))))
    }

    /// A member that checks the toy half and does not sign it.
    pub fn toy_member(&self, i: usize) -> Toy {
        Toy::new(self.set(), self.toy_key, Some(Membership::Member(Participant::new(i as u32))))
    }

    pub fn second(&self, i: usize) -> Lists {
        let secret = self.second_secrets[i].clone();
        Lists::new(Party::signer(self.second_voters.clone(), &self.ids[i], secret).unwrap())
    }

    pub fn marked(&self, i: usize) -> Marked {
        Pair::new(self.lists(i), self.toy(i)).unwrap()
    }

    pub fn marked_observer(&self) -> Marked {
        Pair::new(self.lists_observer(), Toy::new(self.set(), self.toy_key, None)).unwrap()
    }

    pub fn doubled(&self, i: usize) -> Doubled {
        Pair::new(self.lists(i), self.second(i)).unwrap()
    }
}

/// A network in which all peers are linked with a delay of 20 ms.
pub async fn network<P: PublicKey>(context: &Context, ids: &[P], max_size: u32) -> Oracle<P, Context> {
    let shape = simulated::Config {
        max_size,
        max_peers_per_set: NZUsize!(ids.len()),
        disconnect_on_block: true,
        tracked_peer_sets: NZUsize!(16),
    };
    let (wires, oracle) = Network::new_with_peers(context.child("wires"), shape, ids.to_vec()).await;
    wires.start();
    for (at, near) in ids.iter().enumerate() {
        for far in &ids[at + 1..] {
            oracle.add_link(near.clone(), far.clone(), LINK).await.unwrap();
            oracle.add_link(far.clone(), near.clone(), LINK).await.unwrap();
        }
    }
    oracle
}

pub async fn network_for<S: Scheme<Digest>>(context: &Context, ids: &[Id]) -> Oracle<Id, Context> {
    let largest = max_payload_size::<S, Digest>(ids.len().try_into().unwrap());
    network(context, ids, largest.try_into().unwrap()).await
}

pub async fn channel<P: PublicKey>(oracle: &Oracle<P, Context>, id: &P, number: u64) -> Channel<P> {
    oracle.control(id.clone()).register(number, QUOTA).await.unwrap()
}

pub type Relay = Arc<mocks::relay::Relay<Digest, Id>>;

pub fn relay() -> Relay {
    Arc::new(mocks::relay::Relay::new())
}

/// The unit of the validators' timeouts.
const BEAT: Duration = Duration::from_millis(300);
const JOURNAL_BUFFER: NonZeroUsize = NZUsize!(48 * 1024);
/// Mean and deviation, in milliseconds, of each answer of the application.
const WORK: (f64, f64) = (6.0, 1.5);

/// Starts Commonware's test application, which certifies every payload.
fn application(context: Context, relay: &Relay, id: &Id) -> mocks::application::Mailbox<Digest, Id> {
    let config = mocks::application::Config::<Sha256, _> {
        relay: relay.clone(),
        me: id.clone(),
        propose_latency: WORK,
        verify_latency: WORK,
        certify_latency: WORK,
        should_certify: mocks::application::Certifier::Always,
    };
    let (actor, mailbox) = mocks::application::Application::new(context, config);
    actor.start();
    mailbox
}

/// Starts a validator of one epoch on Commonware's test application, with the given vote channel.
pub async fn validator_on<S, L>(
    context: &Context,
    oracle: &Oracle<Id, Context>,
    relay: &Relay,
    id: &Id,
    (scheme, elector): (S, L),
    votes: (impl SenderTrait<PublicKey = Id>, impl ReceiverTrait<PublicKey = Id>),
) -> Reporter<S, L>
where
    S: Scheme<Digest, PublicKey = Id>,
    L: elector::Config<S>,
{
    let member = context.child("member").with_attribute("id", id);
    let blocks = application(member.child("blocks"), relay, id);
    let watched = mocks::reporter::Config {
        participants: scheme.participants().clone(),
        scheme: scheme.clone(),
        elector: elector.clone(),
    };
    let reporter = Reporter::new(member.child("record"), watched);
    let (certificates, fetches) = (channel(oracle, id, 1).await, channel(oracle, id, 2).await);
    let settings = Config {
        scheme,
        elector,
        blocker: oracle.control(id.clone()),
        automaton: blocks.clone(),
        relay: blocks,
        reporter: reporter.clone(),
        track_historical_votes: false,
        strategy: Sequential,
        partition: format!("journal-{id}"),
        mailbox_size: NZUsize!(384),
        epoch: EPOCH,
        floor: Floor::Genesis(mocks::application::genesis::<Sha256>(EPOCH)),
        replay_buffer: JOURNAL_BUFFER,
        write_buffer: JOURNAL_BUFFER,
        page_cache: CacheRef::new(page_size(4096), NZUsize!(24)),
        leader_timeout: 2 * BEAT,
        certification_timeout: 4 * BEAT,
        timeout_retry: 6 * BEAT,
        view_retention: ViewDelta::new(24),
        skip: SkipPolicy::Enabled { timeout: 9 * BEAT, budget: SkipBudget::Participants },
        fetch_timeout: NZDuration!(3 * BEAT),
        fetch_retry_delay: BEAT,
        forward: ForwardPolicy::Disabled,
    };
    Engine::new(member.child("simplex"), settings).start(votes, certificates, fetches);
    reporter
}

/// Starts a validator on the plain vote channel.
pub async fn validator<S, L>(
    context: &Context,
    oracle: &Oracle<Id, Context>,
    relay: &Relay,
    id: &Id,
    scheme: S,
    elector: L,
) -> Reporter<S, L>
where
    S: Scheme<Digest, PublicKey = Id>,
    L: elector::Config<S>,
{
    let votes = channel(oracle, id, 0).await;
    validator_on(context, oracle, relay, id, (scheme, elector), votes).await
}

/// Whether the validator finalizes `view` or a later one within `seconds` of simulated time.
pub async fn reaches<S, L>(context: &Context, reporter: &Reporter<S, L>, view: u64, seconds: u64) -> bool
where
    S: Scheme<Digest, PublicKey = Id>,
    L: elector::Config<S>,
{
    let (goal, deadline) = (View::new(view), context.current() + Duration::from_secs(seconds));
    let (mut tip, mut newer) = reporter.clone().subscribe().await;
    while tip < goal {
        select! {
            next = newer.recv() => { tip = next.expect("the reporter is alive") },
            _ = context.sleep_until(deadline) => { return false },
        }
    }
    true
}
