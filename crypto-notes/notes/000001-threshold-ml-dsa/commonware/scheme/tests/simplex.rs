//! Unpatched Simplex on lists, in Commonware's deterministic runtime with its published mocks.

use chain_core::{KEY, SIGNATURE, committee::quorum, evidence, list, vote};
use chain_scheme::{
    Backend, Digest48, Party, RustCrypto, Shake48, VoteSecret, Voters, mocks::parties, simplex,
};
use commonware_codec::{Encode, ReadExt};
use commonware_consensus::{
    Monitor,
    simplex::{
        Config, Engine, Floor, ForwardPolicy, SkipBudget, SkipPolicy,
        elector::RoundRobin,
        max_payload_size,
        mocks::{application, conflicter, equivocator, impersonator, nuller, relay::Relay, reporter},
        types::{Activity, Finalize, Notarize, Nullify, Proposal, Subject},
    },
    types::{Epoch, View, ViewDelta},
};
use commonware_cryptography::{certificate::Attestation, ed25519::PublicKey};
use commonware_p2p::{
    max_message_size,
    simulated::{self, Link, Network, Oracle},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock, Handle, Quota, Runner, Supervisor,
    buffer::paged::{CacheRef, page_size},
    deterministic::{self, Context},
};
use commonware_utils::{NZDuration, NZU32, NZUsize, TestRng, ordered::Map, probability, test_rng};
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU32,
    sync::Arc,
    time::Duration,
};

type Scheme<B> = simplex::Scheme<PublicKey, B>;
type Reporter<B> = reporter::Reporter<TestRng, Scheme<B>, RoundRobin<Shake48>, Digest48>;

const EPOCH: Epoch = Epoch::new(7);
const LINK: Link = Link {
    latency: Duration::from_millis(20),
    jitter: Duration::from_millis(5),
    success_rate: probability!(1.0),
};
/// Messages in a second to one peer on one channel: more than any run sends.
const RATE: NonZeroU32 = NZU32!(4_000);

/// What one validator does.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    Honest,
    Offline,
    /// Runs the protocol with a key that the others do not list for it.
    Unlisted,
    Conflicter,
    Equivocator,
    Impersonator,
    Nuller,
}
use Role::*;

struct Net<B: Backend> {
    context: Context,
    oracle: Oracle<PublicKey, Context>,
    who: Vec<PublicKey>,
    secrets: Vec<VoteSecret<B>>,
    voters: Voters<PublicKey, B>,
    relay: Arc<Relay<Digest48, PublicKey>>,
    /// The reporters of honest validators, one for each start.
    reporters: Vec<(usize, Reporter<B>)>,
    engines: BTreeMap<usize, Handle<()>>,
}

impl<B: Backend> Net<B> {
    async fn start(context: Context, roles: &[Role]) -> Self {
        let n = roles.len() as u32;
        let (fixture, secrets) = parties::<B, _>(&mut test_rng(), b"chain", n);
        let limits = simulated::Config {
            disconnect_on_block: true,
            max_peers_per_set: NZUsize!(roles.len()),
            max_size: max_message_size(&[max_payload_size::<Scheme<B>, Digest48>(n)]),
            tracked_peer_sets: NZUsize!(1),
        };
        let everyone = fixture.participants.iter().cloned();
        let (wires, oracle) = Network::new_with_peers(context.child("wires"), limits, everyone).await;
        wires.start();
        let mut net = Net {
            context,
            oracle,
            who: fixture.participants,
            secrets,
            voters: fixture.verifier.voters().clone(),
            relay: Arc::new(Relay::new()),
            reporters: Vec::new(),
            engines: BTreeMap::new(),
        };
        net.link(|_, _| true, true).await;
        for (i, role) in roles.iter().enumerate() {
            net.launch(i, *role).await;
        }
        net
    }

    /// Adds or removes the links between the pairs chosen.
    async fn link(&mut self, chosen: impl Fn(usize, usize) -> bool, up: bool) {
        let places = 0..self.who.len();
        let pairs = places.clone().flat_map(|i| places.clone().map(move |j| (i, j)));
        for (i, j) in pairs.filter(|&(i, j)| i != j && chosen(i, j)) {
            let (from, to) = (self.who[i].clone(), self.who[j].clone());
            let done = match up {
                true => self.oracle.add_link(from, to, LINK).await,
                false => self.oracle.remove_link(from, to).await,
            };
            done.unwrap();
        }
    }

    /// A party that remembers nothing, as after a start of the process.
    fn scheme(&self, i: usize, role: Role) -> Scheme<B> {
        let (mut voters, mut secret) = (self.voters.clone(), self.secrets[i].clone());
        if role == Unlisted {
            secret = VoteSecret::from_seed(&[9; 32]);
            let mut keys: Vec<_> = self.secrets.iter().map(|s| s.public().clone()).collect();
            keys[i] = secret.public().clone();
            let members = Map::from_parts(voters.participants().clone(), keys).unwrap();
            voters = Voters::new(*voters.domain(), &members).unwrap();
        }
        Scheme::new(Party::signer(voters, &self.who[i], secret).unwrap())
    }

    /// Starts the mock application of a validator. Its delays are a mean and a deviation in milliseconds.
    fn application(&self, context: &Context, me: PublicKey) -> application::Mailbox<Digest48, PublicKey> {
        let config = application::Config::<Shake48, _> {
            me,
            relay: self.relay.clone(),
            should_certify: application::Certifier::Always,
            propose_latency: (14.0, 3.0),
            verify_latency: (9.0, 2.0),
            certify_latency: (6.0, 1.5),
        };
        let (actor, mailbox) = application::Application::new(context.child("blocks"), config);
        actor.start();
        mailbox
    }

    async fn launch(&mut self, i: usize, role: Role) {
        if role == Offline {
            return;
        }
        let me = self.who[i].clone();
        // Only honest validators start again, and each start leaves a reporter.
        let earlier = self.reporters.iter().filter(|(place, _)| *place == i).count();
        let context = self.context.child("member").with_attribute("life", format!("{i}.{earlier}"));
        let control = self.oracle.control(me.clone());
        let open = async |channel| control.register(channel, Quota::per_second(RATE)).await.unwrap();
        let (votes, certificates, resolver) = (open(21).await, open(22).await, open(23).await);
        let scheme = self.scheme(i, role);
        let handle = match role {
            Conflicter => {
                conflicter::Conflicter::<_, _, Shake48>::new(context, conflicter::Config { scheme })
                    .start(votes)
            }
            Impersonator => {
                impersonator::Impersonator::<_, _, Shake48>::new(context, impersonator::Config { scheme })
                    .start(votes)
            }
            Nuller => nuller::Nuller::<_, _, Shake48>::new(context, nuller::Config { scheme }).start(votes),
            Equivocator => {
                let config = equivocator::Config::<_, _, Shake48> {
                    scheme,
                    elector: RoundRobin::<Shake48>::default(),
                    epoch: EPOCH,
                    relay: self.relay.clone(),
                };
                equivocator::Equivocator::new(context, config).start(votes, certificates)
            }
            _ => {
                let elector = RoundRobin::<Shake48>::default();
                let watch = reporter::Config {
                    elector: elector.clone(),
                    participants: self.voters.participants().clone(),
                    scheme: scheme.clone(),
                };
                let reporter = Reporter::new(test_rng(), watch);
                if role == Honest {
                    self.reporters.push((i, reporter.clone()));
                }
                let blocks = self.application(&context, me);
                let config = Config {
                    // The committee.
                    scheme,
                    elector,
                    epoch: EPOCH,
                    floor: Floor::Genesis(application::genesis::<Shake48>(EPOCH)),
                    // What surrounds the engine.
                    automaton: blocks.clone(),
                    relay: blocks,
                    reporter,
                    blocker: control,
                    strategy: Sequential,
                    mailbox_size: NZUsize!(384),
                    // The journal: its name is that of the place, for all lives.
                    partition: format!("votes_of_{i}"),
                    page_cache: CacheRef::new(page_size(2048), NZUsize!(24)),
                    write_buffer: NZUsize!(48 << 10),
                    replay_buffer: NZUsize!(96 << 10),
                    view_retention: ViewDelta::new(24),
                    track_historical_votes: true,
                    // Patience.
                    leader_timeout: Duration::from_millis(450),
                    certification_timeout: Duration::from_millis(750),
                    timeout_retry: Duration::from_millis(650),
                    skip: SkipPolicy::Enabled {
                        timeout: Duration::from_millis(3_500),
                        budget: SkipBudget::Participants,
                    },
                    fetch_timeout: NZDuration!(Duration::from_millis(380)),
                    fetch_retry_delay: Duration::from_millis(70),
                    forward: ForwardPolicy::Disabled,
                };
                Engine::new(context.child("simplex"), config).start(votes, certificates, resolver)
            }
        };
        self.engines.insert(i, handle);
    }

    /// Waits until the newest life of each honest validator has finalized this view or a later one.
    async fn reach(&mut self, view: u64) {
        // A later entry for a place replaces an earlier one.
        let newest: BTreeMap<_, _> = self.reporters.iter().cloned().collect();
        for mut reporter in newest.into_values() {
            let (mut seen, mut news) = reporter.subscribe().await;
            while seen < View::new(view) {
                seen = news.recv().await.unwrap();
            }
        }
    }

    /// The highest view that an honest validator has finalized.
    fn top(&self) -> u64 {
        let views = |r: &Reporter<B>| r.finalizations.lock().keys().map(|v| v.get()).max();
        self.reporters.iter().filter_map(|(_, r)| views(r)).max().unwrap_or(0)
    }

    /// Each finalization passes the check of the core, and no view has two final blocks.
    fn assert_one_chain(&self) {
        let mut blocks = BTreeMap::new();
        let (committee, domain) = (self.voters.committee(), self.voters.domain());
        for (_, reporter) in &self.reporters {
            assert_eq!(*reporter.invalid_certificates.lock(), 0);
            for (view, (finalization, _)) in reporter.finalizations.lock().iter() {
                let proposal = &finalization.proposal;
                assert_eq!(blocks.entry(*view).or_insert(proposal.payload), &proposal.payload);
                let body = simplex::body(&Subject::Finalize { proposal });
                let bytes = finalization.certificate.bytes();
                assert!(list::check(committee, domain, &body, quorum(self.who.len()), bytes));
            }
        }
        assert!(!blocks.is_empty());
    }

    /// How many invalid votes the reporters of honest validators saw. Simplex reports votes of past
    /// views unchecked.
    fn invalid_votes(&self) -> usize {
        self.reporters.iter().map(|(_, r)| *r.invalid_votes.lock()).sum()
    }

    /// The validators that honest ones have blocked.
    async fn blocked(&self) -> BTreeSet<usize> {
        let index = |key: &PublicKey| self.who.iter().position(|k| k == key).unwrap();
        let honest: BTreeSet<usize> = self.reporters.iter().map(|r| r.0).collect();
        let pairs = self.oracle.blocked().await.unwrap();
        pairs.iter().filter(|(by, _)| honest.contains(&index(by))).map(|(_, whom)| index(whom)).collect()
    }

    /// The validators against which honest ones report evidence. Each piece passes the check of the
    /// core, read from its bytes as an outsider would.
    fn accused(&self) -> BTreeSet<usize> {
        let mut accused = BTreeSet::new();
        let mut hold =
            |a: vote::Subject, x: &Attestation<Scheme<B>>, b: vote::Subject, y: &Attestation<Scheme<B>>| {
                let bytes = |vote: &Attestation<Scheme<B>>| vote.signature.get().unwrap().as_ref().to_vec();
                let (committee, domain, index) =
                    (self.voters.committee(), self.voters.domain(), usize::from(x.signer));
                assert!(evidence::check(committee, domain, index, &a, &bytes(x), &b, &bytes(y)));
                accused.insert(index);
            };
        fn notarize(proposal: &Proposal<Digest48>) -> vote::Subject {
            simplex::subject(&Subject::Notarize { proposal })
        }
        fn finalize(proposal: &Proposal<Digest48>) -> vote::Subject {
            simplex::subject(&Subject::Finalize { proposal })
        }
        for (_, reporter) in &self.reporters {
            for fault in reporter.faults.lock().values().flat_map(|views| views.values().flatten()) {
                // A piece is encoded as its two votes in turn.
                let mut bytes = fault.encode().slice(1..);
                match fault {
                    Activity::ConflictingNotarize(_) => {
                        let x = Notarize::<Scheme<B>, Digest48>::read(&mut bytes).unwrap();
                        let y = Notarize::<Scheme<B>, Digest48>::read(&mut bytes).unwrap();
                        hold(notarize(&x.proposal), &x.attestation, notarize(&y.proposal), &y.attestation);
                    }
                    Activity::ConflictingFinalize(_) => {
                        let x = Finalize::<Scheme<B>, Digest48>::read(&mut bytes).unwrap();
                        let y = Finalize::<Scheme<B>, Digest48>::read(&mut bytes).unwrap();
                        hold(finalize(&x.proposal), &x.attestation, finalize(&y.proposal), &y.attestation);
                    }
                    Activity::NullifyFinalize(_) => {
                        let x = Nullify::<Scheme<B>>::read(&mut bytes).unwrap();
                        let y = Finalize::<Scheme<B>, Digest48>::read(&mut bytes).unwrap();
                        let skip = simplex::subject(&Subject::Nullify::<Digest48> { round: x.round });
                        hold(skip, &x.attestation, finalize(&y.proposal), &y.attestation);
                    }
                    _ => panic!("a fault of another kind"),
                }
                assert!(bytes.is_empty());
            }
        }
        accused
    }
}

fn run<F: Future<Output = ()>>(seed: u64, test: impl FnOnce(Context) -> F) {
    let config = deterministic::Config::new().with_seed(seed).with_timeout(Some(Duration::from_secs(600)));
    deterministic::Runner::new(config).start(test);
}

/// Runs to view 40, and gives who was blocked and who was accused.
async fn play(context: Context, roles: &[Role]) -> (BTreeSet<usize>, BTreeSet<usize>) {
    let mut net = Net::<RustCrypto>::start(context, roles).await;
    net.reach(40).await;
    net.assert_one_chain();
    assert_eq!(net.invalid_votes() > 0, roles.contains(&Unlisted));
    (net.blocked().await, net.accused())
}

#[test]
fn all_online() {
    run(0, |context| async move {
        assert_eq!(play(context, &[Honest; 7]).await, Default::default());
    });
}

#[test]
fn f_offline_go_on_and_one_more_halts() {
    run(0, |context| async move {
        let roles = [Offline, Honest, Honest, Offline, Honest, Honest, Honest];
        assert_eq!(play(context, &roles).await, Default::default());
    });
    run(0, |context| async move {
        let net = Net::<RustCrypto>::start(context, &[Offline, Honest, Honest, Offline]).await;
        net.context.sleep(Duration::from_secs(30)).await;
        assert_eq!(net.top(), 0);
    });
}

#[test]
fn cheaters_are_blocked_and_double_votes_are_evidence() {
    let zero = BTreeSet::from([0]);
    for (role, evidence) in [(Conflicter, true), (Nuller, true), (Impersonator, false), (Unlisted, false)] {
        for seed in 0..2 {
            let zero = zero.clone();
            run(seed, move |context| async move {
                let (blocked, accused) = play(context, &[role, Honest, Honest, Honest]).await;
                assert_eq!(blocked, zero);
                assert_eq!(accused, if evidence { zero } else { BTreeSet::new() });
            });
        }
    }
}

#[test]
fn an_equivocating_leader_splits_nothing() {
    for seed in 0..3 {
        run(seed, |context| async move {
            let roles = [Equivocator, Honest, Honest, Honest, Honest, Honest, Honest];
            let (blocked, accused) = play(context, &roles).await;
            assert!(blocked.iter().chain(&accused).all(|i| *i == 0));
        });
    }
}

#[test]
fn a_partition_halts_and_heals() {
    run(0, |context| async move {
        let mut net = Net::<RustCrypto>::start(context, &[Honest; 7]).await;
        net.reach(10).await;
        let across = |i: usize, j: usize| (i < 3) != (j < 3);
        net.link(across, false).await;
        net.context.sleep(Duration::from_secs(2)).await;
        let top = net.top();
        net.context.sleep(Duration::from_secs(20)).await;
        assert_eq!(net.top(), top);
        net.link(across, true).await;
        net.reach(top + 20).await;
        net.assert_one_chain();
        assert_eq!((net.blocked().await, net.accused()), Default::default());
    });
}

#[test]
fn a_validator_that_was_cut_off_catches_up() {
    run(0, |context| async move {
        let mut net = Net::<RustCrypto>::start(context, &[Honest; 4]).await;
        net.reach(5).await;
        let three = |i: usize, j: usize| i == 3 || j == 3;
        net.link(three, false).await;
        net.context.sleep(Duration::from_secs(20)).await;
        let top = net.top();
        assert!(top > 30);
        net.link(three, true).await;
        net.reach(top + 10).await;
        net.assert_one_chain();
        assert_eq!((net.blocked().await, net.accused()), Default::default());
    });
}

#[test]
fn restarts_in_a_stalled_view_block_nobody() {
    // With one of four offline and the links of a second cut, all three retry their nullify votes.
    // The second restarts in this state, and signs its vote again with nothing remembered.
    run(0, |context| async move {
        let mut net = Net::<RustCrypto>::start(context, &[Offline, Honest, Honest, Honest]).await;
        for round in 0..3 {
            net.reach(10 * round + 5).await;
            net.link(|i, j| i != 1 && j == 1, false).await;
            net.context.sleep(Duration::from_secs(3)).await;
            let engine = net.engines.remove(&1).unwrap();
            engine.abort();
            let _ = engine.await;
            net.launch(1, Honest).await;
            net.context.sleep(Duration::from_secs(3)).await;
            net.link(|i, j| i != 1 && j == 1, true).await;
        }
        let top = net.top();
        net.reach(top + 10).await;
        net.assert_one_chain();
        assert_eq!((net.blocked().await, net.accused()), Default::default());
    });
}

/// The control: a backend that accepts each signature.
#[derive(Clone, Debug)]
struct Blind;

impl Backend for Blind {
    type Secret = <RustCrypto as Backend>::Secret;
    type Public = ();

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        RustCrypto::generate(seed)
    }

    fn expand(_: &[u8; KEY]) {}

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        RustCrypto::sign(secret, message)
    }

    fn verify(_: &(), _: &[u8], _: &[u8]) -> bool {
        true
    }
}

async fn top_with_a_needed_unlisted_key<B: Backend>(context: Context) -> u64 {
    let net = Net::<B>::start(context, &[Unlisted, Offline, Honest, Honest]).await;
    net.context.sleep(Duration::from_secs(30)).await;
    net.top()
}

#[test]
fn an_unlisted_key_completes_no_quorum() {
    run(
        0,
        |context| async move { assert_eq!(top_with_a_needed_unlisted_key::<RustCrypto>(context).await, 0) },
    );
    run(0, |context| async move { assert!(top_with_a_needed_unlisted_key::<Blind>(context).await > 10) });
}
