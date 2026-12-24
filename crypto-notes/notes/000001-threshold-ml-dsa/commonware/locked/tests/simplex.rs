//! Unpatched Simplex on Freshet, in Commonware's deterministic runtime with its published mocks.

use chain_core::SIGNATURE;
use chain_locked::{
    Certificate, Deliver, Locks, Outbox, Rule, Trim, Vote,
    locks::message,
    mocks::{Always, Dealt},
};
use chain_scheme::{Digest48, Party, Plain, Shake48, VoteSecret, Voters, mocks::parties, simplex};
use commonware_actor::{Feedback, Unreliable};
use commonware_codec::FixedSize;
use commonware_consensus::{
    Monitor,
    simplex::{
        Config, Engine, Floor, ForwardPolicy, SkipBudget, SkipPolicy,
        elector::RoundRobin,
        max_payload_size,
        mocks::{application, conflicter, equivocator, nuller, relay::Relay, reporter},
    },
    types::{Epoch, View, ViewDelta},
};
use commonware_cryptography::ed25519::PublicKey;
use commonware_p2p::{
    CheckedSender, LimitedSender, Recipients, max_message_size,
    simulated::{self, Link, Network, Oracle},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock, Handle, IoBuf, IoBufs, Quota, Runner, Supervisor,
    buffer::paged::{CacheRef, page_size},
    deterministic::{self, Context},
};
use commonware_utils::{NZDuration, NZU32, NZUsize, TestRng, probability, test_rng};
use freshet::{card::salted, dealer};
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU32,
    sync::{Arc, atomic::Ordering::SeqCst},
    time::{Duration, SystemTime},
};

type Scheme = chain_locked::Scheme<PublicKey, Plain>;
type Reporter = reporter::Reporter<TestRng, Scheme, RoundRobin<Shake48>, Digest48>;

const EPOCH: Epoch = Epoch::new(7);
const VIEWS: usize = 40;
const LINK: Link = Link {
    latency: Duration::from_millis(20),
    jitter: Duration::from_millis(5),
    success_rate: probability!(1.0),
};
/// Messages in a second to one peer on one channel: more than any run sends.
const RATE: NonZeroU32 = NZU32!(4_000);

/// What one validator does.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Role {
    Honest,
    /// Honest, with the card alone.
    LeftOut,
    /// Honest, in an epoch with no session.
    OnLists,
    Offline,
    FalseRows,
    FalseShares,
    /// Sends rows that do not decode.
    BrokenRows,
    /// Sends true rows only in the views of the first two leaders.
    Picky,
    Conflicter,
    Equivocator,
    Nuller,
}
use Role::*;

/// Changes the votes of a cheater above `Trim`.
#[derive(Clone, Debug)]
struct Tamper<C>(C, Role, usize);

impl<C: LimitedSender> LimitedSender for Tamper<C> {
    type PublicKey = C::PublicKey;
    type Checked<'a>
        = Tamper<C::Checked<'a>>
    where
        Self: 'a;

    fn check(&mut self, recipients: Recipients<Self::PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        Ok(Tamper(self.0.check(recipients)?, self.1, self.2))
    }
}

impl<C: CheckedSender> CheckedSender for Tamper<C> {
    type PublicKey = C::PublicKey;

    fn recipients(&self) -> Vec<Self::PublicKey> {
        self.0.recipients()
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        let mut bytes = message.into().coalesce().as_ref().to_vec();
        let vote = bytes.len() - Vote::SIZE;
        let row = vote + if bytes[vote] == 1 { 1 + SIGNATURE + 48 } else { 1 + 40 };
        // Each signer lies by another amount, so that no two lies cancel.
        let lie = 1 << (bytes[vote - 1] % 8);
        match (self.1, bytes[vote]) {
            (FalseRows, 1 | 2) => bytes[row] ^= lie,
            (Picky, 1 | 2) if (EPOCH.get() + u64::from(bytes[2])) % 7 > 1 => bytes[row] ^= lie,
            (BrokenRows, 1 | 2) => bytes[row + 25] = 0xff,
            // The lowest bit of the last value, so that the share still decodes.
            (FalseShares, 2) => bytes[vote + self.2 - 2] ^= 2,
            _ => {}
        }
        self.0.send(IoBuf::from(bytes), priority)
    }
}

struct Net {
    context: Context,
    oracle: Oracle<PublicKey, Context>,
    who: Vec<PublicKey>,
    secrets: Vec<VoteSecret<Plain>>,
    voters: Voters<PublicKey, Plain>,
    dealt: Dealt,
    rule: Arc<Always>,
    relay: Arc<Relay<Digest48, PublicKey>>,
    /// The reporters of honest validators, one for each start.
    reporters: Vec<(usize, Reporter)>,
    engines: BTreeMap<usize, Handle<()>>,
}

impl Net {
    async fn start(context: Context, roles: &[Role], spoil: impl Fn(usize, &mut dealer::View)) -> Self {
        let n = roles.len() as u32;
        let (fixture, secrets) = parties::<Plain, _>(&mut test_rng(), b"chain", n);
        let limits = simulated::Config {
            disconnect_on_block: true,
            max_peers_per_set: NZUsize!(roles.len()),
            max_size: max_message_size(&[max_payload_size::<Scheme, Digest48>(n)]),
            tracked_peer_sets: NZUsize!(1),
        };
        let everyone = fixture.participants.iter().cloned();
        let (wires, oracle) = Network::new_with_peers(context.child("wires"), limits, everyone).await;
        wires.start();
        let voters = fixture.verifier.voters().clone();
        let mut net = Net {
            context,
            oracle,
            who: fixture.participants,
            secrets,
            dealt: Dealt::new(roles.len(), voters.domain(), EPOCH.get(), VIEWS, &[1; 32], spoil),
            voters,
            rule: Arc::default(),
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

    /// A scheme that knows the card alone.
    fn verifier(&self) -> Scheme {
        let (session, rule) = (Arc::new(self.dealt.session(None)), self.rule.clone());
        let locks = Locks::new(session, self.voters.domain(), EPOCH.get(), rule, None, [0; 32].into());
        Scheme::new(Party::verifier(self.voters.clone()), locks)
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
        let (sender, receiver) = open(21).await;
        let votes = (Tamper(Trim(sender), role, self.dealt.setting.second_len()), Trim(receiver));
        let (sender, receiver) = open(22).await;
        let (outbox, inbox) = Outbox::new(false);
        let certificates = (sender, Deliver::new(receiver, me.clone(), inbox));
        let resolver = open(23).await;
        let session = self.dealt.session((role != LeftOut).then_some(i));
        let honest = [Honest, LeftOut, OnLists].contains(&role);
        let rule: Arc<dyn Rule> = if honest { self.rule.clone() } else { Arc::<Always>::default() };
        let domain = self.voters.domain();
        let mut locks =
            Locks::new(Arc::new(session), domain, EPOCH.get(), rule, Some(outbox), [i as u8; 32].into());
        locks.iter_mut().for_each(|locks| locks.forgets = [Conflicter, Equivocator].contains(&role));
        let party = Party::signer(self.voters.clone(), &me, self.secrets[i].clone()).unwrap();
        let scheme = Scheme::new(party, (role != OnLists).then_some(locks.unwrap()));
        let handle = match role {
            Conflicter => {
                conflicter::Conflicter::<_, _, Shake48>::new(context, conflicter::Config { scheme })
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
                    scheme: self.verifier(),
                };
                let reporter = Reporter::new(test_rng(), watch);
                if honest {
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

    fn top(&self) -> u64 {
        let views = |r: &Reporter| r.finalizations.lock().keys().map(|v| v.get()).max();
        self.reporters.iter().filter_map(|(_, r)| views(r)).max().unwrap_or(0)
    }

    /// No view has two final blocks, and stock verifiers accept each signature. It gives the views that are final on
    /// one signature and those that are final on a list.
    fn finals(&self) -> (BTreeSet<u64>, BTreeSet<u64>) {
        let (mut blocks, mut signed, mut listed) = (BTreeMap::new(), BTreeSet::new(), BTreeSet::new());
        for (_, reporter) in &self.reporters {
            assert_eq!(*reporter.invalid_certificates.lock(), 0);
            for (view, (finalization, _)) in reporter.finalizations.lock().iter() {
                let proposal = &finalization.proposal;
                assert_eq!(blocks.entry(*view).or_insert(proposal.payload), &proposal.payload);
                match &finalization.certificate {
                    Certificate::Signed(bytes) if signed.insert(view.get()) => {
                        let message = salted(
                            &bytes[..48],
                            &message(self.voters.domain(), &simplex::proposal(proposal)),
                        );
                        let key = &self.dealt.table.terms.keys;
                        harness::stock::assert_verifies(key, b"", &message, &bytes[48..]);
                    }
                    Certificate::List(_) => drop(listed.insert(view.get())),
                    _ => {}
                }
            }
        }
        (signed, listed)
    }

    async fn blocked(&self) -> BTreeSet<usize> {
        let index = |key: &PublicKey| self.who.iter().position(|k| k == key).unwrap();
        let honest: BTreeSet<usize> = self.reporters.iter().map(|r| r.0).collect();
        let pairs = self.oracle.blocked().await.unwrap();
        pairs.iter().filter(|(by, _)| honest.contains(&index(by))).map(|(_, whom)| index(whom)).collect()
    }
}

fn run<F: Future<Output = ()>>(seed: u64, test: impl FnOnce(Context) -> F) {
    let config = deterministic::Config::new().with_seed(seed).with_timeout(Some(Duration::from_secs(600)));
    deterministic::Runner::new(config).start(test);
}

/// Runs past the table. It gives the number of signed views from the third on, since a fresh engine skips leaders
/// that it has not heard yet, and who was blocked.
async fn play(context: Context, roles: &[Role]) -> (usize, BTreeSet<usize>) {
    let mut net = Net::start(context, roles, |_, _| ()).await;
    net.reach(VIEWS as u64 + 5).await;
    let (signed, listed) = net.finals();
    assert!(listed.iter().all(|view| *view > VIEWS as u64) && !listed.is_empty());
    assert_eq!(net.rule.0.load(SeqCst), 0);
    (signed.range(3..).count(), net.blocked().await)
}

#[test]
fn each_view_of_the_table_is_final_on_one_signature() {
    for n in [4, 7, 10] {
        run(0, move |context| async move {
            assert_eq!(play(context, &vec![Honest; n]).await, (VIEWS - 2, BTreeSet::new()));
        });
    }
}

#[test]
fn the_views_lost_at_the_start_are_those_lost_on_lists() {
    async fn first(context: Context, role: Role) -> BTreeSet<u64> {
        let mut net = Net::start(context, &[role; 7], |_, _| ()).await;
        net.reach(5).await;
        let (signed, listed) = net.finals();
        assert!(if role == Honest { listed.is_empty() } else { signed.is_empty() });
        signed.union(&listed).copied().filter(|view| *view <= 5).collect()
    }
    let runner = || deterministic::Runner::new(deterministic::Config::new().with_seed(0));
    let locked = runner().start(|context| first(context, Honest));
    assert_eq!(locked, runner().start(|context| first(context, OnLists)));
    assert!(locked.len() < 5);
}

#[test]
fn f_silent_or_left_out_go_on_and_one_more_halts() {
    for role in [Offline, LeftOut] {
        run(0, move |context| async move {
            let (signed, blocked) =
                play(context, &[role, Honest, Honest, role, Honest, Honest, Honest]).await;
            assert!(signed >= if role == LeftOut { VIEWS - 2 } else { 27 } && blocked.is_empty());
        });
    }
    run(0, |context| async move {
        let net = Net::start(context, &[Offline, Honest, Honest, Offline], |_, _| ()).await;
        net.context.sleep(Duration::from_secs(30)).await;
        assert_eq!(net.top(), 0);
    });
}

#[test]
fn false_rows_and_shares_stop_nothing_and_block_nobody() {
    for roles in [[FalseRows; 2], [FalseShares; 2], [FalseRows, FalseShares]] {
        run(0, move |context| async move {
            let roles = [roles[0], roles[1], Honest, Honest, Honest, Honest, Honest];
            assert_eq!(play(context, &roles).await, (VIEWS - 2, BTreeSet::new()));
        });
    }
}

#[test]
fn cheaters_that_show_it_are_blocked() {
    for role in [BrokenRows, Conflicter, Nuller] {
        run(0, move |context| async move {
            let (signed, blocked) = play(context, &[role, Honest, Honest, Honest]).await;
            assert!(signed >= 27);
            assert_eq!(blocked, BTreeSet::from([0]));
        });
    }
}

#[test]
fn an_equivocating_leader_splits_nothing() {
    for seed in 0..3 {
        run(seed, |context| async move {
            let roles = [Equivocator, Equivocator, Honest, Honest, Honest, Honest, Honest];
            let (signed, blocked) = play(context, &roles).await;
            assert!(signed >= 25 && blocked.iter().all(|i| *i < 2));
        });
    }
}

#[test]
fn a_spoiled_view_is_final_with_the_next() {
    run(0, |context| async move {
        let spoil = |place: usize, view: &mut dealer::View| view.entry[6] ^= u8::from(place == 9) << 2;
        let mut net = Net::start(context, &[Honest; 4], spoil).await;
        net.reach(20).await;
        let (signed, listed) = net.finals();
        assert!(!signed.contains(&10) && signed.contains(&9) && signed.contains(&11) && listed.is_empty());
        for (_, reporter) in &net.reporters {
            assert_eq!(reporter.finalizations.lock()[&View::new(11)].0.proposal.parent, View::new(10));
        }
    });
}

#[test]
fn with_no_quorum_of_holders_the_chain_is_told() {
    run(0, |context| async move {
        let mut net = Net::start(context, &[Offline, LeftOut, Honest, Honest], |_, _| ()).await;
        net.reach(VIEWS as u64 + 1).await;
        assert!(net.finals().0.is_empty() && net.rule.0.load(SeqCst) > 0);
    });
}

/// Two honest validators hold no rows, so each locked view needs the cheaters.
#[test]
fn cheaters_that_serve_their_own_views_alone_are_noticed() {
    for (role, told) in [(Picky, true), (Honest, false)] {
        run(0, move |context| async move {
            let roles = [role, role, LeftOut, LeftOut, Honest, Honest, Honest];
            let mut net = Net::start(context, &roles, |_, _| ()).await;
            net.reach(21).await;
            assert!(!net.finals().0.is_empty());
            assert_eq!(net.rule.0.load(SeqCst) > 0, told);
        });
    }
}

#[test]
fn a_quorum_with_no_rows_votes_with_lists() {
    run(0, |context| async move {
        let mut net = Net::start(context, &[LeftOut, LeftOut, LeftOut, Honest], |_, _| ()).await;
        net.reach(20).await;
        let (signed, listed) = net.finals();
        assert!(signed.is_empty() && listed.len() >= 18 && net.blocked().await.is_empty());
    });
}

#[test]
fn restarts_partitions_and_catching_up() {
    run(0, |context| async move {
        let mut net = Net::start(context, &[Offline, Honest, Honest, Honest], |_, _| ()).await;
        for round in 0..6 {
            net.reach(4 * round + 2).await;
            net.context.sleep(Duration::from_millis(11 * round)).await;
            let engine = net.engines.remove(&1).unwrap();
            engine.abort();
            let _ = engine.await;
            net.launch(1, Honest).await;
        }
        net.reach(VIEWS as u64).await;
        assert!(net.finals().0.len() >= 20 && net.blocked().await.is_empty());
    });
    run(0, |context| async move {
        let mut net = Net::start(context, &[Honest; 4], |_, _| ()).await;
        net.reach(5).await;
        let three = |i: usize, j: usize| i == 3 || j == 3;
        net.link(three, false).await;
        net.context.sleep(Duration::from_secs(3)).await;
        let top = net.top();
        net.link(three, true).await;
        net.reach(top + 5).await;
        assert!(top > 10 && top + 5 < VIEWS as u64 && net.finals().1.is_empty());
        assert!(net.blocked().await.is_empty());
    });
}
