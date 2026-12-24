//! The channel ends alone: Commonware's own lists, the place under a multiplexer, and the last answers.

use chain_relay::core::{Action, Relay};
use chain_relay::wire::{Message, SALT};
use chain_relay::{Channels, Closed, Config, Lists, Place, Settings, start};
use commonware_codec::Encode;
use commonware_consensus::{
    simplex::{
        scheme::ed25519,
        types::{Certificate, Nullification, Nullify, Vote},
    },
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    Sha256, Signer,
    ed25519::{PrivateKey, PublicKey},
    sha256::Digest,
};
use commonware_macros::select;
use commonware_p2p::{
    Blocker, Receiver, Recipients, Sender,
    simulated::{self, Link, Network, Oracle},
    utils::mux::Muxer,
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock, Error, Handle, IoBuf, Name, Quota, Runner, Spawner, Supervisor, deterministic, signal::Signal,
};
use commonware_utils::{NZU32, NZUsize, channel::mpsc, non_empty, ordered::Set, probability};
use rand_core::{TryCryptoRng, TryRng};
use std::{
    convert::Infallible,
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
    time::{Duration, SystemTime},
};

type Context = deterministic::Context;
type Raw = (simulated::Sender<PublicKey, Context>, simulated::Receiver<PublicKey>);
type Ends = Channels<
    simulated::Sender<PublicKey, Context>,
    simulated::Receiver<PublicKey>,
    simulated::Sender<PublicKey, Context>,
>;

/// A context whose clock is set back by a number of seconds. As on tokio, a sleep does not follow a step.
struct Stepped(Context, Arc<AtomicU64>);

impl Supervisor for Stepped {
    fn name(&self) -> Name {
        self.0.name()
    }

    fn child(&self, label: &'static str) -> Self {
        Stepped(self.0.child(label), self.1.clone())
    }

    fn with_attribute(self, key: &'static str, value: impl std::fmt::Display) -> Self {
        Stepped(self.0.with_attribute(key, value), self.1)
    }
}

impl Spawner for Stepped {
    fn shared(self, blocking: bool) -> Self {
        Stepped(self.0.shared(blocking), self.1)
    }

    fn dedicated(self) -> Self {
        Stepped(self.0.dedicated(), self.1)
    }

    fn spawn<F, Fut, T>(self, f: F) -> Handle<T>
    where
        F: FnOnce(Self) -> Fut + Send + 'static,
        Fut: Future<Output = T> + Send + 'static,
        T: Send + 'static,
    {
        let Stepped(inner, back) = self;
        inner.spawn(move |inner| f(Stepped(inner, back)))
    }

    async fn stop(self, value: i32, timeout: Option<Duration>) -> Result<(), Error> {
        self.0.stop(value, timeout).await
    }

    fn stopped(&self) -> Signal {
        self.0.stopped()
    }
}

impl Clock for Stepped {
    fn current(&self) -> SystemTime {
        self.0.current() + Duration::from_secs(HOUR - self.1.load(Relaxed))
    }

    fn sleep(&self, duration: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        self.0.sleep(duration)
    }

    fn sleep_until(&self, deadline: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        self.0.sleep(deadline.duration_since(self.current()).unwrap_or_default())
    }
}

impl governor::clock::Clock for Stepped {
    type Instant = SystemTime;

    fn now(&self) -> SystemTime {
        self.current()
    }
}

impl governor::clock::ReasonablyRealtime for Stepped {}

impl TryRng for Stepped {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        self.0.try_next_u32()
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        self.0.try_next_u64()
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Infallible> {
        self.0.try_fill_bytes(bytes)
    }
}

impl TryCryptoRng for Stepped {}

/// The longest step back, in seconds.
const HOUR: u64 = 3600;

struct World {
    keys: Vec<PublicKey>,
    ends: Vec<Ends>,
    oracle: Oracle<PublicKey, Context>,
    /// The votes of validators 0 to 2 to nullify view 1 of epoch 3.
    votes: Vec<IoBuf>,
    /// The certificate of these votes, and the same for each epoch below 8.
    certificate: IoBuf,
    certificates: Vec<IoBuf>,
    /// The seconds by which the clock of each relay is set back.
    back: [Arc<AtomicU64>; 2],
}

/// Two of four validators, linked, each behind a relay that knows the committees of epochs below 7.
/// Validator 0 has left by epoch 6.
async fn world(context: &mut Context, place: Place, quota: u32) -> World {
    let fixture = ed25519::fixture(context, b"channels", 4);
    let votes = |epoch| -> Vec<_> {
        let round = Round::new(Epoch::new(epoch), View::new(1));
        fixture.schemes[..3].iter().map(|scheme| Nullify::sign::<Digest>(scheme, round).unwrap()).collect()
    };
    let certificate = |epoch| -> IoBuf {
        let votes = votes(epoch);
        let formed = Nullification::from_nullifies(&fixture.verifier, non_empty![@votes.iter()], &Sequential);
        Certificate::<_, Digest>::Nullification(formed.unwrap()).encode().into()
    };
    let keys = fixture.participants.clone();
    let config = simulated::Config {
        max_size: 1 << 16,
        max_peers_per_set: NZUsize!(4),
        disconnect_on_block: false,
        tracked_peer_sets: NZUsize!(1),
    };
    let (network, oracle) = Network::new_with_peers(context.child("network"), config, keys.clone()).await;
    network.start();
    let link =
        Link { latency: Duration::from_millis(50), jitter: Duration::ZERO, success_rate: probability!(1.0) };
    oracle.add_link(keys[0].clone(), keys[1].clone(), link.clone()).await.unwrap();
    oracle.add_link(keys[1].clone(), keys[0].clone(), link).await.unwrap();
    let (mut ends, back) = (Vec::new(), <[Arc<AtomicU64>; 2]>::default());
    for (index, key) in keys[..2].iter().enumerate() {
        let control = oracle.control(key.clone());
        let quota = Quota::per_second(NZU32!(quota));
        let votes: Raw = control.register(0, quota).await.unwrap();
        let certificates: Raw = control.register(1, quota).await.unwrap();
        let committee: Set<PublicKey> = keys.clone().try_into().unwrap();
        let config = Config {
            me: key.clone(),
            place,
            committees: move |epoch| match epoch {
                0..6 => Some(committee.clone()),
                6 => Some(committee.iter().skip(1).cloned().collect::<Vec<_>>().try_into().unwrap()),
                _ => None,
            },
            layout: Lists::ED25519,
            blocker: control,
            settings: Settings::default(),
        };
        let context = Stepped(context.child("relay").with_attribute("index", index), back[index].clone());
        ends.push(start::<Digest, Sha256, _, _, _, _, _, _, _, _>(context, config, votes, certificates));
    }
    World {
        keys,
        ends,
        oracle,
        votes: votes(3).into_iter().map(|vote| Vote::<_, Digest>::Nullify(vote).encode().into()).collect(),
        certificate: certificate(3),
        certificates: (0..8).map(certificate).collect(),
        back,
    }
}

/// A message as a multiplexer frames it for a subchannel below 128.
fn framed(subchannel: u8, message: &[u8]) -> IoBuf {
    [&[subchannel], message].concat().into()
}

/// The next message within a second, if any.
async fn soon<R: Receiver>(context: &Context, receiver: &mut R) -> Option<(R::PublicKey, IoBuf)> {
    select! {
        message = receiver.recv() => message.ok(),
        _ = context.sleep(Duration::from_secs(1)) => None,
    }
}

#[test]
fn a_list_of_ed25519_signatures_is_completed_from_votes_both_own_and_heard() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, votes, certificate, .. } =
            world(&mut context, Place::Engine(3), 100).await;
        let (mut asker, mut holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        holder.votes.0.send(Recipients::All, votes[0].clone(), true);
        asker.votes.0.send(Recipients::All, votes[1].clone(), true);
        assert_eq!(soon(&context, &mut asker.votes.1).await, Some((keys[0].clone(), votes[0].clone())));
        holder.certificates.0.send(Recipients::All, certificate.clone(), true);
        assert_eq!(soon(&context, &mut asker.certificates.1).await, Some((keys[0].clone(), certificate)));
        assert_eq!(holder.monitor.counts().filled_bytes, 1 + 32 + 1 + 64);
    });
}

#[test]
fn a_relay_answers_for_a_while_after_its_engine_has_gone() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, certificate, .. } = world(&mut context, Place::Engine(3), 100).await;
        let (mut asker, mut holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        holder.certificates.0.send(Recipients::All, certificate, true);
        drop((holder.certificates, holder.votes));
        assert!(soon(&context, &mut asker.certificates.1).await.is_some());
        // An ask for an unknown digest is refused within the time to keep, and meets nobody after it.
        for (pause, refused) in [(1000, 1), (1500, 1)] {
            context.sleep(Duration::from_millis(pause)).await;
            asker.certificates.0.send(Recipients::One(keys[0].clone()), vec![0x81; 50], true);
            context.sleep(Duration::from_millis(100)).await;
            assert_eq!(holder.monitor.counts().refused, refused);
        }
    });
}

/// The time from an announcement of validator 0 to the list that validator 1 pulls, if the clock of `who` is set
/// back by `step` seconds `at` milliseconds after it is sent.
fn time_of_pull(who: usize, at: u64, step: u64) -> Option<Duration> {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { mut ends, certificate, back, .. } = world(&mut context, Place::Engine(3), 100).await;
        let (mut asker, mut holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        context.sleep(Duration::from_secs(10)).await;
        let sent = context.current();
        holder.certificates.0.send(Recipients::All, certificate, true);
        context.sleep(Duration::from_millis(at)).await;
        back[who].store(step, Relaxed);
        soon(&context, &mut asker.certificates.1).await?;
        context.current().duration_since(sent).ok()
    })
}

#[test]
fn a_step_back_of_the_clock_delays_a_pull_by_one_hold_at_most() {
    let (plain, Settings { grace, hold, .. }) = (time_of_pull(0, 0, 0).unwrap(), Settings::default());
    assert!(plain > Duration::from_millis(150) + grace);
    // The step falls before the announcement arrives, within the grace, and while the ask is on its way. The
    // holder has no cause to wake before the ask comes, so it loses the time since it sent.
    for at in [10, 65, 100] {
        assert_eq!([5, HOUR].map(|step| time_of_pull(1, at, step)), [Some(plain); 2], "{at}");
        assert_eq!([5, HOUR].map(|step| time_of_pull(0, at, step)), [Some(plain + hold); 2], "{at}");
    }
}

/// The asks that a relay refuses after its engine has gone, of 40 that come 100 ms apart. Its clock is set back
/// by `step` seconds after the fifth.
fn last_refusals(step: u64) -> u64 {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, back, .. } = world(&mut context, Place::Engine(3), 100).await;
        let (mut asker, holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        context.sleep(Duration::from_secs(1)).await;
        drop((holder.certificates, holder.votes));
        for ask in 0..40 {
            if ask == 5 {
                back[0].store(step, Relaxed);
            }
            asker.certificates.0.send(Recipients::One(keys[0].clone()), vec![0x81; 50], true);
            context.sleep(Duration::from_millis(100)).await;
        }
        holder.monitor.counts().refused
    })
}

#[test]
fn a_step_back_of_the_clock_costs_the_time_between_two_messages_alone() {
    assert_eq!([0, 1, HOUR].map(last_refusals), [20, 21, 21]);
}

/// The pulls and refusals of a relay whose engine has gone. It hears an announcement, its clock steps forward by
/// `step` seconds within the grace, and an ask comes just before the time to keep has passed.
fn last_answers(step: u64) -> (u64, u64) {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, certificate, back, .. } =
            world(&mut context, Place::Engine(3), 100).await;
        let (mut peer, gone) = (ends.pop().unwrap(), ends.pop().unwrap());
        back[0].store(step, Relaxed);
        drop((gone.certificates, gone.votes));
        // The relay wakes after the grace, and again when no engine takes the list up.
        peer.certificates.0.send(Recipients::All, certificate, true);
        context.sleep(Duration::from_millis(65)).await;
        back[0].store(0, Relaxed);
        context.sleep(Settings::default().keep - Duration::from_millis(135)).await;
        peer.certificates.0.send(Recipients::One(keys[0].clone()), vec![0x81; 50], true);
        context.sleep(Duration::from_millis(100)).await;
        (gone.monitor.counts().pulled, gone.monitor.counts().refused)
    })
}

#[test]
fn a_wake_shortens_no_other_wait_and_a_step_forward_does() {
    assert_eq!([0, 1, 5].map(last_answers), [(1, 1), (1, 0), (0, 0)]);
}

#[test]
fn under_a_multiplexer_known_epochs_are_relayed_and_others_pass_whole() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, ends, certificate, .. } = world(&mut context, Place::Multiplexer, 100).await;
        let mut handles = Vec::new();
        let mut monitors = Vec::new();
        for (index, end) in ends.into_iter().enumerate() {
            let context = context.child("mux").with_attribute("index", index);
            let (mux, handle) = Muxer::new(context, end.certificates.0, end.certificates.1);
            mux.start();
            handles.push(handle);
            monitors.push((end.monitor, end.votes));
        }
        for (subchannel, announced) in [(3, 1), (7, 1)] {
            let (mut out, _unused) = handles[0].register(subchannel).await.unwrap();
            let (_unused, mut inbox) = handles[1].register(subchannel).await.unwrap();
            out.send(Recipients::All, certificate.clone(), true);
            assert_eq!(soon(&context, &mut inbox).await, Some((keys[0].clone(), certificate.clone())));
            assert_eq!(monitors[0].0.counts().announced, announced);
        }
    });
}

#[test]
fn sends_to_named_peers_pass_at_once() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, certificate, .. } = world(&mut context, Place::Engine(3), 100).await;
        let before = context.current();
        ends[0].certificates.0.send(Recipients::One(keys[1].clone()), certificate.clone(), true);
        assert_eq!(soon(&context, &mut ends[1].certificates.1).await, Some((keys[0].clone(), certificate)));
        assert!(context.current() < before + Duration::from_millis(60));
        assert_eq!(ends[0].monitor.counts().announced, 0);
    });
}

#[test]
fn under_a_multiplexer_peers_cannot_push_out_the_epochs_in_use() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, certificates, .. } = world(&mut context, Place::Multiplexer, 100).await;
        let (mut ours, mut theirs) = (ends.pop().unwrap(), ends.pop().unwrap());
        let list = |epoch: u8| framed(epoch, certificates[epoch as usize].as_ref());
        let to_us = || Recipients::One(keys[1].clone());
        // Before our engine has sent anything, the peer opens two epochs ahead, but not one that it has left.
        for epoch in [4, 5, 6] {
            theirs.certificates.0.send(to_us(), framed(epoch, &[0x81; 50]), true);
        }
        context.sleep(Duration::from_millis(200)).await;
        assert_eq!(ours.monitor.counts().refused, 2);
        // Our engine ends epoch 2 and enters epoch 3. The peer pulls both lists.
        for epoch in [2, 3] {
            ours.certificates.0.send(Recipients::All, list(epoch), true);
            assert_eq!(soon(&context, &mut theirs.certificates.1).await.unwrap().1, list(epoch));
        }
        // It then names epochs that are too far ahead, unknown or old. No such message reaches our engine.
        for epoch in [4, 5, 6, 7, 1, 0] {
            theirs.certificates.0.send(to_us(), framed(epoch, &[0x83; 33]), true);
        }
        assert_eq!(soon(&context, &mut ours.certificates.1).await, None);
        // An ask for an unknown digest is refused where a relay runs, and dropped elsewhere.
        for (epoch, runs) in [(2, true), (3, true), (4, true), (5, false), (1, false)] {
            let before = ours.monitor.counts().refused;
            theirs.certificates.0.send(to_us(), framed(epoch, &[0x81; 50]), true);
            context.sleep(Duration::from_millis(200)).await;
            assert_eq!(ours.monitor.counts().refused - before, u64::from(runs), "{epoch}");
        }
        // The list of epoch 2 is still kept. So after a repeat an ask is filled at once, where a new list is held back.
        let mut twin =
            Relay::<_, Sha256>::new(Settings::default(), Lists::ED25519, 2, 4, Some(0), 32, [0; 32]);
        twin.broadcast(Duration::ZERO, certificates[2].as_ref().to_vec().into());
        let [Action::Broadcast(announced)] = &twin.take()[..] else { panic!("one announcement") };
        let ask =
            Message::Ask { digest: announced.slice(1..33), salt: vec![0; SALT].into(), held: vec![0].into() };
        let filled = ours.monitor.counts().filled;
        ours.certificates.0.send(Recipients::All, list(2), true);
        theirs.certificates.0.send(to_us(), framed(2, &ask.encode()), true);
        context.sleep(Duration::from_millis(70)).await;
        assert_eq!(ours.monitor.counts().filled, filled + 1);
    });
}

#[test]
fn under_a_multiplexer_the_next_epoch_outlasts_a_send_in_ours() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { mut ends, certificates, .. } = world(&mut context, Place::Multiplexer, 100).await;
        let (mut ours, mut theirs) = (ends.pop().unwrap(), ends.pop().unwrap());
        let list = |epoch: u8| framed(epoch, certificates[epoch as usize].as_ref());
        ours.certificates.0.send(Recipients::All, list(3), true);
        theirs.certificates.0.send(Recipients::All, list(4), true);
        // The announcement has come, and the ask has not left.
        context.sleep(Duration::from_millis(60)).await;
        ours.certificates.0.send(Recipients::All, list(3), true);
        assert_eq!(soon(&context, &mut ours.certificates.1).await.unwrap().1, list(4));
    });
}

/// A receiving end that takes messages under any sender.
#[derive(Debug)]
struct Feed(mpsc::UnboundedReceiver<(PublicKey, IoBuf)>);

impl Receiver for Feed {
    type Error = Closed;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<(PublicKey, IoBuf), Closed> {
        self.0.recv().await.ok_or(Closed)
    }

    fn capacity(&self) -> NonZeroUsize {
        NZUsize!(4)
    }
}

#[test]
fn an_epoch_serves_1024_peers_outside_the_committee() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, oracle, certificate, .. } = world(&mut context, Place::Engine(3), 100).await;
        let (control, quota) = (oracle.control(keys[2].clone()), Quota::per_second(NZU32!(100)));
        let votes: Raw = control.register(0, quota).await.unwrap();
        let certificates: Raw = control.register(1, quota).await.unwrap();
        let committee: Set<PublicKey> = keys.clone().try_into().unwrap();
        let config = Config {
            me: keys[2].clone(),
            place: Place::Engine(3),
            committees: move |_| Some(committee.clone()),
            layout: Lists::ED25519,
            blocker: control,
            settings: Settings::default(),
        };
        let (feed, fed) = mpsc::unbounded_channel();
        let (context, network) = (context.child("third"), (certificates.0, Feed(fed)));
        let mut ends =
            start::<Digest, Sha256, _, _, _, _, _, _, _, _>(context.child("relay"), config, votes, network);
        let outsider = |number: u64| PrivateKey::from_seed(1000 + number).public_key();
        // The relay refuses each ask for an unknown digest that it takes. A validator's ask starts it.
        let first = [keys[0].clone()].into_iter().chain((0..1024).map(outsider)).collect();
        let rounds: [(Vec<PublicKey>, u64); 3] =
            [(first, 1025), (vec![outsider(1024)], 1025), (vec![outsider(1023), keys[1].clone()], 1027)];
        for (askers, refused) in rounds {
            askers.into_iter().for_each(|asker| feed.send((asker, vec![0x81; 50].into())).unwrap());
            context.sleep(Duration::from_millis(100)).await;
            assert_eq!(ends.monitor.counts().refused, refused);
        }
        // A whole certificate passes from a peer that has no place.
        feed.send((outsider(1024), certificate.clone())).unwrap();
        assert_eq!(soon(&context, &mut ends.certificates.1).await, Some((outsider(1024), certificate)));
    });
}

#[test]
fn a_peer_that_the_engine_blocked_is_not_asked() {
    for (early, late) in [(true, false), (false, true), (false, false)] {
        deterministic::Runner::seeded(1).start(|mut context| async move {
            let World { keys, mut ends, oracle, votes, certificate, .. } =
                world(&mut context, Place::Engine(3), 100).await;
            let mut blocker = oracle.control(keys[1].clone());
            for step in [early, late] {
                if step {
                    blocker.block(keys[0].clone());
                }
                context.sleep(Duration::from_millis(10)).await;
                // The first vote starts the relay of the epoch.
                ends[1].votes.0.send(Recipients::All, votes[1].clone(), true);
                context.sleep(Duration::from_millis(10)).await;
            }
            ends[0].certificates.0.send(Recipients::All, certificate, true);
            context.sleep(Duration::from_secs(1)).await;
            assert_eq!(ends[1].monitor.counts().asked == 0, early || late);
        });
    }
}

#[test]
fn a_list_that_found_the_engine_s_queue_full_comes_again_at_the_next_repeat() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { keys, mut ends, certificate, .. } = world(&mut context, Place::Engine(3), 4).await;
        let (mut asker, mut holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        let places = asker.certificates.1.capacity().get();
        for _ in 0..places {
            holder.certificates.0.send(Recipients::One(keys[1].clone()), IoBuf::from(b"filler"), true);
            context.sleep(Duration::from_millis(500)).await;
        }
        holder.certificates.0.send(Recipients::All, certificate.clone(), true);
        context.sleep(Duration::from_millis(500)).await;
        assert_eq!(asker.monitor.counts().pulled, 1);
        for _ in 0..places {
            assert_eq!(asker.certificates.1.recv().await.unwrap().1, b"filler");
        }
        holder.certificates.0.send(Recipients::All, certificate.clone(), true);
        assert_eq!(soon(&context, &mut asker.certificates.1).await.unwrap().1, certificate);
    });
}

#[test]
fn replays_that_find_the_queue_full_come_later() {
    deterministic::Runner::seeded(1).start(|mut context| async move {
        let World { mut ends, votes, .. } = world(&mut context, Place::Engine(3), 4).await;
        let (mut asker, mut holder) = (ends.pop().unwrap(), ends.pop().unwrap());
        let count = asker.votes.1.capacity().get() + 3;
        assert!(count <= Settings::default().votes);
        let signed = |i: usize| votes[i].as_ref()[3..].to_vec();
        for payload in 0..count {
            let vote = [vec![0, 3, 5, 4], vec![payload as u8; 32], signed(0)].concat();
            holder.votes.0.send(Recipients::All, vote, true);
            assert!(soon(&context, &mut asker.votes.1).await.is_some());
            context.sleep(Duration::from_millis(500)).await;
        }
        let own = [vec![votes[1].as_ref()[0], 3, 5], signed(1)].concat();
        asker.votes.0.send(Recipients::All, own, true);
        context.sleep(Duration::from_millis(100)).await;
        for _ in 0..count {
            assert!(soon(&context, &mut asker.votes.1).await.is_some());
        }
        assert_eq!(asker.monitor.counts().replayed, count as u64);
    });
}
