//! The steps of the actor and its long computations leave no seed in their frames. Each poll of their tasks runs
//! on a painted stack, which the test then reads through /proc/self/mem.
#![cfg(target_os = "linux")]

#[path = "../../epochs/tests/testnet/mod.rs"]
mod testnet;

use chain_epochs::{Form, rules::Term};
use chain_scheme::RustCrypto;
use chain_side::actor::{Actor, Mailbox, STACK};
use chain_side::mocks::{IdealRoot, ceremony, launch};
use chain_side::nilas::{Nilas, Setup};
use chain_side::signer::{Root, Short};
use chain_side::{Config, Out, Ranges, Scheme, moulin::MoulinRoot, range::Range};
use commonware_actor::Feedback;
use commonware_consensus::Reporter;
use commonware_runtime::{
    Clock, Error, Handle, Metrics, Name, Runner as _, Spawner, Supervisor, deterministic,
    signal::Signal,
    telemetry::metrics::{Metric, Registered},
};
use commonware_utils::NZUsize;
use futures::future::poll_fn;
use harness::seed::fixed;
use moulin_majority::committee::Share;
use rand::{TryCryptoRng, TryRng};
use std::collections::{BTreeMap, HashSet};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};
use std::{convert::Infallible, fs::File, hint::black_box, os::unix::fs::FileExt};
use testnet::{Id, Options, Testnet, params};

/// Bytes of stack that are read, more than any step uses.
const DEPTH: usize = 1 << 20;
/// The frames of the actor's loop, which runs on after a wipe, lie above this depth.
const LOOP: usize = 16 << 10;

/// What the polls have shown.
#[derive(Default)]
struct Seen {
    /// Each eight bytes of the secrets that the test knows.
    secrets: HashSet<[u8; 8]>,
    polls: usize,
    /// Polls after which such bytes stayed.
    found: usize,
    /// The most bytes that a poll left other than zero below the loop, within the depth of the wipe.
    bytes: usize,
    /// The same from the first frame on.
    near: usize,
    /// The depth of the lowest word that a poll wrote and left other than zero.
    depth: usize,
    signed: usize,
}

type Shared = Arc<Mutex<Seen>>;

fn note(seen: &Shared, secret: &[u8]) {
    seen.lock().unwrap().secrets.extend(secret.as_chunks().0);
}

#[inline(never)]
fn paint() {
    black_box(&mut [0xa5u8; DEPTH + 8192]);
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

fn watch<T>(seen: &Shared, step: impl FnOnce() -> T) -> T {
    let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    let (mut step, mut out) = (Some(step), None);
    paint();
    below(&mut || out = step.take().map(|step| step()));
    memory.read_exact_at(&mut stack, &raw const memory as u64 / 8 * 8 - DEPTH as u64).unwrap();
    let (mut seen, mut found, mut bytes, mut near) = (seen.lock().unwrap(), false, 0, 0);
    for (at, word) in stack[..DEPTH - 4096].as_chunks::<8>().0.iter().enumerate() {
        if *word != [0; 8] && *word != [0xa5; 8] {
            let (from, depth) = (8 * at, DEPTH - 8 * at);
            found |= stack[from..from + 15].windows(8).any(|part| seen.secrets.contains(part));
            bytes += if (LOOP..STACK).contains(&depth) { 8 } else { 0 };
            near += if depth < STACK { 8 } else { 0 };
            seen.depth = seen.depth.max(depth);
        }
    }
    (seen.polls, seen.found) = (seen.polls + 1, seen.found + usize::from(found));
    (seen.bytes, seen.near) = (seen.bytes.max(bytes), seen.near.max(near));
    out.unwrap()
}

/// A context that notes the seeds which it gives, and watches each poll of its tasks.
struct Watched(deterministic::Context, Shared);

impl Supervisor for Watched {
    fn name(&self) -> Name {
        self.0.name()
    }

    fn child(&self, label: &'static str) -> Self {
        Self(self.0.child(label), self.1.clone())
    }

    fn with_attribute(self, key: &'static str, value: impl std::fmt::Display) -> Self {
        Self(self.0.with_attribute(key, value), self.1)
    }
}

impl Spawner for Watched {
    fn shared(self, blocking: bool) -> Self {
        Self(self.0.shared(blocking), self.1)
    }

    fn dedicated(self) -> Self {
        Self(self.0.dedicated(), self.1)
    }

    fn spawn<F, Fut, T>(self, f: F) -> Handle<T>
    where
        F: FnOnce(Self) -> Fut + Send + 'static,
        Fut: Future<Output = T> + Send + 'static,
        T: Send + 'static,
    {
        let Self(inner, seen) = self;
        inner.spawn(move |inner| {
            let mut task = Box::pin(f(Self(inner, seen.clone())));
            poll_fn(move |waker| watch(&seen, || task.as_mut().poll(waker)))
        })
    }

    async fn stop(self, value: i32, timeout: Option<Duration>) -> Result<(), Error> {
        self.0.stop(value, timeout).await
    }

    fn stopped(&self) -> Signal {
        self.0.stopped()
    }
}

impl Clock for Watched {
    fn current(&self) -> SystemTime {
        self.0.current()
    }

    fn sleep(&self, duration: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        self.0.sleep(duration)
    }

    fn sleep_until(&self, deadline: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        self.0.sleep_until(deadline)
    }
}

impl governor::clock::Clock for Watched {
    type Instant = SystemTime;

    fn now(&self) -> SystemTime {
        self.current()
    }
}

impl governor::clock::ReasonablyRealtime for Watched {}

impl Metrics for Watched {
    fn register<N: Into<String>, H: Into<String>, M: Metric>(
        &self,
        name: N,
        help: H,
        metric: M,
    ) -> Registered<M> {
        self.0.register(name, help, metric)
    }

    fn encode(&self) -> String {
        self.0.encode()
    }
}

impl TryRng for Watched {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        self.0.try_next_u32()
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        self.0.try_next_u64()
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Infallible> {
        self.0.try_fill_bytes(bytes)?;
        note(&self.1, bytes);
        Ok(())
    }
}

impl TryCryptoRng for Watched {}

#[derive(Clone)]
struct Count(Shared);

impl Reporter for Count {
    type Activity = Out;

    fn report(&mut self, out: Out) -> Feedback {
        self.0.lock().unwrap().signed += usize::from(matches!(out, Out::Signed { .. }));
        Feedback::Ok
    }
}

type Boxes = Arc<Mutex<BTreeMap<usize, Mailbox<Id, RustCrypto>>>>;

/// Starts a validator with its actor for each part.
async fn start<S: Scheme<Setup = Setup>, R: Root, F: Form<Id, RustCrypto>>(
    net: &mut Testnet<F>,
    (config, parts): (Config, Vec<R>),
    boxes: &Boxes,
) -> Shared {
    let (seen, root) = (Shared::default(), parts[0].public());
    for (i, part) in parts.into_iter().enumerate() {
        let lasting = fixed::<64>("lasting", i as u64);
        note(&seen, &lasting);
        let (actor, mailbox) = Actor::<_, _, _, S, R, _>::new(
            Watched(net.context.child("side").with_attribute("index", i), seen.clone()),
            config.clone(),
            Setup::new([1; 32], &lasting),
            &net.ids[i],
            Some(part),
            Some(root.clone()),
            Count(seen.clone()),
            NZUsize!(64),
        );
        boxes.lock().unwrap().insert(i, mailbox.clone());
        actor.start(net.channel(i, 6).await);
        net.start_observed(i, net.options, Box::new(mailbox)).await;
    }
    seen
}

/// Runs on a thread with room for the paint.
fn on_a_large_stack<Fut: Future<Output = Shared>>(
    run: impl FnOnce(deterministic::Context) -> Fut + Send + 'static,
) -> Shared {
    let thread = std::thread::Builder::new().stack_size(16 << 20);
    thread.spawn(|| deterministic::Runner::seeded(1).start(run)).unwrap().join().unwrap()
}

/// Runs a chain, and tests what its actors left.
fn assert_wiped<Fut: Future<Output = Shared>>(
    run: impl FnOnce(deterministic::Context) -> Fut + Send + 'static,
) {
    let seen = on_a_large_stack(run);
    let seen = seen.lock().unwrap();
    assert!(seen.polls > 500 && seen.signed > 0 && seen.depth < DEPTH, "the actors have run and were read");
    // Only work on public values, such as the test of a signature, reaches below the wipe.
    assert_eq!((seen.found, seen.bytes), (0, 0), "in {} polls", seen.polls);
}

fn names(net: &Testnet<impl Sized>) -> Vec<chain_core::Digest> {
    net.ids.iter().map(|id| chain_core::hash::identity(id.as_ref())).collect()
}

/// Two of six validators leave and two join, so that the root key moves.
async fn turn<F: Form<Id, RustCrypto>>(net: &Testnet<F>) {
    net.reach(&[0], 100).await;
    let change = net.change(1, &[2, 3, 4, 5], &[4, 5]).await;
    assert!(net.submit(&change, &[0, 1, 2]).await);
    net.pass_turn(&[0, 1, 2, 3, 4, 5], 0).await;
    net.reach(&[4], net.status(4).await.origin.height + 200).await;
}

#[test]
fn short_lived_keys_and_the_first_root_leave_no_seed() {
    assert_wiped(|context| async move {
        let mut net = Testnet::new(context, params(30, 0), 6, 4, Options::default()).await;
        let config = Config { window: 80, slots: 32, ahead: 16, ..Config::default() };
        let parts = launch(&names(&net), 4, false);
        let seen = start::<Nilas, _, _>(&mut net, (config, parts), &Boxes::default()).await;
        turn(&net).await;
        seen
    });
}

#[test]
fn range_keys_leave_no_seed() {
    assert_wiped(|context| async move {
        let mut net = Testnet::new(context, params(100, 1), 4, 4, Options::default()).await;
        let mut parts = IdealRoot::deal(&[1; 32], 4, 3, 5, 1000);
        parts.iter_mut().for_each(|part| part.replays = true);
        let ranges = Ranges { shift: 16, keys: 3, spares: (6, 3), pace: 100_000 };
        let config = Config { slots: 32, window: 8, root_wait: 200, wait: 200, ranges, ..Config::default() };
        let seen = start::<Range, _, _>(&mut net, (config, parts), &Boxes::default()).await;
        net.reach(&[0, 1, 2, 3], 120).await;
        seen
    });
}

#[test]
fn loading_a_root_leaves_no_seed() {
    let seen = on_a_large_stack(|_| async move {
        let (seen, ids) = (Shared::default(), [0, 1, 2, 3].map(|i| [i; 48]));
        let first = launch(&ids, 4, false).remove(0);
        // The seeds of the stand-in for key generation consist of these bytes.
        note(&seen, [[8; 8], [9; 8]].as_flattened());
        let (mut part, state) =
            (MoulinRoot::new(first.public(), false, &[1; 64], Box::new(|_| ())), first.state());
        watch(&seen, || part.load(&state)).unwrap();
        seen
    });
    let seen = seen.lock().unwrap();
    assert!(seen.found == 0 && seen.near < 512, "{} bytes stay", seen.near);
}

#[test]
fn launching_a_root_and_reading_its_state_leave_no_seed() {
    let seen = on_a_large_stack(|_| async move {
        let (seen, ids) = (Shared::default(), [0, 1, 2, 3].map(|i| [i; 48]));
        note(&seen, [[8; 8], [9; 8]].as_flattened());
        let (key, mut shares) = ceremony(&ids, 4);
        let (share, kem) = shares.remove(0);
        note(&seen, &share.pair_keys[64..]);
        assert!(watch(&seen, || MoulinRoot::is_first(&key, &ids, &ids[0], &share, &kem)));
        let mut part = MoulinRoot::new(key, false, &[8; 64], Box::new(|_| ()));
        let near = seen.lock().unwrap().near;
        watch(&seen, || part.launch(&ids, &ids[0], share, &kem)).unwrap();
        // A share passes by value. Its secrets lie on the heap, and its public part stays in the first frames.
        assert!(std::mem::replace(&mut seen.lock().unwrap().near, near) < 3 * size_of::<Share>());
        watch(&seen, || part.state());
        seen
    });
    let seen = seen.lock().unwrap();
    assert!(seen.found == 0 && seen.near < 512, "{} bytes stay", seen.near);
}

#[test]
fn copies_of_the_lasting_secret_leave_none() {
    let seen = on_a_large_stack(|context| async move {
        let (seen, lasting) = (Shared::default(), fixed::<64>("lasting", 0));
        note(&seen, &lasting);
        let setup = watch(&seen, || Setup::new([1; 32], &lasting));
        let net = Testnet::new(context, params(30, 0), 4, 4, Options::default()).await;
        let term =
            Term::opened(&net.params, net.genesis.header(), net.genesis.named().unwrap().clone()).unwrap();
        assert!(watch(&seen, || Nilas::new(&setup, &term.committee, &term.domain, 2)).is_some());
        seen
    });
    assert_eq!(seen.lock().unwrap().found, 0);
}

/// The control: a seed that a task draws into its frame is seen.
#[test]
fn a_seed_that_stays_is_seen() {
    let seen = on_a_large_stack(|context| async move {
        let seen = Shared::default();
        let draw = |mut context: Watched| async move { context.try_fill_bytes(black_box(&mut [0; 64])) };
        Watched(context.child("task"), seen.clone()).spawn(draw).await.unwrap().unwrap();
        seen
    });
    assert_eq!(seen.lock().unwrap().found, 1);
}
