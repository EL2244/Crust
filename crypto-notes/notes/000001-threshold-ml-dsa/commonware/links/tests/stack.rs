//! Making, drawing and decoding an identity key leave no piece of it in their frames, and the handshake on streams
//! leaves no piece of its entropy, its hedge or a session key that it does not hand over. Under the record layer no
//! piece of the session key stays.
#![cfg(target_os = "linux")]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;
use bytes::Bytes;
use chain_links::{
    Hybrid,
    handshake::{self, Draw, Identity, hash},
    identity::{Level, MlDsa44, MlDsa65, MlDsa87, NamedKey, PrivateKey},
    links,
};
use commonware_codec::DecodeExt;
use commonware_cryptography::Signer;
use commonware_math::algebra::Random;
use commonware_runtime::{Clock, Error, IoBufs, Sink, mocks};
use commonware_stream::{Handshake, Upgrader, utils::codec::send_frame};
use core::convert::Infallible;
use rand_core::{TryCryptoRng, TryRng};
use std::{
    fs::File,
    hint::black_box,
    os::unix::fs::FileExt,
    pin::Pin,
    task::{Context, Poll, Waker},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";

/// A source that gives the seed, and leaves a copy of it in its frame.
struct Source;

impl TryRng for Source {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        unreachable!()
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        unreachable!()
    }
    #[inline(never)]
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Infallible> {
        let copy = SEED;
        out.copy_from_slice(black_box(&copy));
        Ok(())
    }
}
impl TryCryptoRng for Source {}

/// Its clock stands.
impl governor::clock::Clock for Source {
    type Instant = SystemTime;
    fn now(&self) -> SystemTime {
        self.current()
    }
}
impl governor::clock::ReasonablyRealtime for Source {}
impl Clock for Source {
    fn current(&self) -> SystemTime {
        UNIX_EPOCH
    }
    fn sleep(&self, _: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
    fn sleep_until(&self, _: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
}

/// Calls f below some room, so that its first frames are read and the read does not overwrite them.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Whether eight bytes of the secret stay below the caller of f.
fn stays(secret: &[u8; 32], mut f: impl FnMut() + Send) -> bool {
    let mut found = false;
    left::left(|| {
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
        below(&mut f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (1 << 20)).unwrap();
        found = stack.windows(8).any(|bytes| secret.windows(8).any(|part| part == bytes));
    });
    found
}

/// A copy of the expanded key has tens of thousands of bytes, and frames on public values leave far fewer.
fn nothing_stays<T: Send>(f: impl Fn() -> T + Sync) {
    let mut kept = Vec::with_capacity(2);
    let left = left::left(|| below(&mut || kept.push(f())));
    assert!(left.bytes < 2048, "{left:?}");
    assert!(!stays(&SEED, || kept.push(f())), "the seed stays");
}

fn making<L: Level>() {
    let mut kept = None;
    let left = left::left(|| kept = Some(PrivateKey::<L>::new(&SEED)));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
    nothing_stays(|| PrivateKey::<L>::new(&SEED));
}

#[test]
fn making_a_key_wipes_its_frames() {
    making::<MlDsa44>();
    making::<MlDsa65>();
    making::<MlDsa87>();
}

#[test]
fn decoding_a_key_wipes_its_frames() {
    nothing_stays(|| PrivateKey::<MlDsa65>::decode(Bytes::from_static(&SEED)).unwrap());
    nothing_stays(|| NamedKey::<MlDsa65>::decode(Bytes::from_static(&SEED)).unwrap());
}

#[test]
fn drawing_a_key_wipes_its_frames() {
    nothing_stays(|| PrivateKey::<MlDsa65>::random(Source));
    nothing_stays(|| NamedKey::<MlDsa65>::random(Source));
}

/// The control: the copy that the source leaves is seen.
#[test]
fn a_seed_that_stays_is_seen() {
    let mut seed = Box::new([0; 32]);
    assert!(stays(&SEED, || Source.try_fill_bytes(&mut seed[..]).unwrap()));
}

const SPACE: &[u8] = b"chain-a";

fn hedge(key: &impl Signer) -> [u8; 32] {
    hash::hedge(&key.sign(b"pq-links/hedge", &[]))
}

/// The key has signed before, so the frames that expand its public half are not read.
fn forming<S: Signer>(key: S) {
    let (hedge, mut kept) = (hedge(&key), Vec::with_capacity(2));
    let left = left::left(|| kept.push(Hybrid::new(key.clone())));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
    assert!(!stays(&hedge, || kept.push(Hybrid::new(key.clone()))), "the hedge stays");
}

#[test]
fn forming_the_hedge_wipes_its_frames() {
    forming(PrivateKey::<MlDsa44>::from_seed(1));
    forming(NamedKey::<MlDsa65>::from_seed(2));
    forming(PrivateKey::<MlDsa87>::from_seed(3));
}

fn poll<T>(run: &mut Pin<Box<impl Future<Output = T>>>) -> Poll<T> {
    run.as_mut().poll(&mut Context::from_waker(Waker::noop()))
}

/// A stream that holds these frames, with the end that keeps it open.
fn holding(frames: &[&[u8]]) -> (mocks::Sink, mocks::Stream) {
    let (mut peer, stream) = mocks::Channel::init();
    for frame in frames {
        assert!(poll(&mut Box::pin(send_frame(&mut peer, frame.to_vec(), u32::MAX))).is_ready());
    }
    (peer, stream)
}

/// A sink that takes so many frames.
struct Taking(usize);

impl Sink for Taking {
    async fn send(&mut self, _: impl Into<IoBufs> + Send) -> Result<(), Error> {
        self.0 = self.0.checked_sub(1).ok_or(Error::Closed)?;
        Ok(())
    }
}

/// The two keys, and the frames and the session key of a run in which both sides draw from the source.
struct Run {
    dialer: NamedKey,
    listener: NamedKey,
    syn: Vec<u8>,
    syn_ack: Vec<u8>,
    ack: Vec<u8>,
    key: [u8; 32],
}

fn run() -> Run {
    let (dialer, listener): (NamedKey, NamedKey) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
    let (d, l) = (Hybrid::new(dialer.clone()), Hybrid::new(listener.clone()));
    let draw = |key| Draw { entropy: SEED.into(), hedge: hedge(key).into(), time: 0 };
    let (state, syn) = handshake::dial_start(SPACE, &l.name(), draw(&dialer));
    let (_, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(&listener)).unwrap();
    let (ack, key) = handshake::dial_end(&d, state, &syn_ack).unwrap();
    Run { dialer, listener, syn, syn_ack, ack, key: *key.bytes() }
}

#[test]
fn a_dialer_that_waits_has_wiped_its_draw() {
    let run = run();
    for secret in [SEED, hedge(&run.dialer)] {
        let ((_peer, mut stream), mut sink) = (holding(&[]), Taking(2));
        let (me, peer) = (Hybrid::new(run.dialer.clone()), run.listener.public_key());
        let mut dial = Box::pin(me.dial(Source, SPACE, peer, &mut stream, &mut sink));
        assert!(!stays(&secret, || assert!(poll(&mut dial).is_pending())));
    }
}

#[test]
fn a_listener_that_waits_has_wiped_its_draw() {
    let run = run();
    for secret in [SEED, hedge(&run.listener)] {
        let ((_peer, mut stream), mut sink) = (holding(&[&run.dialer.public_key(), &run.syn]), Taking(1));
        let me = Hybrid::new(run.listener.clone());
        let mut listen = Box::pin(me.listen(Source, SPACE, |_| async { true }, &mut stream, &mut sink));
        assert!(!stays(&secret, || assert!(poll(&mut listen).is_pending())));
    }
}

#[test]
fn a_dialer_that_cannot_send_its_ack_has_wiped_the_key() {
    let run = run();
    // The control: the transcript of a run that ends well holds the key, and passes by value.
    for (frames, ends_well) in [(2, false), (3, true)] {
        let ((_peer, mut stream), mut sink) = (holding(&[&run.syn_ack]), Taking(frames));
        let (me, peer) = (Hybrid::new(run.dialer.clone()), run.listener.public_key());
        let mut dial = Box::pin(me.dial(Source, SPACE, peer, &mut stream, &mut sink));
        let end =
            || assert!(matches!(black_box(poll(&mut dial)), Poll::Ready(end) if end.is_ok() == ends_well));
        assert_eq!(stays(&run.key, end), ends_well);
    }
}

/// Whether eight bytes of the key lie in the block of a future.
fn within<T>(key: &[u8; 32], run: &Pin<Box<T>>) -> bool {
    let mut block = vec![0; size_of::<T>()];
    File::open("/proc/self/mem").unwrap().read_exact_at(&mut block, &raw const **run as u64).unwrap();
    block.windows(8).any(|bytes| key.windows(8).any(|part| part == bytes))
}

#[test]
fn links_that_stand_have_wiped_the_key() {
    let run = run();
    let (_peer, stream) = holding(&[&run.syn_ack]);
    let (me, peer) = (links(run.dialer.clone()), run.listener.public_key());
    let (mut dial, mut kept) =
        (Box::pin(me.dial(Source, SPACE, 64, peer, stream, Taking(3))), Vec::with_capacity(1));
    assert!(!stays(&run.key, || kept.push(poll(&mut dial))));
    assert!(matches!(kept[0], Poll::Ready(Ok(_))) && !within(&run.key, &dial));

    let (_peer, stream) = holding(&[&run.dialer.public_key(), &run.syn, &run.ack]);
    let me = links(run.listener.clone());
    let mut listen = Box::pin(me.listen(Source, SPACE, 64, |_| async { true }, stream, Taking(1)));
    let mut kept = Vec::with_capacity(1);
    assert!(!stays(&run.key, || kept.push(poll(&mut listen))));
    assert!(matches!(kept[0], Poll::Ready(Ok(_))) && !within(&run.key, &listen));
}
