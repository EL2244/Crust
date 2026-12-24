//! What the adapter feeds into the steps, and what it hands to the record layer.
use chain_links::{
    Hybrid,
    handshake::{self, Draw, Identity, hash},
    identity::NamedKey,
};
use commonware_codec::{Copying, DecodeExt};
use commonware_cryptography::{
    Signer,
    transcript::{Summary, Transcript, Version},
};
use commonware_runtime::{Clock, Runner as _, deterministic, mocks};
use commonware_stream::{
    Handshake,
    utils::codec::{recv_frame, send_frame},
};
use core::convert::Infallible;
use rand_core::{TryCryptoRng, TryRng};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const SPACE: &[u8] = b"chain-a";

/// A source that gives one byte, and a clock that stands.
struct Stuck {
    byte: u8,
    nanos: u64,
}

impl TryRng for Stuck {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes([self.byte; 4]))
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes([self.byte; 8]))
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Infallible> {
        out.fill(self.byte);
        Ok(())
    }
}
impl TryCryptoRng for Stuck {}

impl governor::clock::Clock for Stuck {
    type Instant = SystemTime;
    fn now(&self) -> SystemTime {
        self.current()
    }
}
impl governor::clock::ReasonablyRealtime for Stuck {}
impl Clock for Stuck {
    fn current(&self) -> SystemTime {
        UNIX_EPOCH + Duration::from_nanos(self.nanos)
    }
    fn sleep(&self, _: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
    fn sleep_until(&self, _: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
}

fn draw(key: &NamedKey, byte: u8, time: u64) -> Draw {
    Draw { entropy: [byte; 32].into(), hedge: hash::hedge(&key.sign(b"pq-links/hedge", &[])).into(), time }
}

fn resumed(key: &handshake::SessionKey) -> Summary {
    Transcript::resume(Summary::decode(Copying(&key.bytes()[..])).unwrap(), Version::V1).summarize()
}

/// The test plays the peer with the plain steps, and foretells each frame and the transcript.
#[test]
fn the_dialer_draws_from_source_hedge_and_clock() {
    deterministic::Runner::timed(Duration::from_secs(10)).start(|_| async move {
        let (key_d, key_l): (NamedKey, NamedKey) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
        let (d, l) = (Hybrid::new(key_d.clone()), Hybrid::new(key_l.clone()));
        let (state, syn) = handshake::dial_start(SPACE, &l.name(), draw(&key_d, 7, 9));
        let (_, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(&key_l, 1, 1)).unwrap();
        let (ack, key) = handshake::dial_end(&d, state, &syn_ack).unwrap();

        let ((mut sink, mut sent), (mut peer, mut stream)) = (mocks::Channel::init(), mocks::Channel::init());
        send_frame(&mut peer, syn_ack, u32::MAX).await.unwrap();
        let context = Stuck { byte: 7, nanos: 9 };
        let transcript =
            d.clone().dial(context, SPACE, key_l.public_key(), &mut stream, &mut sink).await.unwrap();
        for frame in [d.name(), syn, ack] {
            assert_eq!(recv_frame(&mut sent, u32::MAX).await.unwrap().coalesce(), &frame[..]);
        }
        assert_eq!(transcript.summarize(), resumed(&key));
    });
}

#[test]
fn the_listener_draws_from_source_hedge_and_clock() {
    deterministic::Runner::timed(Duration::from_secs(10)).start(|_| async move {
        let (key_d, key_l): (NamedKey, NamedKey) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
        let (d, l) = (Hybrid::new(key_d.clone()), Hybrid::new(key_l.clone()));
        let (state, syn) = handshake::dial_start(SPACE, &l.name(), draw(&key_d, 1, 1));
        let (_, syn_ack) = handshake::listen_start(&l, SPACE, &d.name(), &syn, draw(&key_l, 7, 9)).unwrap();
        let (ack, key) = handshake::dial_end(&d, state, &syn_ack).unwrap();

        let ((mut sink, mut sent), (mut peer, mut stream)) = (mocks::Channel::init(), mocks::Channel::init());
        for frame in [d.name(), syn, ack] {
            send_frame(&mut peer, frame, u32::MAX).await.unwrap();
        }
        let context = Stuck { byte: 7, nanos: 9 };
        let admit = |_| async { true };
        let (name, transcript) = l.listen(context, SPACE, admit, &mut stream, &mut sink).await.unwrap();
        assert_eq!(recv_frame(&mut sent, u32::MAX).await.unwrap().coalesce(), &syn_ack[..]);
        assert_eq!((name, transcript.summarize()), (key_d.public_key(), resumed(&key)));
    });
}
