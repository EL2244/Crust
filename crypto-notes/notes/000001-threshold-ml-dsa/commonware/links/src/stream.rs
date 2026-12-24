//! The handshake on Commonware's streams, for any signer.

use crate::frames;
use chain_handshake::{self as handshake, Dialer, Draw, Identity, Listener, Refusal, SessionKey};
use commonware_codec::{Copying, DecodeExt, FixedSize};
use commonware_cryptography::{
    ChaCha20Poly1305, Signer, Verifier,
    transcript::{Summary, Transcript, Version},
};
use commonware_p2p::authenticated::discovery;
use commonware_runtime::{Clock, Sink, Stream};
use commonware_stream::{
    Handshake, Upgrader,
    cups::{self, Cups},
    utils::codec::{self, recv_frame, send_frame},
};
use commonware_utils::SystemTimeExt as _;
use rand_core::CryptoRng;
use std::{
    future::poll_fn,
    pin::{Pin, pin},
    sync::Arc,
    task::{Context, Poll},
};
use zeroize::Zeroizing;

/// Why a run ended without a link.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// The bytes of Hello do not decode as a name.
    #[error("the dialer's first message is not a name")]
    Name,
    /// The application turned the claimed name away.
    #[error("the application does not admit the dialer's name")]
    NotAdmitted,
    /// A frame was too long, was malformed, or did not cross the connection.
    #[error("a frame of the handshake failed: {0}")]
    Frame(#[from] codec::Error),
    /// A step of the handshake refused its input.
    #[error("handshake refused: {0:?}")]
    Refused(Refusal),
}

impl From<Refusal> for Error {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

/// Bytes of stack that a call on secrets overwrites when it ends, more than a check under an expanded key takes.
const DEPTH: usize = 64 << 10;

/// The hybrid handshake under the identity S.
#[derive(Clone)]
pub struct Hybrid<S> {
    signer: S,
    hedge: Arc<Zeroizing<[u8; 32]>>,
}

/// Commonware's record layer over the hybrid handshake, for p2p's discovery and lookup networks.
#[derive(Clone)]
pub struct Links<S>(Records<S>);

type Records<S> = Cups<Hybrid<S>, ChaCha20Poly1305>;

/// The upgrader to hand to p2p's configuration.
pub fn links<S: Signer>(signer: S) -> Links<S> {
    Links(Cups::new(Hybrid::new(signer), cups::Version::V1))
}

/// Overwrites the frames of each poll. In the last one the session key passes to the record layer by value.
async fn wiped<T>(run: impl Future<Output = T>) -> T {
    fn poll<F: Future>(run: Pin<&mut F>, context: &mut Context) -> Poll<F::Output> {
        ct::wiped!(DEPTH, { run.poll(context) })
    }
    let mut run = pin!(run);
    poll_fn(|context| poll(run.as_mut(), context)).await
}

impl<S: Signer> Upgrader for Links<S> {
    const MAX_SIZE: u32 = Records::<S>::MAX_SIZE;
    type PublicKey = S::PublicKey;
    type Error = Error;
    type Sender<I: Stream, O: Sink> = <Records<S> as Upgrader>::Sender<I, O>;
    type Receiver<I: Stream, O: Sink> = <Records<S> as Upgrader>::Receiver<I, O>;

    fn public_key(&self) -> S::PublicKey {
        self.0.public_key()
    }

    async fn dial<E, I, O>(
        self,
        context: E,
        namespace: &[u8],
        most: u32,
        peer: S::PublicKey,
        stream: I,
        sink: O,
    ) -> Result<(Self::Sender<I, O>, Self::Receiver<I, O>), Error>
    where
        E: Clock + CryptoRng,
        I: Stream,
        O: Sink,
    {
        wiped(self.0.dial(context, namespace, most, peer, stream, sink)).await
    }

    async fn listen<E, I, O, B, F>(
        self,
        context: E,
        namespace: &[u8],
        most: u32,
        bouncer: B,
        stream: I,
        sink: O,
    ) -> Result<(S::PublicKey, Self::Sender<I, O>, Self::Receiver<I, O>), Error>
    where
        E: Clock + CryptoRng,
        I: Stream,
        O: Sink,
        B: FnOnce(S::PublicKey) -> F + Send,
        F: Future<Output = bool> + Send,
    {
        wiped(self.0.listen(context, namespace, most, bouncer, stream, sink)).await
    }
}

impl<S: Signer> discovery::Upgrader for Links<S> {
    fn sign(&self, namespace: &[u8], message: &[u8]) -> S::Signature {
        discovery::Upgrader::sign(&self.0, namespace, message)
    }
}

impl<S: Signer> Hybrid<S> {
    /// The handshake of this signer, with the hedge that it forms once.
    pub fn new(signer: S) -> Self {
        ct::wiped!(DEPTH, {
            let bare = Self { signer, hedge: Arc::default() };
            Self { hedge: Arc::new(Zeroizing::new(frames::hedge(&bare))), ..bare }
        })
    }

    fn draw(&self, context: &mut (impl Clock + CryptoRng)) -> Draw {
        let time = context.current().epoch().as_nanos() as u64;
        let mut draw = Draw { entropy: Box::default(), hedge: Box::default(), time };
        draw.hedge.copy_from_slice(&self.hedge[..]);
        context.fill_bytes(&mut draw.entropy[..]);
        draw
    }

    fn dial_start(
        &self,
        context: &mut (impl Clock + CryptoRng),
        namespace: &[u8],
        listener: &[u8],
    ) -> (Dialer, Vec<u8>) {
        ct::wiped!(DEPTH, { handshake::dial_start(namespace, listener, self.draw(context)) })
    }

    fn listen_start(
        &self,
        context: &mut (impl Clock + CryptoRng),
        namespace: &[u8],
        dialer: &[u8],
        syn: &[u8],
    ) -> Result<(Listener, Vec<u8>), Refusal> {
        ct::wiped!(DEPTH, { handshake::listen_start(self, namespace, dialer, syn, self.draw(context)) })
    }

    fn dial_end(&self, state: Dialer, syn_ack: &[u8]) -> Result<(Vec<u8>, SessionKey), Refusal> {
        ct::wiped!(DEPTH, { handshake::dial_end(self, state, syn_ack) })
    }

    fn listen_end(&self, state: Listener, ack: &[u8]) -> Result<Transcript, Refusal> {
        ct::wiped!(DEPTH, { Ok(transcript(&handshake::listen_end(self, state, ack)?)) })
    }
}

impl<S: Signer> Identity for Hybrid<S> {
    fn name(&self) -> Vec<u8> {
        self.signer.public_key().to_vec()
    }

    fn signature_len(&self) -> usize {
        S::Signature::SIZE
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        self.signer.sign(namespace, message).to_vec()
    }

    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let name = S::PublicKey::decode(Copying(name));
        let signature = S::Signature::decode(Copying(signature));
        matches!((name, signature), (Ok(name), Ok(signature))
            if name.verify(namespace, message, &signature))
    }
}

/// The record layer derives its keys from a transcript, here BLAKE3 keyed by the session key.
fn transcript(key: &SessionKey) -> Transcript {
    ct::wiped!(DEPTH, {
        let summary = Summary::decode(Copying(&key.bytes()[..])).expect("a summary has 32 bytes");
        Transcript::resume(summary, Version::V1)
    })
}

/// The next message, of at most so many bytes. A shorter one is left for its reader to refuse.
async fn receive(stream: &mut impl Stream, most: u32) -> Result<Vec<u8>, codec::Error> {
    let frame = recv_frame(stream, most).await?.coalesce();
    let bytes: &[u8] = frame.as_ref();
    Ok(bytes.to_vec())
}

impl<S: Signer> Handshake for Hybrid<S> {
    type PublicKey = S::PublicKey;
    type Error = Error;

    fn public_key(&self) -> S::PublicKey {
        self.signer.public_key()
    }

    async fn dial<E, I, O>(
        self,
        mut context: E,
        namespace: &[u8],
        peer: S::PublicKey,
        stream: &mut I,
        sink: &mut O,
    ) -> Result<Transcript, Error>
    where
        E: Clock + CryptoRng,
        I: Stream,
        O: Sink,
    {
        let most = frames::bounds(S::PublicKey::SIZE, S::Signature::SIZE)?;

        let (state, syn) = self.dial_start(&mut context, namespace, &peer);
        let [hello, syn] = frames::opening(&self, syn);
        send_frame(sink, hello, most.hello).await?;
        send_frame(sink, syn, most.syn).await?;

        let syn_ack = receive(stream, most.syn_ack).await?;
        let (ack, key) = self.dial_end(state, &syn_ack)?;
        send_frame(sink, ack, most.ack).await?;
        Ok(transcript(&key))
    }

    async fn listen<E, I, O, B, F>(
        self,
        mut context: E,
        namespace: &[u8],
        bouncer: B,
        stream: &mut I,
        sink: &mut O,
    ) -> Result<(S::PublicKey, Transcript), Error>
    where
        E: Clock + CryptoRng,
        I: Stream,
        O: Sink,
        B: FnOnce(S::PublicKey) -> F + Send,
        F: Future<Output = bool> + Send,
    {
        let most = frames::bounds(S::PublicKey::SIZE, S::Signature::SIZE)?;

        let hello = receive(stream, most.hello).await?;
        let peer = S::PublicKey::decode(Copying(&hello[..])).map_err(|_| Error::Name)?;
        if !bouncer(peer.clone()).await {
            return Err(Error::NotAdmitted);
        }

        let syn = receive(stream, most.syn).await?;
        let (state, syn_ack) = self.listen_start(&mut context, namespace, &peer, &syn)?;
        send_frame(sink, syn_ack, most.syn_ack).await?;

        let ack = receive(stream, most.ack).await?;
        Ok((peer, self.listen_end(state, &ack)?))
    }
}

impl<S: Signer> discovery::Handshake for Hybrid<S> {
    fn sign(&self, namespace: &[u8], message: &[u8]) -> S::Signature {
        self.signer.sign(namespace, message)
    }
}
