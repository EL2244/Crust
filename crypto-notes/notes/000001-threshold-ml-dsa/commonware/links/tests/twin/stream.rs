//! The handshake on Commonware's streams, for any signer.

use chain_handshake::{self as handshake, Draw, Identity, Refusal, SessionKey, hash};
use commonware_codec::{Copying, DecodeExt, FixedSize};
use commonware_cryptography::{
    ChaCha20Poly1305, Signer, Verifier,
    transcript::{Summary, Transcript, Version},
};
use commonware_p2p::authenticated::discovery;
use commonware_runtime::{Clock, Sink, Stream};
use commonware_stream::{
    Handshake,
    cups::{self, Cups},
    utils::codec::{self, recv_frame, send_frame},
};
use commonware_utils::SystemTimeExt as _;
use rand_core::CryptoRng;
use std::sync::Arc;
use zeroize::Zeroizing;

const HEDGE: &[u8] = b"pq-links/hedge";

/// Why a run ended without a link.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// The Hello does not decode as a name.
    #[error("the first message is not a name")]
    Name,
    /// The application does not admit the name in the Hello.
    #[error("the application does not admit this peer")]
    NotAdmitted,
    /// A frame could not be written or read, or was longer than its message.
    #[error("frame: {0}")]
    Frame(#[from] codec::Error),
    /// A message failed a check of the handshake.
    #[error("refused: {0:?}")]
    Refused(Refusal),
}

impl From<Refusal> for Error {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

/// The hybrid handshake under the identity S.
#[derive(Clone)]
pub struct Hybrid<S> {
    signer: S,
    hedge: Arc<Zeroizing<[u8; 32]>>,
}

/// Commonware's record layer over the hybrid handshake, for p2p's discovery and lookup networks.
pub type Links<S> = Cups<Hybrid<S>, ChaCha20Poly1305>;

/// The upgrader to hand to p2p's configuration.
pub fn links<S: Signer>(signer: S) -> Links<S> {
    Cups::new(Hybrid::new(signer), cups::Version::V1)
}

impl<S: Signer> Hybrid<S> {
    /// The hedge is the hash of a signature that never leaves, as in RFC 8937.
    pub fn new(signer: S) -> Self {
        let hedge = Arc::new(Zeroizing::new(hash::hedge(&signer.sign(HEDGE, &[]))));
        Self { signer, hedge }
    }

    fn draw(&self, context: &mut (impl Clock + CryptoRng)) -> Draw {
        let time = context.current().epoch().as_nanos() as u64;
        let mut draw = Draw { entropy: Box::default(), hedge: Box::default(), time };
        draw.hedge.copy_from_slice(&self.hedge[..]);
        context.fill_bytes(&mut draw.entropy[..]);
        draw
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
    let summary = Summary::decode(Copying(&key.bytes()[..])).expect("a summary has 32 bytes");
    Transcript::resume(summary, Version::V1)
}

/// One end of the connection, which carries each message in a frame of its own.
struct Wire<'a, I, O> {
    incoming: &'a mut I,
    outgoing: &'a mut O,
}

impl<I: Stream, O: Sink> Wire<'_, I, O> {
    /// A frame's length is a u32.
    fn bound(len: usize) -> Result<u32, Refusal> {
        u32::try_from(len).map_err(|_| Refusal::Length)
    }

    async fn put(&mut self, message: Vec<u8>) -> Result<(), Error> {
        let bound = Self::bound(message.len())?;
        Ok(send_frame(self.outgoing, message, bound).await?)
    }

    /// A longer frame is refused before its body is read.
    async fn take_at_most(&mut self, len: usize) -> Result<Vec<u8>, Error> {
        let bound = Self::bound(len)?;
        let message = <[u8]>::to_vec(recv_frame(self.incoming, bound).await?.coalesce().as_ref());
        Ok(message)
    }

    async fn take_exactly(&mut self, len: usize) -> Result<Vec<u8>, Error> {
        let message = self.take_at_most(len).await?;
        if message.len() == len { Ok(message) } else { Err(Refusal::Length.into()) }
    }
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
        let mut wire = Wire { incoming: stream, outgoing: sink };

        // Hello and Syn leave before anything is read.
        let (dialer, syn) = handshake::dial_start(namespace, &peer, self.draw(&mut context));
        wire.put(self.name()).await?;
        wire.put(syn).await?;

        let syn_ack = wire.take_exactly(handshake::syn_ack_len(S::Signature::SIZE)).await?;
        let (ack, key) = handshake::dial_end(&self, dialer, &syn_ack)?;
        wire.put(ack).await?;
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
        let mut wire = Wire { incoming: stream, outgoing: sink };

        // A Hello that is too short does not decode. Syn is read only for a name that is admitted.
        let hello = wire.take_at_most(S::PublicKey::SIZE).await?;
        let claimed = S::PublicKey::decode(Copying(&hello[..])).map_err(|_| Error::Name)?;
        if !bouncer(claimed.clone()).await {
            return Err(Error::NotAdmitted);
        }

        let syn = wire.take_exactly(handshake::SYN).await?;
        let draw = self.draw(&mut context);
        let (listener, syn_ack) = handshake::listen_start(&self, namespace, &claimed, &syn, draw)?;
        wire.put(syn_ack).await?;

        let ack = wire.take_exactly(handshake::ack_len(S::Signature::SIZE)).await?;
        let key = handshake::listen_end(&self, listener, &ack)?;
        Ok((claimed, transcript(&key)))
    }
}

impl<S: Signer> discovery::Handshake for Hybrid<S> {
    fn sign(&self, namespace: &[u8], message: &[u8]) -> S::Signature {
        self.signer.sign(namespace, message)
    }
}
