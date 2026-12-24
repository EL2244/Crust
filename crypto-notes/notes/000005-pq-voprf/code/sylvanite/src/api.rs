//! Keys, states and the protocol's operations (SPEC.md sections 9 to 11). The logic is in code/core/src/api.rs.
//! Functions that compute on secrets draw random bytes if needed and call the core under `guarded`, here or in
//! scheme.rs. Those that read public keys and references only call it directly.

use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use crate::coins::Coins;
use crate::scheme::{Dispatch, Eval, Key, Schemes, Secret, State};
use crate::suite::{Single, Suite};
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;
use sylvanite_core::api as base;
use sylvanite_ct::guard::guarded;
use zeroize::{Zeroize, Zeroizing};

pub use sylvanite_core::error::ApiError as Error;

/// A PRF output. Compared in constant time and erased on drop. It is boxed, so moving it copies no secret.
pub struct Output(Box<[u8; DIGEST_BYTES]>);

impl Clone for Output {
    fn clone(&self) -> Self {
        guarded(|| Output(self.0.clone()))
    }
}

impl Output {
    pub(crate) fn new(x: [u8; DIGEST_BYTES]) -> Self {
        Output(Box::new(x))
    }

    pub fn as_bytes(&self) -> &[u8; DIGEST_BYTES] {
        &self.0
    }

    /// Whether `other` holds the same bytes, in constant time.
    pub fn matches(&self, other: &[u8]) -> bool {
        guarded(|| base::same_bytes(&*self.0, other))
    }
}

impl PartialEq for Output {
    fn eq(&self, other: &Self) -> bool {
        self.matches(&*other.0)
    }
}

impl Eq for Output {}

impl Zeroize for Output {
    fn zeroize(&mut self) {
        self.0.zeroize()
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for Output {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Output(..)")
    }
}

/// Names a public key: the suite id and the key id.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyRef([u8; REF_LEN]);

impl KeyRef {
    pub fn from_bytes(b: &[u8]) -> Result<Self, Error> {
        base::parse_ref(b).map(KeyRef)
    }

    pub fn as_bytes(&self) -> &[u8; REF_LEN] {
        &self.0
    }

    pub fn suite_id(&self) -> u8 {
        self.0[0]
    }

    pub fn key_id(&self) -> &[u8] {
        &self.0[1..]
    }
}

/// The reference of a key whose proof this client has checked. A key without a valid proof can reveal every
/// input, and Finalize does not notice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Validated<R>(pub(crate) R);

impl<R> Validated<R> {
    /// Checks nothing. The reference must come from `validated`, here or at a party that this client trusts with
    /// its privacy, through storage that only they can write; never from the server or its directory.
    pub fn from_protected_storage(reference: R) -> Self {
        Validated(reference)
    }

    /// The reference, to store.
    pub fn reference(&self) -> &R {
        &self.0
    }
}

pub(crate) fn random<const N: usize>(rng: &mut (impl Coins + ?Sized)) -> Result<Zeroizing<[u8; N]>, Error> {
    let mut b = Zeroizing::new([0u8; N]);
    rng.coins(&mut *b)?;
    Ok(b)
}

/// A key seed from a master secret of at least SEED_LEN bytes and a label (SPEC.md 9.1).
pub fn derive_seed<S: Suite>(master: &[u8], label: &[u8]) -> Result<Box<Zeroizing<[u8; DIGEST_BYTES]>>, Error> {
    guarded(|| base::derive_seed(S::ID, master, label).map(|x| Box::new(Zeroizing::new(x))))
}

type Of<S> = PhantomData<fn() -> S>;

/// A public key that may be used for blinding.
pub struct PublicKey<S: Suite>(Key, Of<S>);

impl<S: Suite> PublicKey<S> {
    /// Checks the key's proof and that it is the key named by `expected`.
    pub fn validate(pk: &[u8], expected: &KeyRef) -> Result<Self, Error> {
        let key = Arc::new(base::PublicKey::validate(S::ID, pk, &expected.0)?);
        Ok(PublicKey(Key(key), PhantomData))
    }

    /// Checks the key's proof, whichever key it is. Unlinkability needs all clients to use the same key.
    pub fn validate_any(pk: &[u8]) -> Result<Self, Error> {
        let key = Arc::new(base::PublicKey::validate_any(S::ID, pk)?);
        Ok(PublicKey(Key(key), PhantomData))
    }

    /// The form to store: the proof is replaced by its digest. Checks the encoding only.
    pub fn shorten(pk: &[u8]) -> Result<Vec<u8>, Error> {
        base::PublicKey::shorten(S::ID, pk)
    }

    /// Loads the stored form without checking a proof.
    pub fn from_short(short: &[u8], validated: &Validated<KeyRef>) -> Result<Self, Error> {
        let key = Arc::new(base::PublicKey::from_short(S::ID, short, &validated.0.0)?);
        Ok(PublicKey(Key(key), PhantomData))
    }

    /// What `from_short` needs later.
    pub fn validated(&self) -> Validated<KeyRef> {
        Validated(self.key_ref())
    }

    pub fn key_ref(&self) -> KeyRef {
        KeyRef(self.0.0.key_ref())
    }

    /// Blinds exactly `S::OUTPUTS` inputs under the public tag `info`. Returns the request to send and the
    /// state to keep.
    pub fn blind_batch(
        &self,
        inputs: &[&[u8]],
        info: &[u8],
        rng: &mut (impl Coins + ?Sized),
    ) -> Result<(Vec<u8>, ClientState<S>), Error> {
        let longest = inputs.iter().map(|x| x.len()).max().unwrap_or(0);
        if !self.0.0.inputs_ok(inputs.len(), longest) {
            return Err(Error::InvalidInput);
        }
        guarded(|| {
            let (rnd, inputs) = (random(rng)?, inputs.iter().map(|x| x.to_vec()).collect());
            self.0.0.blind(inputs, info, &rnd).map(|(r, s)| (r, ClientState(State(self.0.clone(), Box::new(s)), PhantomData)))
        })
    }
}

impl<S: Single> PublicKey<S> {
    /// Blinds one input. Returns the request to send and the state to keep.
    pub fn blind(
        &self,
        input: &[u8],
        info: &[u8],
        rng: &mut (impl Coins + ?Sized),
    ) -> Result<(Vec<u8>, ClientState<S>), Error> {
        self.blind_batch(&[input], info, rng)
    }
}

/// The client's secrets for one request. Finalizing consumes it, whether or not the response is valid.
pub struct ClientState<S: Suite>(State, Of<S>);

impl<S: Suite> ClientState<S> {
    /// One output per input, in order.
    pub fn finalize_batch(self, response: &[u8]) -> Result<Vec<Output>, Error> {
        self.0.finalize(response)
    }
}

impl<S: Single> ClientState<S> {
    pub fn finalize(mut self, response: &[u8]) -> Result<Output, Error> {
        guarded(|| self.0.0.0.finalize_one(&mut self.0.1, response).map(Output::new))
    }
}

/// The server's secret key. After a first `Fault`, `blind_evaluate`, `evaluate` and `public_key` give `Fault` only.
/// Faults in the program's code or constants are not detected and can give the key away: use ECC memory.
pub struct Server<S: Suite>(Secret, Of<S>);

impl<S: Suite> Server<S> {
    fn made(new: (base::Server, Vec<u8>)) -> Result<(Self, Vec<u8>), Error> {
        Secret::made(S::ID, new).map(|(k, pk)| (Server(k, PhantomData), pk))
    }

    /// A new key and the public key to publish. Takes up to a few seconds.
    pub fn generate(rng: &mut (impl Coins + ?Sized)) -> Result<(Self, Vec<u8>), Error> {
        guarded(|| {
            let seed = random(rng)?;
            base::Server::generate(S::ID, &seed).and_then(Self::made)
        })
    }

    /// The key that a seed defines. A seed must be uniform, secret, and used for nothing else.
    ///
    /// Two different public keys from one seed reveal the secret key, and a key computed with one faulty bit can
    /// still have a valid proof. So the key is computed twice. Callers that recorded `key_ref` must use
    /// `from_seed_expecting`.
    pub fn from_seed(seed: &[u8; DIGEST_BYTES]) -> Result<(Self, Vec<u8>), Error> {
        guarded(|| base::Server::from_seed(S::ID, seed).and_then(Self::made))
    }

    /// As `from_seed`, for a key whose reference was recorded: `Fault` unless the key is valid under `expected`.
    pub fn from_seed_expecting(seed: &[u8; DIGEST_BYTES], expected: &KeyRef) -> Result<(Self, Vec<u8>), Error> {
        guarded(|| base::Server::from_seed_expecting(S::ID, seed, &expected.0).and_then(Self::made))
    }

    /// Computes the public key again, as slowly as `generate`. `Fault` if it does not match the stored key id.
    pub fn public_key(&self) -> Result<Vec<u8>, Error> {
        self.0.run(|k| k.public_key())
    }

    pub fn from_bytes(sk: &[u8]) -> Result<Self, Error> {
        Dispatch::load(S::ID, sk).map(|k| Server(k, PhantomData))
    }

    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        self.0.to_bytes()
    }

    pub fn key_ref(&self) -> KeyRef {
        KeyRef(self.0.0.key_ref())
    }

    /// Checks that `pk` is valid and belongs to this key, for example before publishing it.
    pub fn check_public_key(&self, pk: &[u8]) -> Result<(), Error> {
        self.0.0.check_public_key(pk)
    }

    /// Answers a request. Every answer gives the client `S::OUTPUTS` evaluations: count them.
    /// The request is decrypted twice, from two copies of the key; the copies and the responses are compared.
    pub fn blind_evaluate(&self, request: &[u8], info: &[u8]) -> Result<Vec<u8>, Error> {
        self.0.blind_evaluate(request, info)
    }

    /// The output for an input, computed directly.
    pub fn evaluate(&self, input: &[u8], info: &[u8]) -> Result<Output, Error> {
        self.0.run(|k| k.evaluate(input, info).map(Output::new))
    }

    /// The encoded key for parties that only run `evaluate`. Its holder can compute every output.
    pub fn evaluation_key(&self) -> Zeroizing<Vec<u8>> {
        self.0.evaluation_key()
    }

    /// Whether a call has met a fault. Check the machine, and do not load the key again to go on.
    pub fn faulted(&self) -> bool {
        self.0.faulted()
    }
}

/// An evaluation-only key, for example for token redemption. It stops at its first `Fault`, as [`Server`].
pub struct Evaluator<S: Suite>(Eval, Of<S>);

impl<S: Suite> Evaluator<S> {
    /// Nothing ties the secret part of `ek` to the key id. Store it with [`add_check`](crate::add_check).
    pub fn from_bytes(ek: &[u8]) -> Result<Self, Error> {
        Dispatch::evaluator(S::ID, ek).map(|k| Evaluator(k, PhantomData))
    }

    pub fn key_ref(&self) -> KeyRef {
        KeyRef(self.0.0.key_ref())
    }

    pub fn evaluate(&self, input: &[u8], info: &[u8]) -> Result<Output, Error> {
        self.0.evaluate(input, info)
    }

    /// Whether `output` is the output for this input, in constant time. False on any error.
    pub fn verify(&self, input: &[u8], info: &[u8], output: &[u8]) -> bool {
        self.0.verify(input, info, output)
    }

    /// Whether a call has met a fault. Check the machine, and do not load the key again to go on.
    pub fn faulted(&self) -> bool {
        self.0.faulted()
    }
}
