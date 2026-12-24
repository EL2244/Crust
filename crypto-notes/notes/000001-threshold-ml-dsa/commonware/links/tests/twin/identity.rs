//! ML-DSA identities for Commonware's signing traits, in two forms.
//!
//! - [PrivateKey], [PublicKey], [Signature]: a peer is named by its whole key.
//! - [NamedKey], [Name], [NamedSignature]: a peer is named by a 48-byte digest of its key, and each
//!   signature carries the key. ML-DSA has no key recovery, and carrying the key gives the same
//!   interface.
//!
//! Both sign union_unique(namespace, message) with deterministic ML-DSA and the empty context
//! string, so any FIPS 204 verifier checks them.

use bytes::BufMut;
use chain_handshake::{forms, hash as labelled};
use chain_scheme::{Backend, Plain};
use commonware_codec::{Buf, Error, FixedSize, Read, ReadExt, Write};
use commonware_cryptography::{BatchEntry, BatchVerifier, Recoverable, Signer, Verifier};
use commonware_formatting::Hex;
use commonware_math::algebra::Random;
use commonware_parallel::Strategy;
use commonware_utils::{Array, Span};
use core::{cmp::Ordering, fmt, hash, marker::PhantomData, ops::Deref};
use mldsa::{Set, SigningKey};
use rand_core::CryptoRng;
use std::sync::{Arc, OnceLock, atomic::Ordering::SeqCst};
use zeroize::Zeroizing;

/// Bytes of a [Name].
pub const NAME: usize = 48;

const SEED: usize = 32;

/// A parameter set of ML-DSA.
pub trait Level: Send + Sync + 'static {
    /// The set.
    const SET: Set;
    /// Bytes of a public key.
    const KEY: usize = Self::SET.pk_len();
    /// Bytes of a signature.
    const SIGNATURE: usize = Self::SET.sig_len();
}

/// ML-DSA-44.
pub struct MlDsa44;
/// ML-DSA-65.
pub struct MlDsa65;
/// ML-DSA-87.
pub struct MlDsa87;

impl Level for MlDsa44 {
    const SET: Set = Set::MlDsa44;
}
impl Level for MlDsa65 {
    const SET: Set = Set::MlDsa65;
}
impl Level for MlDsa87 {
    const SET: Set = Set::MlDsa87;
}

/// The traits that a type takes from its bytes alone.
macro_rules! array {
    ($type:ident, $size:expr, |$this:ident| $bytes:expr) => {
        impl<L: Level> Deref for $type<L> {
            type Target = [u8];
            fn deref(&self) -> &[u8] {
                let $this = self;
                $bytes
            }
        }
        impl<L: Level> AsRef<[u8]> for $type<L> {
            fn as_ref(&self) -> &[u8] {
                self
            }
        }
        impl<L: Level> PartialEq for $type<L> {
            fn eq(&self, other: &Self) -> bool {
                self[..] == other[..]
            }
        }
        impl<L: Level> Eq for $type<L> {}
        impl<L: Level> PartialOrd for $type<L> {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
        impl<L: Level> Ord for $type<L> {
            fn cmp(&self, other: &Self) -> Ordering {
                self[..].cmp(&other[..])
            }
        }
        impl<L: Level> hash::Hash for $type<L> {
            fn hash<H: hash::Hasher>(&self, state: &mut H) {
                self[..].hash(state);
            }
        }
        impl<L: Level> fmt::Debug for $type<L> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self, f)
            }
        }
        impl<L: Level> Write for $type<L> {
            fn write(&self, buf: &mut impl BufMut) {
                buf.put_slice(self);
            }
        }
        impl<L: Level> FixedSize for $type<L> {
            const SIZE: usize = $size;
        }
        impl<L: Level> Span for $type<L> {}
        impl<L: Level> Array for $type<L> {}
    };
}

fn read_exact(buf: &mut impl Buf, len: usize) -> Result<Vec<u8>, Error> {
    if buf.remaining() < len {
        return Err(Error::EndOfBuffer);
    }
    let mut bytes = vec![0; len];
    buf.copy_to_slice(&mut bytes);
    Ok(bytes)
}

/// ML-DSA has no batch check, so each signature is verified alone, side by side.
fn verify_each<'a, P, T, F>(items: &'a [T], project: F, strategy: &impl Strategy) -> bool
where
    P: commonware_cryptography::PublicKey,
    T: Sync,
    F: Fn(usize, &'a T) -> BatchEntry<'a, P> + Sync,
{
    let verdicts = strategy.map_collect_vec(items.iter().enumerate(), |(i, item)| {
        let entry = project(i, item);
        let key = entry.public_key;
        key.verify(entry.namespace, entry.message, entry.signature)
    });
    !verdicts.is_empty() && verdicts.into_iter().all(|valid| valid)
}

struct Public {
    bytes: Vec<u8>,
    expanded: OnceLock<Option<Box<mldsa::PublicKey>>>,
}

/// An ML-DSA public key. Clones share one expansion, made at the first check.
pub struct PublicKey<L: Level = MlDsa65>(Arc<Public>, PhantomData<fn() -> L>);

impl<L: Level> PublicKey<L> {
    fn new(bytes: Vec<u8>) -> Self {
        let expanded = OnceLock::new();
        Self(Arc::new(Public { bytes, expanded }), PhantomData)
    }

    /// The digest that names this key.
    pub fn name(&self) -> Name<L> {
        Name::of(self)
    }

    fn expanded(&self) -> Option<&mldsa::PublicKey> {
        let expand = || forms::expand(L::SET, &self.0.bytes).map(Box::new);
        self.0.expanded.get_or_init(expand).as_deref()
    }
}

impl<L: Level> Clone for PublicKey<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
array!(PublicKey, L::KEY, |this| &this.0.bytes);

/// Logs and metrics show the name, since the key has thousands of digits.
impl<L: Level> fmt::Display for PublicKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.name().fmt(f)
    }
}

impl<L: Level> Read for PublicKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, L::KEY).map(Self::new)
    }
}

impl<L: Level> Verifier for PublicKey<L> {
    type Signature = Signature<L>;
    fn verify(&self, namespace: &[u8], message: &[u8], signature: &Signature<L>) -> bool {
        self.expanded().is_some_and(|key| forms::verify(key, namespace, message, signature))
    }
}

impl<L: Level> commonware_cryptography::PublicKey for PublicKey<L> {}

impl<L: Level> BatchVerifier for PublicKey<L> {
    fn verify_batch<'a, R, T, F>(_: &mut R, items: &'a [T], project: F, strategy: &impl Strategy) -> bool
    where
        R: CryptoRng,
        T: Sync,
        F: Fn(usize, &'a T) -> BatchEntry<'a, Self> + Sync,
    {
        verify_each(items, project, strategy)
    }
}

/// An encoded ML-DSA signature. It is decoded when it is verified.
pub struct Signature<L: Level = MlDsa65>(Arc<[u8]>, PhantomData<fn() -> L>);

impl<L: Level> Clone for Signature<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
array!(Signature, L::SIGNATURE, |this| &this.0);

impl<L: Level> fmt::Display for Signature<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for Signature<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, L::SIGNATURE).map(|bytes| Self(bytes.into(), PhantomData))
    }
}

impl<L: Level> commonware_cryptography::Signature for Signature<L> {}

struct Private<L: Level> {
    seed: Zeroizing<[u8; SEED]>,
    signing: SigningKey,
    public: PublicKey<L>,
}

/// An ML-DSA private key, encoded as its 32-byte seed. Clones share one expansion, which is wiped
/// with the last of them.
pub struct PrivateKey<L: Level = MlDsa65>(Arc<Private<L>>);

impl<L: Level> PrivateKey<L> {
    /// The key that FIPS 204 derives from this seed.
    pub fn new(seed: &[u8; SEED]) -> Self {
        let mut public = vec![0; L::KEY];
        let mut secret = Zeroizing::new(vec![0; L::SET.sk_len()]);
        let made = mldsa::keygen(L::SET, seed, &mut public, &mut secret);
        let signing = SigningKey::expand(L::SET, &secret).filter(|_| made);
        let signing = signing.expect("a loop of FIPS 204 passed its bound");
        Self(Arc::new(Private { seed: Zeroizing::new(*seed), signing, public: PublicKey::new(public) }))
    }

    fn sign_checked(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        // Identity keys and vote keys share one mark, so a fault under any key ends signing under all.
        let faulted = Plain::faulted();
        assert!(!faulted.load(SeqCst), "signing has met a fault in this process");
        let sign = |public| forms::sign(&self.0.signing, public, namespace, message);
        let signature = self.0.public.expanded().and_then(sign);
        faulted.fetch_or(signature.is_none(), SeqCst);
        signature.expect("a fault in signing: the signature does not verify")
    }
}

impl<L: Level> Clone for PrivateKey<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<L: Level> fmt::Debug for PrivateKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PrivateKey({})", self.0.public)
    }
}

impl<L: Level> Random for PrivateKey<L> {
    fn random(mut rng: impl CryptoRng) -> Self {
        let mut seed = Zeroizing::new([0; SEED]);
        rng.fill_bytes(&mut *seed);
        Self::new(&seed)
    }
}

impl<L: Level> Signer for PrivateKey<L> {
    type Signature = Signature<L>;
    type PublicKey = PublicKey<L>;

    fn public_key(&self) -> PublicKey<L> {
        self.0.public.clone()
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> Signature<L> {
        Signature(self.sign_checked(namespace, message).into(), PhantomData)
    }
}

impl<L: Level> Write for PrivateKey<L> {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&*self.0.seed);
    }
}

impl<L: Level> Read for PrivateKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let seed = Zeroizing::new(<[u8; SEED]>::read(buf)?);
        Ok(Self::new(&seed))
    }
}

impl<L: Level> FixedSize for PrivateKey<L> {
    const SIZE: usize = SEED;
}

impl<L: Level> commonware_cryptography::PrivateKey for PrivateKey<L> {}

/// cSHAKE256 of the key under the label "pq-links/name", cut at 48 bytes.
pub struct Name<L: Level = MlDsa65>([u8; NAME], PhantomData<fn() -> L>);

impl<L: Level> Name<L> {
    fn of(key: &[u8]) -> Self {
        Self(labelled::name(key), PhantomData)
    }
}

impl<L: Level> Clone for Name<L> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<L: Level> Copy for Name<L> {}
array!(Name, NAME, |this| &this.0);

impl<L: Level> fmt::Display for Name<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for Name<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self(<[u8; NAME]>::read(buf)?, PhantomData))
    }
}

impl<L: Level> Verifier for Name<L> {
    type Signature = NamedSignature<L>;
    fn verify(&self, namespace: &[u8], message: &[u8], signature: &NamedSignature<L>) -> bool {
        forms::verify_named(L::SET, self, namespace, message, signature)
    }
}

impl<L: Level> commonware_cryptography::PublicKey for Name<L> {}

impl<L: Level> BatchVerifier for Name<L> {
    fn verify_batch<'a, R, T, F>(_: &mut R, items: &'a [T], project: F, strategy: &impl Strategy) -> bool
    where
        R: CryptoRng,
        T: Sync,
        F: Fn(usize, &'a T) -> BatchEntry<'a, Self> + Sync,
    {
        verify_each(items, project, strategy)
    }
}

/// The signer's public key, then its signature.
pub struct NamedSignature<L: Level = MlDsa65>(Arc<[u8]>, PhantomData<fn() -> L>);

impl<L: Level> Clone for NamedSignature<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
array!(NamedSignature, L::KEY + L::SIGNATURE, |this| &this.0);

impl<L: Level> fmt::Display for NamedSignature<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for NamedSignature<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, Self::SIZE).map(|bytes| Self(bytes.into(), PhantomData))
    }
}

impl<L: Level> commonware_cryptography::Signature for NamedSignature<L> {}

impl<L: Level> Recoverable for NamedSignature<L> {
    type PublicKey = Name<L>;
    fn recover_signer(&self, namespace: &[u8], message: &[u8]) -> Option<Name<L>> {
        let name = Name::of(&self[..L::KEY]);
        name.verify(namespace, message, self).then_some(name)
    }
}

/// A [PrivateKey] that is known to its peers by its [Name].
pub struct NamedKey<L: Level = MlDsa65> {
    key: PrivateKey<L>,
    name: Name<L>,
}

impl<L: Level> From<PrivateKey<L>> for NamedKey<L> {
    fn from(key: PrivateKey<L>) -> Self {
        let name = key.0.public.name();
        Self { key, name }
    }
}

impl<L: Level> Clone for NamedKey<L> {
    fn clone(&self) -> Self {
        Self { key: self.key.clone(), name: self.name }
    }
}

impl<L: Level> fmt::Debug for NamedKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NamedKey({})", self.name)
    }
}

impl<L: Level> Random for NamedKey<L> {
    fn random(rng: impl CryptoRng) -> Self {
        PrivateKey::random(rng).into()
    }
}

impl<L: Level> Signer for NamedKey<L> {
    type Signature = NamedSignature<L>;
    type PublicKey = Name<L>;

    fn public_key(&self) -> Name<L> {
        self.name
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> NamedSignature<L> {
        let signature = self.key.sign_checked(namespace, message);
        let bytes = [&self.key.0.public[..], &signature].concat();
        NamedSignature(bytes.into(), PhantomData)
    }
}

impl<L: Level> Write for NamedKey<L> {
    fn write(&self, buf: &mut impl BufMut) {
        self.key.write(buf);
    }
}

impl<L: Level> Read for NamedKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        PrivateKey::read(buf).map(Self::from)
    }
}

impl<L: Level> FixedSize for NamedKey<L> {
    const SIZE: usize = SEED;
}

impl<L: Level> commonware_cryptography::PrivateKey for NamedKey<L> {}
