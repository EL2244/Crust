//! ML-DSA identities for Commonware's signing traits, in two forms.
//!
//! - [PrivateKey], [PublicKey], [Signature]: a peer is named by its whole key.
//! - [NamedKey], [Name], [NamedSignature]: a peer is named by a 48-byte digest of its key, and each
//!   signature carries the key. ML-DSA has no key recovery, and carrying the key gives the same
//!   interface.
//!
//! Both sign union_unique(namespace, message) with deterministic ML-DSA and the empty context
//! string, so any FIPS 204 verifier checks them. This file holds the rules, and the module library
//! hands them to the traits.

mod library;

use chain_handshake::{forms, hash};
use core::{cmp::Ordering, marker::PhantomData, ops::Deref};
use mldsa::{Set, SigningKey};
use std::sync::{Arc, OnceLock};
use zeroize::{Zeroize, Zeroizing};

/// Bytes of a [Name].
pub const NAME: usize = 48;

const SEED: usize = 32;

/// A parameter set of ML-DSA.
pub trait Level: Send + Sync + Unpin + 'static {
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

/// Equality and order are those of the bytes.
macro_rules! bytes {
    ($type:ident, |$this:ident| $bytes:expr) => {
        impl<L: Level> Deref for $type<L> {
            type Target = [u8];
            fn deref(&self) -> &[u8] {
                let $this = self;
                $bytes
            }
        }
        impl<L: Level> PartialEq for $type<L> {
            fn eq(&self, other: &Self) -> bool {
                **self == **other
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
                (**self).cmp(&**other)
            }
        }
    };
}

/// Whether a batch passes: it is not empty, and each of its signatures has passed.
fn all_pass(verdicts: &[bool]) -> bool {
    let mut pass = !verdicts.is_empty();
    for i in 0..verdicts.len() {
        pass &= verdicts[i];
    }
    pass
}

struct Public {
    bytes: Vec<u8>,
    expanded: OnceLock<Option<Box<mldsa::PublicKey>>>,
}

/// An ML-DSA public key. Clones share one expansion, made at the first check.
pub struct PublicKey<L: Level = MlDsa65>(Arc<Public>, PhantomData<L>);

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
        let expand = || Some(Box::new(forms::expand(L::SET, &self.0.bytes)?));
        self.0.expanded.get_or_init(expand).as_deref()
    }

    fn passes(&self, namespace: &[u8], message: &[u8], signature: &Signature<L>) -> bool {
        self.expanded().is_some_and(|key| forms::verify(key, namespace, message, signature))
    }
}

impl<L: Level> Clone for PublicKey<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
bytes!(PublicKey, |this| &this.0.bytes);

/// An encoded ML-DSA signature. It is decoded when it is verified, and wiped with its last clone.
pub struct Signature<L: Level = MlDsa65>(Arc<Zeroizing<Vec<u8>>>, PhantomData<L>);

impl<L: Level> Signature<L> {
    fn new(bytes: Vec<u8>) -> Self {
        Self(Arc::new(Zeroizing::new(bytes)), PhantomData)
    }
}

impl<L: Level> Clone for Signature<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
bytes!(Signature, |this| &this.0);

struct Private<L: Level> {
    seed: Zeroizing<[u8; SEED]>,
    signing: SigningKey,
    public: PublicKey<L>,
}

/// An ML-DSA private key, encoded as its 32-byte seed. Clones share one expansion, which is wiped
/// with the last of them. Making, drawing and decoding wipe their frames, and not the source or the buffer.
pub struct PrivateKey<L: Level = MlDsa65>(Arc<Private<L>>);

impl<L: Level> PrivateKey<L> {
    /// The key that FIPS 204 derives from this seed.
    pub fn new(seed: &[u8; SEED]) -> Self {
        ct::wiped!(if cfg!(debug_assertions) { 1024 << 10 } else { 640 << 10 }, {
            let mut public = vec![0; L::KEY];
            let mut secret = Zeroizing::new(vec![0; L::SET.sk_len()]);
            let made = mldsa::keygen(L::SET, seed, &mut public, &mut secret);
            let signing = SigningKey::expand(L::SET, &secret).filter(|_| made);
            let signing = signing.expect("a loop of FIPS 204 passed its bound");
            Self(Arc::new(Private { seed: Zeroizing::new(*seed), signing, public: PublicKey::new(public) }))
        })
    }

    fn seed(&self) -> &[u8; SEED] {
        &self.0.seed
    }

    fn public(&self) -> PublicKey<L> {
        self.0.public.clone()
    }

    /// Nothing is signed under the mark of a fault, and a signature that fails its checks sets the mark.
    fn checked(&self, faulted: &mut bool, namespace: &[u8], message: &[u8]) -> Option<Vec<u8>> {
        if *faulted {
            return None;
        }
        let sign = |public| forms::sign(&self.0.signing, public, namespace, message);
        let signature = self.0.public.expanded().and_then(sign);
        *faulted = signature.is_none();
        signature
    }

    fn signed(&self, faulted: &mut bool, namespace: &[u8], message: &[u8]) -> Option<Signature<L>> {
        Some(Signature::new(self.checked(faulted, namespace, message)?))
    }
}

impl<L: Level> Clone for PrivateKey<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

/// cSHAKE256 of the key under the label "pq-links/name", cut at 48 bytes.
pub struct Name<L: Level = MlDsa65>([u8; NAME], PhantomData<L>);

impl<L: Level> Name<L> {
    fn new(bytes: [u8; NAME]) -> Self {
        Self(bytes, PhantomData)
    }

    fn of(key: &[u8]) -> Self {
        Self::new(hash::name(key))
    }

    fn passes(&self, namespace: &[u8], message: &[u8], signature: &NamedSignature<L>) -> bool {
        forms::verify_named(L::SET, self, namespace, message, signature)
    }
}

impl<L: Level> Clone for Name<L> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<L: Level> Copy for Name<L> {}
bytes!(Name, |this| &this.0);

/// The signer's public key, then its signature. Both are wiped with the last clone.
pub struct NamedSignature<L: Level = MlDsa65>(Arc<Zeroizing<Vec<u8>>>, PhantomData<L>);

impl<L: Level> NamedSignature<L> {
    /// The bytes have the length of a key and a signature.
    fn new(bytes: Vec<u8>) -> Self {
        Self(Arc::new(Zeroizing::new(bytes)), PhantomData)
    }

    /// The name of the carried key, if the signature passes under it.
    fn signer(&self, namespace: &[u8], message: &[u8]) -> Option<Name<L>> {
        let name = Name::of(&self[..L::KEY]);
        name.passes(namespace, message, self).then_some(name)
    }
}

impl<L: Level> Clone for NamedSignature<L> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}
bytes!(NamedSignature, |this| &this.0);

/// A [PrivateKey] that is known to its peers by its [Name].
pub struct NamedKey<L: Level = MlDsa65> {
    key: PrivateKey<L>,
    name: Name<L>,
}

impl<L: Level> NamedKey<L> {
    fn public(&self) -> Name<L> {
        self.name
    }

    fn signed(&self, faulted: &mut bool, namespace: &[u8], message: &[u8]) -> Option<NamedSignature<L>> {
        let mut signature = self.key.checked(faulted, namespace, message)?;
        let mut bytes = Vec::with_capacity(L::KEY + L::SIGNATURE);
        bytes.extend_from_slice(&self.key.0.public);
        bytes.extend_from_slice(&signature);
        signature.zeroize();
        Some(NamedSignature::new(bytes))
    }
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
