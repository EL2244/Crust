//! Vote keys and signatures.

use crate::backend::Backend;
use bytes::{BufMut, Bytes};
use chain_core::{KEY, SIGNATURE};
use commonware_codec::{Buf, Error, FixedSize, Read, Write};
use commonware_formatting::Hex;
use core::fmt::{Debug, Formatter, Result as FmtResult};
use std::sync::{Arc, RwLock};

/// The public half of a vote key.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VoteKey(Arc<[u8; KEY]>);

impl VoteKey {
    /// The key with this encoding. Each string of this length is a key.
    pub fn new(bytes: [u8; KEY]) -> Self {
        Self(Arc::new(bytes))
    }

    /// The encoding.
    pub fn bytes(&self) -> &[u8; KEY] {
        &self.0
    }
}

impl Debug for VoteKey {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "VoteKey({}..)", Hex(&self.0[..8]))
    }
}

impl Write for VoteKey {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0[..]);
    }
}

impl Read for VoteKey {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        if buf.remaining() < KEY {
            return Err(Error::EndOfBuffer);
        }
        let mut bytes = [0u8; KEY];
        buf.copy_to_slice(&mut bytes);
        Ok(Self::new(bytes))
    }
}

impl FixedSize for VoteKey {
    const SIZE: usize = KEY;
}

/// The secret half of a vote key. All clones share one slot, so [`VoteSecret::erase`] ends the key
/// in every scheme that holds it.
pub struct VoteSecret<B: Backend> {
    slot: Arc<RwLock<Option<B::Secret>>>,
    public: VoteKey,
}

impl<B: Backend> VoteSecret<B> {
    /// The key that `seed` gives. The caller draws the seed freshly, stores it before the public
    /// half leaves, and wipes its own copies.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        let (secret, public) = B::generate(seed);
        Self { slot: Arc::new(RwLock::new(Some(secret))), public: VoteKey::new(public) }
    }

    /// A key that was erased before this process started. Its holder keeps its place and signs nothing.
    pub fn erased(public: VoteKey) -> Self {
        Self { slot: Arc::default(), public }
    }

    /// The public half.
    pub const fn public(&self) -> &VoteKey {
        &self.public
    }

    /// Whether the key can still sign.
    pub fn is_live(&self) -> bool {
        self.slot.read().is_ok_and(|slot| slot.is_some())
    }

    /// Wipes the key in memory, so that it never signs again in this process. At the end of a term
    /// the caller must also destroy each stored copy of the seed.
    pub fn erase(&self) {
        *self.slot.write().unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
    }

    /// The signature on `message`, unless the key is erased. It is not yet tested, so it stays on the stack.
    pub(crate) fn sign(&self, message: &[u8]) -> Option<[u8; SIGNATURE]> {
        let slot = self.slot.read().ok()?;
        Some(B::sign(slot.as_ref()?, message))
    }
}

impl<B: Backend> Clone for VoteSecret<B> {
    fn clone(&self) -> Self {
        Self { slot: self.slot.clone(), public: self.public.clone() }
    }
}

impl<B: Backend> Debug for VoteSecret<B> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "VoteSecret({:?})", self.public)
    }
}

/// The 3,309 bytes of an ML-DSA-65 signature. They are decoded when they are verified.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Signature(pub(crate) Bytes);

impl Signature {
    /// The signature with this encoding, if the length is right.
    pub fn new(bytes: Bytes) -> Option<Self> {
        (bytes.len() == SIGNATURE).then_some(Self(bytes))
    }
}

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Debug for Signature {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Signature({}..)", Hex(&self.0[..8]))
    }
}

impl Write for Signature {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }
}

impl Read for Signature {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        if buf.remaining() < SIGNATURE {
            return Err(Error::EndOfBuffer);
        }
        // A copy, so that a vote that is kept does not hold on to the buffer of the network.
        let mut bytes = vec![0u8; SIGNATURE];
        buf.copy_to_slice(&mut bytes);
        Ok(Self(bytes.into()))
    }
}

impl FixedSize for Signature {
    const SIZE: usize = SIGNATURE;
}
