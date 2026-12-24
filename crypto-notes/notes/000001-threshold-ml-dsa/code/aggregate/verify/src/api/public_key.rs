//! Keys, and the refusals of the check of one signature.

use crate::register;
use alloc::boxed::Box;

/// An ML-DSA-65 public key: any string of 1,952 bytes.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct PublicKey(Box<[u8; register::PK_BYTES]>);

impl PublicKey {
    /// The key with these bytes.
    pub fn new(bytes: &[u8; register::PK_BYTES]) -> Self {
        Self(Box::new(*bytes))
    }
    /// The key's bytes.
    pub fn as_bytes(&self) -> &[u8; register::PK_BYTES] {
        &self.0
    }
}

impl core::fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "PublicKey(")?;
        for x in &self.0[..8] {
            write!(f, "{x:02x}")?
        }
        write!(f, "..)")
    }
}

/// Why the check of one signature fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BadSignature {
    /// The list has no such index, or belongs to another form.
    Index,
    /// The signature does not pass, or needs more of the stream of SampleInBall than the circuit reads.
    Signature,
}
