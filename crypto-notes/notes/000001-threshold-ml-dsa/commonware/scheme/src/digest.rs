//! A digest of 48 bytes and its hasher, for blocks and for Commonware's generic code.

use std::fmt;
use std::ops::Deref;

use bytes::BufMut;
use chain_core::DIGEST;
use commonware_codec::{Buf, Error, FixedSize, Read, Write};
use commonware_cryptography::{Digest, Hasher};
use commonware_math::algebra::Random;
use commonware_parallel::Strategy;
use commonware_utils::{Array, Span};
use mldsa::keccak::Xof;
use rand_core::CryptoRng;

const LABEL: &[u8] = b"simplex-lists/data";

/// cSHAKE256 under the label `simplex-lists/data`, cut at 48 bytes.
pub struct Shake48(Xof);

impl Shake48 {
    /// Ends the input and reads out the digest.
    fn close(self) -> Digest48 {
        let mut out = [0; DIGEST];
        self.0.finish().squeeze(&mut out);
        Digest48(out)
    }
}

impl Default for Shake48 {
    fn default() -> Self {
        Self(Xof::labelled(LABEL))
    }
}

impl Hasher for Shake48 {
    type Digest = Digest48;

    fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.0.absorb(bytes);
        self
    }

    fn finalize(self) -> (Self, Digest48) {
        (Self::default(), self.close())
    }

    fn hash(parts: &[&[u8]]) -> Digest48 {
        let mut state = Self::default();
        for part in parts {
            state.0.absorb(part);
        }
        state.close()
    }

    // Two hashes in turn: the strategy goes unused.
    fn hash_pair(left: &[&[u8]], right: &[&[u8]], _: &impl Strategy) -> (Digest48, Digest48) {
        (Self::hash(left), Self::hash(right))
    }
}

/// The output of [`Shake48`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest48(pub [u8; DIGEST]);

impl Digest for Digest48 {
    const EMPTY: Self = Self([0; DIGEST]);
}

impl Span for Digest48 {}

impl Array for Digest48 {}

impl FixedSize for Digest48 {
    const SIZE: usize = DIGEST;
}

impl Read for Digest48 {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        if buf.remaining() < DIGEST {
            return Err(Error::EndOfBuffer);
        }
        let mut raw = [0; DIGEST];
        buf.copy_to_slice(&mut raw);
        Ok(Self(raw))
    }
}

impl Write for Digest48 {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }
}

impl Random for Digest48 {
    fn random(mut rng: impl CryptoRng) -> Self {
        let mut raw = [0; DIGEST];
        rng.fill_bytes(&mut raw);
        Self(raw)
    }
}

impl Deref for Digest48 {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl AsRef<[u8]> for Digest48 {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Display for Digest48 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for Digest48 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
