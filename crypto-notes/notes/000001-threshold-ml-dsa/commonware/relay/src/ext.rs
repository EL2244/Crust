//! The calls that leave the relay's rules.

use bytes::Bytes;
use commonware_codec::FixedSize;
use commonware_cryptography::Hasher;

/// A hash of byte strings.
pub trait Hash {
    /// The length of a digest.
    const SIZE: usize;

    /// The digest of the parts, joined. It must have [Self::SIZE] bytes.
    fn of(parts: &[&[u8]]) -> Vec<u8>;
}

impl<H: Hasher> Hash for H {
    const SIZE: usize = H::Digest::SIZE;

    fn of(parts: &[&[u8]]) -> Vec<u8> {
        H::hash(parts).as_ref().to_vec()
    }
}

/// The bytes of `part`. They share the buffer of `whole` if they lie in it.
pub fn within(whole: &Bytes, part: &[u8]) -> Bytes {
    let (outer, inner) = (whole.as_ptr_range(), part.as_ptr_range());
    if outer.start <= inner.start && inner.end <= outer.end {
        whole.slice_ref(part)
    } else {
        Bytes::copy_from_slice(part)
    }
}
