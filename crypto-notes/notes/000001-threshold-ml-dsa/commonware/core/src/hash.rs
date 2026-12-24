//! The hashes, each from bytes to bytes: cSHAKE256 with no function name and a label of its own as
//! the customization string, cut at 48 bytes. A proof may treat each as a random oracle.

use crate::{DIGEST, Digest};
use mldsa::keccak::Xof;

/// cSHAKE256 of `data` under `label`, cut at 48 bytes.
fn labelled(label: &[u8], data: &[u8]) -> Digest {
    let mut out = [0u8; DIGEST];
    Xof::labelled(label).with(data).finish().squeeze(&mut out);
    out
}

/// The digest of a committee's encoding.
pub fn committee(encoding: &[u8]) -> Digest {
    labelled(b"simplex-lists/committee", encoding)
}

/// The digest that stands for an identity key in a committee.
pub fn identity(identity_key: &[u8]) -> Digest {
    labelled(b"simplex-lists/identity", identity_key)
}

/// The digest of a header's encoding, which is the digest of its block.
pub fn header(encoding: &[u8]) -> Digest {
    labelled(b"simplex-lists/header", encoding)
}

/// The digest of data of the application, such as a block's body.
pub fn data(bytes: &[u8]) -> Digest {
    labelled(b"simplex-lists/data", bytes)
}
