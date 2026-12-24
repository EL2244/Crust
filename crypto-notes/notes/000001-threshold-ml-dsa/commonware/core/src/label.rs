//! A label on a turn: 64 bytes about the next committee that a client can read without the block.
//!
//! The body digest of a labelled block covers the label and the digest of all else. Validators test
//! the label with the other rules of the block.

use crate::{Digest, hash};
use alloc::vec::Vec;

/// Bytes of a label.
pub const LABEL: usize = 64;

/// A label.
pub type Label = [u8; LABEL];

/// The first byte of the data that a body digest covers. A chain keeps other bodies at another length.
pub const TAG: u8 = 0;

/// The body digest of a block with this label, where `rest` is the digest of all else.
pub fn body(label: &Label, rest: &Digest) -> Digest {
    let mut data = Vec::new();
    data.push(TAG);
    data.extend_from_slice(label);
    data.extend_from_slice(rest);
    hash::data(&data)
}
