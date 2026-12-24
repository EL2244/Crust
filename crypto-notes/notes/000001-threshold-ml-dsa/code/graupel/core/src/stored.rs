//! A checksum for each record at rest: a share, its tags, a registration or the keys of a device. It stops damage,
//! such as a hole of zeros, and it stops no writer. The test on which a host erases a share stands here too.
use crate::ext::key_file_holds;
use crate::fips::PK_BYTES;
use crate::hash::Digest;
use crate::key::KeyShare;
use crate::{Abort, hash};
use core::hint::black_box;
use zeroize::Zeroizing;

/// The bytes of the stack that a call on secrets overwrites when it ends.
pub(crate) const STACK: usize = 1 << 14;

/// The bytes that seal appends.
pub const CHECKSUM: usize = 32;

/// Whether two strings are equal. The lengths and the verdict are public.
pub fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut wrong = 0;
    for k in 0..a.len() {
        wrong |= a[k] ^ b[k];
    }
    ct::open(black_box(wrong) == 0)
}

/// The bytes to write: the record and its checksum.
pub fn seal(record: &[u8]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(STACK, {
        let mut out = Zeroizing::new(Vec::with_capacity(record.len() + CHECKSUM));
        out.extend_from_slice(record);
        out.extend_from_slice(&hash::stored(record)[..CHECKSUM]);
        out
    })
}

/// The record in bytes that seal wrote, if they read whole.
pub fn open(bytes: &[u8]) -> Result<&[u8], Abort> {
    ct::wiped!(STACK, {
        if bytes.len() < CHECKSUM {
            return Err(Abort::Malformed);
        }
        let (record, checksum) = bytes.split_at(bytes.len() - CHECKSUM);
        if equal(checksum, &hash::stored(record)[..CHECKSUM]) { Ok(record) } else { Err(Abort::Malformed) }
    })
}

impl KeyShare {
    /// The bytes to write at rest: those of encode, with their checksum.
    pub fn sealed(&self) -> Zeroizing<Vec<u8>> {
        seal(&self.encode())
    }

    /// Reads what sealed wrote, if it reads whole. A host loads by this call, and not by decode.
    pub fn unseal(bytes: &[u8]) -> Result<Self, Abort> {
        Self::decode(open(bytes)?)
    }

    /// The same for a record that comes from a dealer, which has the table's hash as its handle, order 0 and no origin.
    pub fn unseal_dealt(bytes: &[u8]) -> Result<Self, Abort> {
        let share = Self::unseal(bytes)?;
        let dealt = share.group.handle == share.group.table && share.order == 0 && share.origin == [0; 64];
        if dealt { Ok(share) } else { Err(Abort::Malformed) }
    }

    /// Whether a key file calls for the erasure of this share: it holds under the share's public key and table, and
    /// its order lies above the share's. A share with no committee takes part in no erasure.
    pub fn retired_by(&self, file: &[u8]) -> bool {
        let order = file_order(&self.group.public_key, &self.group.table, file);
        self.committee != hash::committee(self.group.threshold, 0, &[]) && order > Some(self.order)
    }
}

/// The order in a key file, if it holds under this public key and table. It serves a place whose share does not load.
pub fn file_order(key: &[u8; PK_BYTES], table: &Digest, file: &[u8]) -> Option<u64> {
    if !key_file_holds(key, table, file) {
        return None;
    }
    let mut order = [0; 8];
    order.copy_from_slice(&file[..8]);
    Some(u64::from_le_bytes(order))
}
