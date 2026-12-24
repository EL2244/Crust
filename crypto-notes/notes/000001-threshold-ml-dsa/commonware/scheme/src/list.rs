//! The certificate: a list of a quorum's signatures.

use bytes::{BufMut, Bytes, BytesMut};
use chain_core::{
    committee::{MAX_MEMBERS, quorum},
    list,
};
use commonware_codec::{Buf, BufsMut, EncodeSize, Error, Read, Write};
use core::fmt::{Debug, Formatter, Result as FmtResult};

/// A list in `chain-core`'s encoding, with exactly a quorum of signatures. A value of this type has
/// the right shape for the N that it states. Nothing else about it has been checked.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct List(Bytes);

impl List {
    /// The list with this encoding, if it holds exactly a quorum of signatures.
    pub fn new(bytes: Bytes) -> Option<Self> {
        if bytes.len() < 2 {
            return None;
        }
        let n = chain_core::bytes::get_u16(&bytes);
        if n == 0 {
            return None;
        }
        list::signers(n, quorum(n), &bytes)?;
        Some(Self(bytes))
    }

    /// The number N of members that the list states.
    pub fn members(&self) -> usize {
        chain_core::bytes::get_u16(&self.0)
    }

    /// The signers in ascending order.
    pub fn signers(&self) -> Vec<usize> {
        let n = self.members();
        list::signers(n, quorum(n), &self.0).expect("the shape was checked")
    }

    /// The encoding.
    pub const fn bytes(&self) -> &Bytes {
        &self.0
    }

    /// The largest encoding over at most `members` members.
    pub fn max_size(members: u32) -> usize {
        let n = (members as usize).clamp(1, MAX_MEMBERS);
        list::size(n, quorum(n))
    }
}

impl Debug for List {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "List({:?} of {})", self.signers(), self.members())
    }
}

impl Write for List {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }

    fn write_bufs(&self, buf: &mut impl BufsMut) {
        buf.push(self.0.clone());
    }
}

impl EncodeSize for List {
    fn encode_size(&self) -> usize {
        self.0.len()
    }

    fn encode_inline_size(&self) -> usize {
        0
    }
}

impl Read for List {
    /// The most members that the list may state.
    type Cfg = usize;

    fn read_cfg(buf: &mut impl Buf, most: &usize) -> Result<Self, Error> {
        if buf.remaining() < 2 {
            return Err(Error::EndOfBuffer);
        }
        let n = buf.get_u16() as usize;
        if n == 0 || n > *most || n > MAX_MEMBERS {
            return Err(Error::Invalid("List", "number of members"));
        }
        let size = list::size(n, quorum(n));
        if buf.remaining() < size - 2 {
            return Err(Error::EndOfBuffer);
        }
        let mut bytes = BytesMut::with_capacity(size);
        bytes.put_u16(n as u16);
        bytes.resize(size, 0);
        buf.copy_to_slice(&mut bytes[2..]);
        Self::new(bytes.freeze()).ok_or(Error::Invalid("List", "signers"))
    }
}
