//! The messages on the channel beside consensus.

use crate::block::{Block, max_change_size, max_list_size, max_members_size, read_list, read_members};
use crate::rules::{Item, Members, Params};
use bytes::{BufMut, Bytes};
use chain_core::header::{HEADER, Header};
use chain_core::{DIGEST, Digest, SIGNATURE};
use chain_scheme::Signature;
use commonware_codec::{Buf, EncodeSize, Error, Read, ReadExt, Write};
use commonware_consensus::BoundedBlock;
use commonware_cryptography::PublicKey;

/// Reads a header.
pub(crate) fn read_header(buf: &mut impl Buf) -> Result<Header, Error> {
    Header::decode(&<[u8; HEADER]>::read(buf)?).ok_or(Error::Invalid("Header", "form"))
}

/// What moves a client or a node over a turn: its header, the attestations of a quorum of the old
/// committee, and the new committee.
#[derive(Clone)]
pub struct Turn<P: PublicKey> {
    /// The header.
    pub header: Header,
    /// A list of T attestations.
    pub attestations: Bytes,
    /// The committee that the header names.
    pub members: Members<P>,
}

impl<P: PublicKey> Write for Turn<P> {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.header.encode());
        self.attestations.write(buf);
        self.members.write(buf);
    }
}

impl<P: PublicKey> EncodeSize for Turn<P> {
    fn encode_size(&self) -> usize {
        HEADER + self.attestations.encode_size() + self.members.encode_size()
    }
}

impl<P: PublicKey> Read for Turn<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        Ok(Turn {
            header: read_header(buf)?,
            attestations: read_list(buf, params)?,
            members: read_members(buf, params)?,
        })
    }
}

/// One member's statement that a header is final.
#[derive(Clone)]
pub struct Attestation {
    /// The height of the header.
    pub height: u64,
    /// The digest of the header.
    pub digest: Digest,
    /// The member's index.
    pub index: u32,
    /// The signature.
    pub signature: Signature,
}

/// A message.
#[derive(Clone)]
#[allow(clippy::large_enum_variant)]
pub enum Message<P: PublicKey> {
    /// An item for a leader to include. The scope is the domain of the term, or for a ready mark a
    /// digest of the domain and the change, so that a node on another state drops it with no blame.
    Item(Digest, Item<P>),
    /// An attestation.
    Attest(Attestation),
    /// A request for the first turn above a height, with its finalization if the flag is set.
    Want(u64, bool),
    /// A turn, and the encodings of its finalization and its block, or nothing.
    Turn(Turn<P>, Bytes, Bytes),
    /// The sender holds no attested turn above this height.
    Nothing(u64),
}

/// The scope of an encoded message, if it holds an item.
pub(crate) fn scope(message: &[u8]) -> Option<&[u8]> {
    if message.len() > DIGEST && message[0] == 0 { Some(&message[1..1 + DIGEST]) } else { None }
}

/// The most bytes of a message, where `finalization` bounds an encoded finalization.
pub fn max_size<P: PublicKey>(params: &Params, finalization: usize) -> usize {
    let turn = HEADER + max_list_size(params) + max_members_size::<P>(params) + 16 + finalization;
    let turn = turn + Block::<P>::max_encode_size(params);
    1 + turn.max(DIGEST + max_change_size::<P>(params))
}

impl<P: PublicKey> Write for Message<P> {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Message::Item(scope, item) => {
                0u8.write(buf);
                scope.write(buf);
                item.write(buf);
            }
            Message::Attest(Attestation { height, digest, index, signature }) => {
                1u8.write(buf);
                height.write(buf);
                digest.write(buf);
                index.write(buf);
                signature.write(buf);
            }
            Message::Want(above, finalization) => {
                2u8.write(buf);
                above.write(buf);
                finalization.write(buf);
            }
            Message::Turn(turn, finalization, block) => {
                3u8.write(buf);
                turn.write(buf);
                finalization.write(buf);
                block.write(buf);
            }
            Message::Nothing(above) => {
                4u8.write(buf);
                above.write(buf);
            }
        }
    }
}

impl<P: PublicKey> EncodeSize for Message<P> {
    fn encode_size(&self) -> usize {
        1 + match self {
            Message::Item(_, item) => DIGEST + item.encode_size(),
            Message::Attest(_) => 8 + DIGEST + 4 + SIGNATURE,
            Message::Want(..) => 9,
            Message::Turn(turn, finalization, block) => {
                turn.encode_size() + finalization.encode_size() + block.encode_size()
            }
            Message::Nothing(_) => 8,
        }
    }
}

impl<P: PublicKey> Read for Message<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        Ok(match u8::read(buf)? {
            0 => Message::Item(Digest::read(buf)?, Item::read_cfg(buf, params)?),
            1 => Message::Attest(Attestation {
                height: u64::read(buf)?,
                digest: Digest::read(buf)?,
                index: u32::read(buf)?,
                signature: Signature::read(buf)?,
            }),
            2 => Message::Want(u64::read(buf)?, bool::read(buf)?),
            // The network has bounded the whole message already.
            3 => Message::Turn(
                Turn::read_cfg(buf, params)?,
                Bytes::read_cfg(buf, &(..).into())?,
                Bytes::read_cfg(buf, &(..).into())?,
            ),
            4 => Message::Nothing(u64::read(buf)?),
            tag => return Err(Error::InvalidEnum(tag)),
        })
    }
}
