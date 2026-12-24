//! Blocks and their encoding.

use crate::body::{self, GENESIS_PAYLOAD};
use crate::rules::{Change, Item, Members, Params, changes};
use bytes::{BufMut, Bytes};
use chain_core::committee::quorum;
use chain_core::header::{Header, is_last};
use chain_core::label::{self, LABEL, Label};
use chain_core::{DIGEST, Digest, KEY, NONE, SIGNATURE, list};
use chain_scheme::{Digest48, Signature, VoteKey};
use commonware_codec::{Buf, Encode, EncodeSize, Error, Read, ReadExt, Write};
use commonware_consensus::{Block as ConsensusBlock, BoundedBlock, Heightable, types::Height};
use commonware_cryptography::{Digestible, PublicKey};
use commonware_utils::ordered::Map;

/// Room for the length prefixes and tags around one list of values.
const SLACK: usize = 16;

/// The most bytes of an encoded committee.
pub(crate) fn max_members_size<P: PublicKey>(params: &Params) -> usize {
    SLACK + params.max_members * (P::SIZE + 1 + KEY)
}

/// The most bytes of a list of a quorum's signatures, with its length.
pub(crate) fn max_list_size(params: &Params) -> usize {
    SLACK + list::size(params.max_members, quorum(params.max_members))
}

/// Reads a committee.
pub(crate) fn read_members<P: PublicKey>(buf: &mut impl Buf, params: &Params) -> Result<Members<P>, Error> {
    Map::read_cfg(buf, &((..=params.max_members).into(), (), ()))
}

/// Reads a list as bytes. Its shape is tested where it is checked.
pub(crate) fn read_list(buf: &mut impl Buf, params: &Params) -> Result<Bytes, Error> {
    Bytes::read_cfg(buf, &(..=max_list_size(params)).into())
}

/// Reads the bytes that go with one vote key. The state keeps them, so they are a copy that holds no block.
pub(crate) fn read_extra(buf: &mut impl Buf, params: &Params) -> Result<Bytes, Error> {
    if buf.remaining() < params.extra {
        return Err(Error::EndOfBuffer);
    }
    let mut extra = vec![0; params.extra];
    buf.copy_to_slice(&mut extra);
    Ok(extra.into())
}

impl<P: PublicKey> Write for Change<P> {
    fn write(&self, buf: &mut impl BufMut) {
        self.sequence.write(buf);
        self.names.write(buf);
    }
}

impl<P: PublicKey> EncodeSize for Change<P> {
    fn encode_size(&self) -> usize {
        self.sequence.encode_size() + self.names.encode_size()
    }
}

impl<P: PublicKey> Read for Change<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        let sequence = u64::read(buf)?;
        Ok(Change { sequence, names: Map::read_cfg(buf, &((..=params.max_members).into(), (), ()))? })
    }
}

impl<P: PublicKey> Write for Item<P> {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Item::Post { index, key, extra, signature, own } => {
                0u8.write(buf);
                index.write(buf);
                key.write(buf);
                buf.put_slice(extra);
                signature.write(buf);
                own.iter().for_each(|own| own.write(buf));
            }
            Item::Ready { position, extra, signature } => {
                1u8.write(buf);
                position.write(buf);
                buf.put_slice(extra);
                signature.write(buf);
            }
            Item::Change { change, approvals } => {
                2u8.write(buf);
                change.write(buf);
                approvals.write(buf);
            }
        }
    }
}

impl<P: PublicKey> EncodeSize for Item<P> {
    fn encode_size(&self) -> usize {
        1 + match self {
            Item::Post { extra, own, .. } => 4 + KEY + extra.len() + (1 + own.iter().len()) * SIGNATURE,
            Item::Ready { extra, .. } => 4 + extra.len() + SIGNATURE,
            Item::Change { change, approvals } => change.encode_size() + approvals.encode_size(),
        }
    }
}

impl<P: PublicKey> Read for Item<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        Ok(match u8::read(buf)? {
            0 => Item::Post {
                index: u32::read(buf)?,
                key: VoteKey::read(buf)?,
                extra: read_extra(buf, params)?,
                signature: Signature::read(buf)?,
                own: if params.owned() { Some(Signature::read(buf)?) } else { None },
            },
            1 => Item::Ready {
                position: u32::read(buf)?,
                extra: read_extra(buf, params)?,
                signature: Signature::read(buf)?,
            },
            2 => Item::Change { change: Change::read_cfg(buf, params)?, approvals: read_list(buf, params)? },
            tag => return Err(Error::InvalidEnum(tag)),
        })
    }
}

/// The most bytes of an item that holds a change.
pub(crate) fn max_change_size<P: PublicKey>(params: &Params) -> usize {
    SLACK + max_members_size::<P>(params) + max_list_size(params)
}

/// A block. The header's fields `next` and `body` are computed from the rest and are not sent.
#[derive(Clone)]
pub struct Block<P: PublicKey> {
    header: Header,
    digest: Digest48,
    items: Vec<Item<P>>,
    named: Option<Members<P>>,
    extras: Vec<Bytes>,
    label: Option<Label>,
    payload: Bytes,
    rest: Digest,
}

impl<P: PublicKey> Block<P> {
    /// The block with these parts, if `named` is a committee of an allowed size or none.
    pub fn new(
        params: &Params,
        height: u64,
        parent: Digest,
        domain: Digest,
        items: Vec<Item<P>>,
        named: Option<Members<P>>,
        payload: Bytes,
    ) -> Option<Self> {
        Self::with_extras(params, height, parent, domain, items, (named, Vec::new()), payload)
    }

    /// The same, on a chain where bytes of a fixed length go with each named key.
    pub fn with_extras(
        params: &Params,
        height: u64,
        parent: Digest,
        domain: Digest,
        items: Vec<Item<P>>,
        (named, extras): (Option<Members<P>>, Vec<Bytes>),
        payload: Bytes,
    ) -> Option<Self> {
        let next = body::next(params, named.as_ref(), &extras)?;
        let rest = body::rest(&items.encode(), &named.encode(), &extras, &payload.encode());
        let header = Header { height, parent, domain, next, body: body::plain(&rest) };
        let digest = Digest48(header.digest());
        Some(Block { header, digest, items, named, extras, label: None, payload, rest })
    }

    /// The same block with a label, as genesis and turns have on a labelled chain.
    pub fn labelled(mut self, label: Label) -> Self {
        self.header.body = label::body(&label, &self.rest);
        Block { digest: Digest48(self.header.digest()), label: Some(label), ..self }
    }

    /// The first block. It names the first committee, and holds the numeric constants of the chain and a
    /// string that no other launch uses.
    pub fn genesis(params: &Params, members: Members<P>, launch: &[u8; 32]) -> Option<Self> {
        Self::genesis_with(params, members, Vec::new(), launch)
    }

    /// The same, with the bytes that go with each key. It gives none if bytes that must differ repeat, or
    /// addresses under `Params::addressed`.
    pub fn genesis_with(
        params: &Params,
        members: Members<P>,
        extras: Vec<Bytes>,
        launch: &[u8; 32],
    ) -> Option<Self> {
        let apart = body::apart(params, &extras) && body::spread(params, members.values());
        let payload = body::launch(params, launch).filter(|_| apart)?;
        Self::with_extras(params, 0, NONE, NONE, Vec::new(), (Some(members), extras), payload.into())
    }

    /// Whether this is a first block that holds these numbers and repeats no bytes that must differ, and no
    /// address under `Params::addressed`.
    pub fn starts(&self, params: &Params) -> bool {
        body::starts(params, self.header.height, &self.payload)
            && body::apart(params, &self.extras)
            && self.named.as_ref().is_none_or(|members| body::spread(params, members.values()))
    }

    /// The header.
    pub const fn header(&self) -> &Header {
        &self.header
    }

    /// The posts, ready marks and change.
    pub fn items(&self) -> &[Item<P>] {
        &self.items
    }

    /// The committee that the block names, on a turn and at genesis.
    pub const fn named(&self) -> Option<&Members<P>> {
        self.named.as_ref()
    }

    /// The bytes that go with the named keys.
    pub fn extras(&self) -> &[Bytes] {
        &self.extras
    }

    /// The label, with the digest of all else in the body.
    pub fn label(&self) -> Option<(Label, Digest)> {
        self.label.map(|label| (label, self.rest))
    }

    /// The application's bytes.
    pub const fn payload(&self) -> &Bytes {
        &self.payload
    }
}

impl<P: PublicKey> Write for Block<P> {
    fn write(&self, buf: &mut impl BufMut) {
        self.header.height.write(buf);
        self.header.parent.write(buf);
        self.header.domain.write(buf);
        self.items.write(buf);
        self.named.write(buf);
        self.extras.iter().for_each(|extra| buf.put_slice(extra));
        self.label.iter().for_each(|label| buf.put_slice(label));
        self.payload.write(buf);
    }
}

impl<P: PublicKey> EncodeSize for Block<P> {
    fn encode_size(&self) -> usize {
        let named = self.named.encode_size() + self.extras.iter().map(Bytes::len).sum::<usize>();
        let label = self.label.iter().len() * LABEL;
        8 + 2 * DIGEST + self.items.encode_size() + named + label + self.payload.encode_size()
    }
}

impl<P: PublicKey> Read for Block<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        let height = u64::read(buf)?;
        let parent = Digest::read(buf)?;
        let domain = Digest::read(buf)?;
        let room = if height == 0 { 0 } else { params.room(height) };
        let items = Vec::<Item<P>>::read_cfg(buf, &((..=room).into(), *params))?;
        if changes(&items) > 1 {
            return Err(Error::Invalid("Block", "two changes"));
        }
        let named = if bool::read(buf)? { Some(read_members(buf, params)?) } else { None };
        if named.is_some() && height > 0 && !is_last(params.length, height) {
            return Err(Error::Invalid("Block", "a committee inside an epoch"));
        }
        let count = body::count(params, named.as_ref());
        let extras = (0..count).map(|_| read_extra(buf, params)).collect::<Result<_, _>>()?;
        let label = if params.labelled && named.is_some() { Some(Label::read(buf)?) } else { None };
        let most = if height == 0 { GENESIS_PAYLOAD } else { params.max_payload };
        let payload = Bytes::read_cfg(buf, &(..=most).into())?;
        let block = Block::with_extras(params, height, parent, domain, items, (named, extras), payload)
            .ok_or(Error::Invalid("Block", "size of the committee"))?;
        Ok(label.into_iter().fold(block, Block::labelled))
    }
}

impl<P: PublicKey> BoundedBlock for Block<P> {
    fn max_encode_size(params: &Params) -> usize {
        let items =
            max_change_size::<P>(params) + params.max_items * (5 + KEY + params.extra + 2 * SIGNATURE);
        8 + 2 * DIGEST
            + 2 * SLACK
            + LABEL
            + items.max(max_members_size::<P>(params) + params.max_members * params.extra)
            + params.max_payload.max(GENESIS_PAYLOAD)
    }
}

impl<P: PublicKey> Digestible for Block<P> {
    type Digest = Digest48;

    fn digest(&self) -> Digest48 {
        self.digest
    }
}

impl<P: PublicKey> Heightable for Block<P> {
    fn height(&self) -> Height {
        Height::new(self.header.height)
    }
}

impl<P: PublicKey> ConsensusBlock for Block<P> {
    fn parent(&self) -> Digest48 {
        Digest48(self.header.parent)
    }
}

impl<P: PublicKey> core::fmt::Debug for Block<P> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Block({}, {})", self.header.height, self.digest)
    }
}
