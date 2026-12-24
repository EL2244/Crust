//! Votes and certificates in both forms.

use bytes::{BufMut, Bytes};
use chain_core::{SIGNATURE, committee::faults};
use chain_scheme::List;
use commonware_codec::{Buf, EncodeSize, Error, FixedSize, Read, ReadExt, Write};
use core::fmt::{Debug, Formatter, Result as FmtResult};
use freshet::FINAL_LEN;

/// The form of a vote that is one signature, and of a certificate that is a list.
pub const PLAIN: u8 = 0;
/// The form of a notarize vote with a row, and of a notarization with its opened polynomial.
pub const SALTED: u8 = 1;
/// The form of a finalize vote with a row and a share, and of a finalization that is one signature.
pub const SIGNED: u8 = 2;

/// The bytes of each vote: those of a notarize vote among 128 validators.
pub const VOTE: usize = 1 + SIGNATURE + 48 + 26 * 43 + 10 * 128;

/// The bytes of the opened polynomial in a committee of `n`.
pub fn opened_size(n: usize) -> usize {
    26 * (faults(n) + 1)
}

/// A vote: its form, its content, and zeros up to the one size that the engine asks for. The zeros are not kept.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Vote(Bytes);

/// The number of zeros at the end, up to most.
pub(crate) fn zeros(bytes: &[u8], most: usize) -> usize {
    let mut count = 0;
    while count < most && count < bytes.len() && bytes[bytes.len() - 1 - count] == 0 {
        count += 1;
    }
    count
}

impl Vote {
    /// The vote of this form. The parts must fit the size.
    pub fn new(form: u8, parts: &[&[u8]]) -> Self {
        Self::of(form, &parts.concat(), &[])
    }

    /// The same for two parts.
    pub(crate) fn of(form: u8, first: &[u8], second: &[u8]) -> Self {
        let mut bytes = Vec::new();
        bytes.push(form);
        bytes.extend_from_slice(first);
        bytes.extend_from_slice(second);
        assert!(bytes.len() <= VOTE, "the vote fits");
        Self::trimmed(&bytes)
    }

    pub(crate) fn trimmed(bytes: &[u8]) -> Self {
        Self(Bytes::copy_from_slice(&bytes[..bytes.len() - zeros(bytes, bytes.len())]))
    }

    /// The form.
    pub fn form(&self) -> u8 {
        if self.0.is_empty() { PLAIN } else { self.0[0] }
    }

    /// The content, if only zeros follow its `len` bytes.
    pub fn content(&self, len: usize) -> Option<Vec<u8>> {
        let mut content = if self.0.is_empty() { Vec::new() } else { self.0[1..].to_vec() };
        if content.len() > len {
            return None;
        }
        content.resize(len, 0);
        Some(content)
    }
}

impl Debug for Vote {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Vote(form {}, {} bytes)", self.form(), self.0.len())
    }
}

impl FixedSize for Vote {
    const SIZE: usize = VOTE;
}

impl Write for Vote {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
        buf.put_bytes(0, Self::SIZE - self.0.len());
    }
}

impl Read for Vote {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self::trimmed(&<[u8; Self::SIZE]>::read(buf)?))
    }
}

/// A certificate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Certificate {
    /// A quorum of plain votes.
    List(List),
    /// A quorum of signatures on checks, and the polynomial that fits them. Zeros fill the polynomial to the size of
    /// a signature, so that the relay treats it as one more part and does not announce it.
    Salted(List, Bytes),
    /// A salt and one signature.
    Signed(Bytes),
}

impl Certificate {
    /// The largest encoding over at most `members` members.
    pub fn max_size(members: u32) -> usize {
        1 + List::max_size(members) + SIGNATURE
    }

    /// The encoding, as one vector.
    pub(crate) fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Self::List(list) => {
                out.push(PLAIN);
                out.extend_from_slice(list.bytes());
            }
            Self::Salted(list, opened) => {
                out.push(SALTED);
                out.extend_from_slice(list.bytes());
                out.extend_from_slice(opened);
                out.resize(out.len() + (SIGNATURE - opened.len()), 0);
            }
            Self::Signed(bytes) => {
                out.push(SIGNED);
                out.extend_from_slice(bytes);
            }
        }
        out
    }
}

/// The bytes of the polynomial among n members, if only zeros follow it in a part of the size of a signature.
fn unpadded(n: usize, padded: &[u8]) -> Option<usize> {
    let size = opened_size(n);
    if size > SIGNATURE || zeros(padded, SIGNATURE - size) < SIGNATURE - size { None } else { Some(size) }
}

impl Write for Certificate {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::List(list) => {
                PLAIN.write(buf);
                list.write(buf);
            }
            Self::Salted(list, opened) => {
                SALTED.write(buf);
                list.write(buf);
                buf.put_slice(opened);
                buf.put_bytes(0, SIGNATURE - opened.len());
            }
            Self::Signed(bytes) => {
                SIGNED.write(buf);
                buf.put_slice(bytes);
            }
        }
    }
}

impl EncodeSize for Certificate {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::List(list) => list.encode_size(),
            Self::Salted(list, _) => list.encode_size() + SIGNATURE,
            Self::Signed(bytes) => bytes.len(),
        }
    }
}

fn take(buf: &mut impl Buf, len: usize) -> Result<Bytes, Error> {
    if buf.remaining() < len {
        return Err(Error::EndOfBuffer);
    }
    let mut bytes = vec![0; len];
    buf.copy_to_slice(&mut bytes);
    Ok(bytes.into())
}

impl Read for Certificate {
    /// The most members that a list may state.
    type Cfg = usize;

    fn read_cfg(buf: &mut impl Buf, most: &usize) -> Result<Self, Error> {
        match u8::read(buf)? {
            PLAIN => Ok(Self::List(List::read_cfg(buf, most)?)),
            SALTED => {
                let list = List::read_cfg(buf, most)?;
                let padded = take(buf, SIGNATURE)?;
                let size =
                    unpadded(list.members(), &padded).ok_or(Error::Invalid("Certificate", "padding"))?;
                Ok(Self::Salted(list, padded.slice(..size)))
            }
            SIGNED => Ok(Self::Signed(take(buf, FINAL_LEN)?)),
            form => Err(Error::InvalidEnum(form)),
        }
    }
}
