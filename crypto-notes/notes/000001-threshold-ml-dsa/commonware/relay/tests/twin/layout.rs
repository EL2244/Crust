//! Where the signatures lie in an encoded certificate.
//!
//! The relay never checks a signature. It only cuts a certificate's body (all that follows the subject)
//! into a small *frame* and the *parts* that repeat the signers' votes, and puts them together again.

use crate::wire::read_bits;
use std::borrow::Cow;

/// A signer index that no vote bears.
pub const NOBODY: u32 = u32::MAX;

/// How a body is rebuilt: `frame[..head]`, then the parts in order, then the last `tail` bytes of the frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The signer of each part.
    pub signers: Vec<u32>,
    /// The length of each part.
    pub part: usize,
    pub head: usize,
    pub tail: usize,
}

/// A certificate scheme's encoding, as far as the relay needs it. `n` is the size of the committee.
pub trait Layout: Clone + Send + 'static {
    /// The body in the order of frame and parts, where the engine's order is another. The other calls
    /// read this form.
    fn arrange<'a>(&self, _n: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        Some(Cow::Borrowed(body))
    }

    /// The inverse of `arrange`.
    fn restore<'a>(&self, _n: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        Some(Cow::Borrowed(arranged))
    }

    /// The frame of a certificate's body, or `None` if the certificate should travel whole.
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>>;

    /// Reads a frame from a peer. It must bound the frame's length and the length of the body.
    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape>;

    /// The bytes of a vote's signature that a certificate repeats. It must bound the signature's length.
    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]>;
}

/// Certificates that list their signers' signatures:
/// `before` bytes, the size of the committee, a bitmap of signers, an optional count, the parts, and
/// `after` bytes.
#[derive(Clone, Copy, Debug)]
pub struct Lists {
    /// Bytes ahead of the committee's size, such as a side half of fixed length.
    pub before: usize,
    /// The width of that size, a big-endian integer of 1 to 8 bytes.
    pub width: usize,
    /// Bytes behind the last part.
    pub after: usize,
    /// The length of one part.
    pub part: usize,
    /// Where the part begins in a vote's signature.
    pub offset: usize,
}

/// The longest count that may stand between bitmap and parts.
const COUNT: usize = 5;
/// The most bytes that may follow the part in a vote's signature.
const REST: usize = 256;

impl Lists {
    /// A list of ML-DSA-65 signatures as `chain-scheme` encodes it.
    pub const ML_DSA_65: Self = Self { before: 0, width: 2, after: 0, part: 3309, offset: 0 };

    /// Commonware's own list of Ed25519 signatures.
    pub const ED25519: Self = Self { before: 0, width: 8, after: 0, part: 64, offset: 0 };

    /// The signers in the bitmap, a quorum or more, and the position after it.
    fn signers(&self, n: usize, bytes: &[u8]) -> Option<(Vec<u32>, usize)> {
        let bits_at = self.before + self.width;
        if *bytes.get(self.before..bits_at)? != (n as u64).to_be_bytes()[8 - self.width..] {
            return None;
        }
        let bits = read_bits(&bytes[bits_at..], n)?;
        let signers: Vec<u32> = (0..n as u32).filter(|i| bits[*i as usize]).collect();
        (signers.len() >= n - (n - 1) / 3).then_some((signers, bits_at + n.div_ceil(8)))
    }
}

impl Layout for Lists {
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        let (signers, _) = self.signers(n, body)?;
        let tail_at = body.len().checked_sub(self.after)?;
        let head = tail_at.checked_sub(signers.len() * self.part)?;
        Some([&body[..head], &body[tail_at..]].concat())
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        let (signers, end) = self.signers(n, frame)?;
        let head = frame.len().checked_sub(self.after)?;
        let fits = end <= head && head <= end + COUNT;
        fits.then_some(Shape { signers, part: self.part, head, tail: self.after })
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        let end = self.offset + self.part;
        signature.get(self.offset..end).filter(|_| signature.len() <= end + REST)
    }
}

/// Any certificate of at most `max` bytes, as one part that no vote holds: each pull moves it whole.
#[derive(Clone, Copy, Debug)]
pub struct Whole {
    pub max: usize,
}

impl Layout for Whole {
    fn frame(&self, _: usize, body: &[u8]) -> Option<Vec<u8>> {
        Some(u32::try_from(body.len()).ok()?.to_be_bytes().to_vec())
    }

    fn shape(&self, _: usize, frame: &[u8]) -> Option<Shape> {
        let part = u32::from_be_bytes(frame.try_into().ok()?) as usize;
        (part <= self.max).then(|| Shape { signers: vec![NOBODY], part, head: 0, tail: 0 })
    }

    fn part<'a>(&self, _: &'a [u8]) -> Option<&'a [u8]> {
        None
    }
}
