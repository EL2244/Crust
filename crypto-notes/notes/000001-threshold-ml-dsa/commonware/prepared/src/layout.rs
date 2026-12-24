//! Where the votes lie in a certificate, for the relay that announces lists.

use crate::{fields::Field, parts};
use chain_core::SIGNATURE;
use chain_relay::{Layout, Lists, layout::Shape};
use commonware_codec::FixedSize;
use std::borrow::Cow;

/// Seed and tail travel in the announcement. Fields and signatures are rebuilt from votes, so a part
/// is all of a vote but its view.
#[derive(Clone, Copy, Debug)]
pub struct Announced(Lists);

impl Announced {
    /// The layout for fields with room for `H` helpers.
    pub const fn of<const H: usize>() -> Self {
        Self(Lists { offset: 8, part: Field::<H>::SIZE - 8 + SIGNATURE, ..Lists::ML_DSA_65 })
    }

    /// The bytes of a part. A full answer of the relay holds one for each signer, more than the certificate.
    pub const fn part_len(&self) -> usize {
        self.0.part
    }

    fn lists(&self, n: usize, bytes: &[u8]) -> Option<Lists> {
        Some(Lists { before: parts::before(n, bytes)?, ..self.0 })
    }
}

impl Layout for Announced {
    /// A long field begins with a set of f + 1 helpers. If other bytes of the keys look like one, which a
    /// cheater can arrange, the certificate travels whole. So does one whose fields are not those of the
    /// list's signers.
    fn arrange<'a>(&self, n: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        parts::arrange(self.0.part, n, body).map(Cow::Owned)
    }

    fn restore<'a>(&self, n: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        parts::restore(self.0.part, n, arranged).map(Cow::Owned)
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        self.lists(n, body)?.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        self.lists(n, frame)?.shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        self.0.part(signature)
    }
}
