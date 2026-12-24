//! Names, entries and digests that signers and the coordinator compute alike.
use crate::key::Record;
use crate::profile::Holders;
use moulin_core::pick::Pick;
use seed_engine::hash;
use seed_engine::hash::Digest;

/// The kinds of items.
pub const ATTEMPT: u8 = 0;
/// See ATTEMPT.
pub const KIT: u8 = 1;
/// See ATTEMPT.
pub const COIN: u8 = 2;
/// Bytes of a commitment w.
pub const COMMITMENT: usize = 2688;

/// The kinds of entries.
pub const LIST: u8 = 0;
/// The seeds of the coin.
pub const SEEDS: u8 = 1;
/// Mask.
pub const MASK: u8 = 2;
/// Open.
pub const OPEN: u8 = 3;
/// Answer.
pub const ANSWER: u8 = 4;
/// Respond.
pub const RESPOND: u8 = 5;
/// A showing.
pub const SHOW: u8 = 6;
/// The end of a list.
pub const CLOSE: u8 = 7;
/// An item or a batch is spent.
pub const SPEND: u8 = 8;

/// The name of an item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The name of its batch.
    pub rid: Digest,
    /// Its kind.
    pub kind: u8,
    /// Its index.
    pub index: usize,
}

impl Name {
    /// All 67 bytes.
    pub fn bytes(&self) -> [u8; 67] {
        let mut out = [0; 67];
        out[..64].copy_from_slice(&self.rid);
        (out[64], out[65], out[66]) = (self.kind, self.index as u8, (self.index >> 8) as u8);
        out
    }

    /// The first eight bytes of rid and the index.
    pub fn short(&self) -> [u8; 10] {
        let mut out = [0; 10];
        out[..8].copy_from_slice(&self.rid[..8]);
        (out[8], out[9]) = (self.index as u8, (self.index >> 8) as u8);
        out
    }
}

/// The digest of an attempt with the bytes of its commitment.
pub fn attempt(name: &Name, commitment: &[u8]) -> Digest {
    hash::digest("frazil-outside/attempt", &[&name.bytes(), commitment])
}

/// d_1.
pub fn list(
    record: &Record,
    (signers, mu): (Holders, &Digest),
    coin: (&Name, &[u8]),
    positions: &[(Digest, Name)],
) -> Digest {
    let mut all = Vec::with_capacity(1 + 131 * positions.len());
    all.push(positions.len() as u8);
    for i in 0..positions.len() {
        all.extend_from_slice(&positions[i].0);
        all.extend_from_slice(&positions[i].1.bytes());
    }
    let (set, name) = (signers.to_le_bytes(), coin.0.bytes());
    hash::digest("frazil-outside/list", &[&record.name, &set, mu, &name, coin.1, &all])
}

/// What the shift of each position reads of the coin: kid, its name and its seeds.
pub fn coin(record: &Record, name: &Name, seeds: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(131 + seeds.len());
    out.extend_from_slice(&record.kid);
    out.extend_from_slice(&name.bytes());
    out.extend_from_slice(seeds);
    out
}

/// The digest of Mask at a position.
pub fn masked(first: &Digest, position: usize, pick: &Pick) -> Digest {
    let offset = (pick.offset as u32).to_le_bytes();
    hash::digest("frazil-outside/mask", &[first, &[position as u8], &pick.ctilde, &offset])
}

/// The digest after a told value: vw from that of Mask, and vw' from vw.
pub fn told(step: u8, before: &Digest, value: &[u8]) -> Digest {
    hash::digest("frazil-outside/told", &[&[step], before, value])
}
