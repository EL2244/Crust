//! What a signer inputs to the MPC, and what it keeps.

use crate::key::label;
use crate::sharing::Sharing;
use crate::{KeyShare, MALFORMED, PartySet, Rule, SecretBytes, Sid, Sources, Store, array};
use mqom::hash::Prefix;
use mqom::{HIDDEN, Params};
use std::ops::Range;
use tf_core::{Gf128, ct, shake::tagged_hash};
use tf_net::{Error, Result};

const DAMAGED: Error = Error::Refused("the presignature is damaged or comes from another version");
const FOREIGN: Error = Error::Refused("the store belongs to another key share");

/// The number of elements in the hidden value.
pub(crate) const A: usize = 2 * HIDDEN;

/// A signer's input starts with its MAC key: multipliers for the hidden value and the digest, and the constant `beta`.
pub(crate) const MAC_KEY: usize = A + 3;

/// The rows of a signer's input that pad its share of the ticket.
pub(crate) fn ticket_pads(sharing: Sharing) -> Range<usize> {
    MAC_KEY..MAC_KEY + A + 3 * sharing.holders.len()
}

/// The rows that pad its share of the table, which are the last.
pub(crate) fn table_pads(sharing: Sharing, params: &Params) -> Range<usize> {
    ticket_pads(sharing).end..ticket_pads(sharing).end + params.table_rows()
}

/// A signer's only secret for one presignature.
pub(crate) struct Seed(pub [u8; 32]);

impl Seed {
    /// The given rows of the signer's input. One hash gives eight consecutive rows.
    pub fn expand(&self, key: &KeyShare, sid: &Sid, rows: Range<usize>) -> Vec<Gf128> {
        let mut input = [0; 101];
        input[4..36].copy_from_slice(&self.0);
        input[36..68].copy_from_slice(&label(key.public_key()));
        input[68..100].copy_from_slice(sid);
        input[100] = key.me();
        let (first, mut out, mut block) = (rows.start, Vec::with_capacity(rows.end - rows.start), [0; 128]);
        for row in rows {
            if row == first || row % 8 == 0 {
                input[..4].copy_from_slice(&((row / 8) as u32).to_le_bytes());
                tagged_hash("tmqom seed PRF", &[&input]).fill(&mut block);
            }
            out.push(Gf128::from_bytes(array(&block, 16 * (row % 8))));
        }
        ct::wipe(&mut input);
        out
    }
}

impl Drop for Seed {
    fn drop(&mut self) {
        ct::wipe(&mut self.0);
    }
}

/// What a signer stores for one presignature.
pub(crate) struct Record {
    pub sharing: Sharing,
    pub rule: Rule,
    pub seed: Seed,
    pub prefix: Prefix,
}

/// The length of a record without its checksum.
const BODY: usize = 4 + 1 + 32 + Prefix::BYTES;

impl Record {
    /// Round 2 can be repeated, so it must always give the same answer. Other sources or an altered
    /// prefix could lead to another, and a second opening of the trees reveals the key.
    fn checksum(sources: &Sources, sid: &Sid, body: &[u8]) -> [u8; 16] {
        tagged_hash("tmqom record", &[sources[0], sources[1], sid, body]).bytes()
    }

    pub fn to_bytes(&self, sources: &Sources, sid: &Sid) -> SecretBytes {
        let mut bytes = Vec::with_capacity(BODY + 16);
        bytes.extend_from_slice(&self.sharing.holders.to_bytes());
        bytes.push(self.rule as u8);
        bytes.extend_from_slice(&self.seed.0);
        bytes.extend_from_slice(&self.prefix.to_bytes());
        let checksum = Self::checksum(sources, sid, &bytes);
        bytes.extend_from_slice(&checksum);
        SecretBytes::from(bytes)
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    fn from_bytes(key: &KeyShare, sources: &Sources, sid: &Sid, bytes: &[u8]) -> Result<Self> {
        if bytes.len() < 16 {
            return Err(MALFORMED);
        }
        let (body, checksum) = bytes.split_at(bytes.len() - 16);
        if !ct::eq(checksum, &Self::checksum(sources, sid, body)) {
            return Err(DAMAGED);
        }
        if body.len() != BODY {
            return Err(MALFORMED);
        }
        let holders = PartySet::from_bytes(array(body, 0));
        if !key.holds(holders) || holders.len() < key.threshold() {
            return Err(MALFORMED);
        }
        Ok(Self {
            sharing: Sharing { holders, threshold: key.threshold() },
            rule: Rule::from_byte(body[4])?,
            seed: Seed(array(body, 5)),
            prefix: Prefix::from_bytes(key.public_key().set(), &array(body, 37)),
        })
    }

    pub fn load<S: Store + ?Sized>(key: &KeyShare, store: &S, sources: &Sources, sid: Sid) -> Result<Self> {
        check_store(store, key)?;
        Self::from_bytes(key, sources, &sid, &store.read(sid)?)
    }
}

/// Fails unless `store` belongs to `key` and is usable.
pub(crate) fn check_store<S: Store + ?Sized>(store: &S, key: &KeyShare) -> Result<()> {
    if store.owner()? != key.fingerprint() {
        return Err(FOREIGN);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_seed_is_wiped() {
        let mut seed = std::mem::ManuallyDrop::new(Seed([1; 32]));
        // SAFETY: the value is dropped once and owns nothing, so its field stays valid.
        unsafe { std::mem::ManuallyDrop::drop(&mut seed) };
        assert_eq!(seed.0, [0; 32]);
    }
}
