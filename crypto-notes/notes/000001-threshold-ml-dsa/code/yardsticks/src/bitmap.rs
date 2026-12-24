//! The set of signers at the head of a certificate: one bit for each of N parties.

use crate::Error;

pub(crate) fn bytes(parties: usize) -> usize {
    parties.div_ceil(8)
}

/// Encodes identifiers, which count from 1 and must ascend.
pub(crate) fn encode(ids: impl Iterator<Item = u16>, parties: usize) -> Result<Vec<u8>, Error> {
    let mut bitmap = vec![0u8; bytes(parties)];
    let mut last = 0;
    for id in ids.map(usize::from) {
        if id <= last || id > parties {
            return Err(Error::Malformed);
        }
        last = id;
        bitmap[(id - 1) / 8] |= 1 << ((id - 1) % 8);
    }
    Ok(bitmap)
}

/// Splits a certificate into the positions of its signers (from 0) and the rest. It refuses a
/// bit past the last party and a set smaller than the threshold.
pub(crate) fn decode(
    certificate: &[u8],
    threshold: usize,
    parties: usize,
) -> Result<(Vec<usize>, &[u8]), Error> {
    if certificate.len() < bytes(parties) {
        return Err(Error::Malformed);
    }
    let (bitmap, rest) = certificate.split_at(bytes(parties));
    let signers: Vec<usize> = (0..8 * bitmap.len()).filter(|i| bitmap[i / 8] >> (i % 8) & 1 == 1).collect();
    if signers.last().is_some_and(|last| *last >= parties) {
        return Err(Error::Malformed);
    }
    if threshold == 0 || signers.len() < threshold {
        return Err(Error::Threshold);
    }
    Ok((signers, rest))
}
