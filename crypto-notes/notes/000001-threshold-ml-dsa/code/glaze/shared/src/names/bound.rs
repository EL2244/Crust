//! The names and hashes that the bound form adds or changes.
use super::CELL_BYTES;
use super::CELLS;
use super::SD;
use crate::Abort;
use crate::engine::Layout;
use crate::hash;
use crate::hash::Digest;
use crate::hash::number;
use crate::params;
use crate::params::Derived;
use crate::relation;
use crate::tree;
use crate::wire;
use mldsa::keccak::Stream;

/// cm and the pad of the cells of a block, on an input that also holds tr.
pub fn commit(
    pid: &Digest,
    tr: &Digest,
    b: usize,
    party: usize,
    sd: &[u8; SD],
    attempts: usize,
) -> (Digest, Vec<u32>) {
    let mut name = super::input(pid, &[b, party]);
    name.extend_from_slice(tr);
    super::commit(&name, sd, attempts)
}

/// The summed cells of each attempt of a block, once each sd has opened its cm. parties lists the active ones.
pub fn open(
    pid: &Digest,
    tr: &Digest,
    b: usize,
    parties: &[usize],
    cms: &[u8],
    padded: &[u8],
    sds: &[[u8; SD]],
) -> Result<Vec<[u16; 256]>, Abort> {
    let attempts = padded.len() / CELL_BYTES;
    let mut cells = wire::unpack(padded, 10, attempts * CELLS)?;
    for a in 0..parties.len() {
        let (cm, pad) = commit(pid, tr, b, parties[a], &sds[a], attempts);
        if cm[..] != cms[64 * a..64 * a + 64] {
            return Err(Abort::Test);
        }
        for x in 0..cells.len() {
            cells[x] = cells[x].wrapping_sub(pad[x]) & 1023;
        }
    }
    let mut out = vec![[0u16; 256]; cells.len() / 256];
    for x in 0..cells.len() {
        out[x / 256][x % 256] = cells[x] as u16;
    }
    Ok(out)
}

/// The sizes of the entries of a proof, with late binding or without, and the count of those in the leaf.
pub fn sizes(late: bool) -> (Vec<u8>, usize) {
    if late {
        (relation::late::SIZES.to_vec(), relation::late::LEAF)
    } else {
        (params::SIZES.to_vec(), params::LEAF)
    }
}

/// Bytes of a proof: salt, path, masked entries and folding.
pub fn proof_len(d: &Derived, layout: Layout, late: bool) -> usize {
    32 + 64 * tree::depth(layout.attempts) + wire::masked_len(&sizes(late).0, d.extra) + 32 * params::FOLD
}

/// The stream that seals the proof of a party on attempt k, from its score as sent, its verdict (255 for a proof, 0 for
/// zeros) and the passes toward it in the order of places.
pub fn seal(ct: &Digest, k: usize, party: usize, sent: &[u8], good: u8, passes: &[u8]) -> Stream {
    hash::xof("pingo/seal", &[ct, &number(k), &number(party), sent, &[good], passes])
}
