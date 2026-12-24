//! The prefix of a system's key (outer proof, section 6).

use crate::Error;
use crate::table::terms::PlacedPrefix;
use crate::table::terms::Prefix;
use alloc::vec::Vec;

/// Reads a prefix. Each count is tested against the words left before it is used.
pub(crate) fn place_prefix(w: &[u64], label: u64) -> Result<PlacedPrefix, Error> {
    let bad = Error::Encoding;
    if w.len() < 7 || w[0] != label {
        return Err(bad);
    }
    let (ed, hw, mu_max, m_max, lty, nk) = (w[1], w[2], w[3], w[4], w[5], w[6]);
    if lty > 16 || nk > 256 {
        return Err(bad);
    }
    let (kinds, at) = read_kinds(w, nk)?;
    let (codes, at) = read_codes(w, at, lty)?;
    if at != w.len() {
        return Err(bad);
    }
    Ok(Prefix { ed, hw, mu_max, m_max, lty, kinds, codes })
}

/// The places of nk runs of parameter words from word 7 on, and the place of the next word.
fn read_kinds(w: &[u64], nk: u64) -> Result<(Vec<(usize, usize)>, usize), Error> {
    let mut at = 7usize;
    let mut kinds = Vec::with_capacity(nk as usize);
    for _ in 0..nk {
        if at >= w.len() || w[at] > (w.len() - at - 1) as u64 {
            return Err(Error::Encoding);
        }
        let end = at + 1 + w[at] as usize;
        kinds.push((at + 1, end));
        at = end;
    }
    Ok((kinds, at))
}

/// The kind and layout of each table, and the place of the next word.
type Codes = (Vec<(u64, [u64; 8])>, usize);
/// The kind and the eight layout words of each table.
fn read_codes(w: &[u64], mut at: usize, lty: u64) -> Result<Codes, Error> {
    let per = 9;
    let mut codes = Vec::with_capacity(1 << lty);
    for _ in 0..1u64 << lty {
        if per > w.len() - at {
            return Err(Error::Encoding);
        }
        let c = &w[at..at + per];
        codes.push((c[0], [c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8]]));
        at += per;
    }
    Ok((codes, at))
}

/// A copy of each run of parameter words.
pub(crate) fn kind_words(w: &[u64], places: &[(usize, usize)]) -> Vec<Vec<u64>> {
    let mut kinds = Vec::with_capacity(places.len());
    for i in 0..places.len() {
        let (from, to) = places[i];
        kinds.push(w[from..to].to_vec())
    }
    kinds
}
