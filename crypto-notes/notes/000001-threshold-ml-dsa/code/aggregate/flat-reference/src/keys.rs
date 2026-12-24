//! Hold (flat 3), and what a verifier keeps of a key (flat 2).
use crate::hash::{KEYS, NAME, NO_KEY, Output, counted, matrix_stream};
use crate::mldsa::{KEY_BYTES, Poly, h, matrix_entry, ntt, t1};
use crate::prime::{P, Q};
use crate::{Checked, Refusal, field, words_of};

/// The ring pair (a, b) of a key for the digest.
pub type Matrix = [Vec<u64>; 2];

/// The matrix at an address, or none if it is short.
pub fn matrix(address: &[u8]) -> Option<Matrix> {
    let stream = matrix_stream(address, 5474);
    let draws = stream.chunks(2).flat_map(|two| [0, 41, 82].map(|at| field(two, at, 41) as u64));
    let kept: Vec<u64> = draws.filter(|&d| d < P).collect();
    Some([kept.get(..4096)?.to_vec(), kept.get(4096..8192)?.to_vec()])
}

/// What a verifier keeps of one key.
pub struct Key {
    /// tr, whose first 8 bytes are the address.
    pub tr: [u8; 64],
    /// Row 5 k + m is Ahat[k][m], and row 30 + k is -NTT(2^13 t1[k]).
    pub rows: Vec<Poly>,
    /// The matrix, unless it is short.
    pub matrix: Option<Matrix>,
}

impl Key {
    /// Expands a key of 1,952 bytes.
    pub fn expand(key: &[u8]) -> Checked<Key> {
        let mut rows = Vec::new();
        for i in 0..30 {
            rows.push(matrix_entry(&key[..32], i / 5, i % 5, 1024).ok_or(Refusal::Unsupported)?);
        }
        for k in 0..6 {
            rows.push(ntt(t1(key, k).map(|x| (x << 13) % Q)).map(|x| (Q - x) % Q));
        }
        let tr: [u8; 64] = h(&[key]);
        Ok(Key { tr, rows, matrix: matrix(&tr[..8]) })
    }
    /// The address.
    pub fn address(&self) -> &[u8] {
        &self.tr[..8]
    }
}

/// The refusals on lengths and counts that Hold and Derive share.
pub fn check_list(keys: &[&[u8]], most: usize) -> Checked<()> {
    if let Some(i) = keys.iter().position(|k| k.len() != KEY_BYTES) {
        return Err(Refusal::KeyLength(i));
    }
    if keys.is_empty() || keys.len() > most { Err(Refusal::Unsupported) } else { Ok(()) }
}

/// The name of a list, on tr of each key.
pub fn name(trs: &[[u8; 64]]) -> Output {
    counted(NAME, &NO_KEY, &words_of(trs.as_flattened()))
}

/// What Hold keeps.
pub struct Held {
    /// The digest of the keys, under the name of the list.
    pub kd: Output,
    /// The keys in index order.
    pub keys: Vec<Key>,
}

/// Hold(keys). The test on the tables is made by [Tables::load](crate::tables::Tables::load).
pub fn hold(keys: &[&[u8]]) -> Checked<Held> {
    check_list(keys, 1024)?;
    let expanded: Vec<Key> = keys.iter().map(|k| Key::expand(k)).collect::<Checked<_>>()?;
    let trs: Vec<[u8; 64]> = expanded.iter().map(|k| k.tr).collect();
    Ok(Held { kd: counted(KEYS, &name(&trs), &words_of(&keys.concat())), keys: expanded })
}
