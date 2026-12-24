//! The keys of a list as the verifier holds them, read from each key's bytes once (moraine-flat.md, section 3, `Hold`).
//!
//! A check reads every signer's rows and matrix from memory, which sets its time. So both are packed in the
//! order in which kernels read them: three bytes a value modulo q and 41 bits a value modulo p. A key holds
//! rows 0 to 35 of moraine-flat.md, section 8, rows 30 to 35 without their minus sign, and tr for row 36.
#[cfg(not(feature = "gf192"))]
use crate::Refused;
use crate::matrix;
use crate::matrix::Matrix;
use crate::mldsa::K;
use crate::mldsa::KEY_BYTES;
use crate::mldsa::L;
use crate::mldsa::N;
use crate::mldsa::Poly;
#[cfg(not(feature = "gf192"))]
use crate::oracle::key_digest;
#[cfg(not(feature = "gf192"))]
use crate::oracle::list_name;
#[cfg(not(feature = "gf192"))]
use crate::run::Runner;
use crate::statement::put_words;
#[cfg(not(feature = "gf192"))]
use aggregate_hash::frame::KEY_DIGEST;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
#[cfg(not(feature = "vector"))]
pub(crate) use plain::expand;
#[cfg(feature = "vector")]
pub(crate) use quick::expand;

/// The most keys in a list that `Held` takes.
#[cfg(not(feature = "gf192"))]
pub const MAX_KEYS: usize = 1 << 10;

/// Bytes of a block of rows. For an even s, a block holds the places s + 32 l (l below 8) and then those of s + 1, in
/// each of the K rows of one column m. The blocks go by column, then by s.
pub(crate) const ROW_BLOCK: usize = K * 48;
/// Blocks of rows in a key: 16 for each of the L + 1 columns.
pub(crate) const ROW_BLOCKS: usize = (L + 1) * N / 16;
/// Bytes of a block of the matrix. Block s holds a and b at the places s + 512 l (l below 8): the low five bytes of a's
/// values, then those of b's, then one byte of top bits for a and one for b.
pub(crate) const MATRIX_BLOCK: usize = 82;
/// Blocks of the matrix in a key.
pub(crate) const MATRIX_BLOCKS: usize = matrix::DEGREE / 8;
const _: () = assert!(crate::fp::BITS == 41);
/// Spare bytes after the last block, since the kernels load 64 bytes at a time. A load passes a block's end by at most
/// 24 bytes.
const SPARE: usize = 64;
const _: () = assert!(SPARE >= 24);
/// Bytes that a held key takes: its rows, its matrix, their spare bytes and tr.
pub const HELD_BYTES: usize = ROW_BLOCK * ROW_BLOCKS + MATRIX_BLOCK * MATRIX_BLOCKS + 2 * SPARE + 64;
const _: () = assert!(HELD_BYTES == 69_824);

/// The rows of an index: the entries of A-hat, minus the transforms of 2^13 t1, and the transform of tr's nibbles.
pub const ROWS: usize = K * (L + 1) + 1;
/// The m and k of row c's weight phi_m X^k (moraine-flat-registered.md, section 3, steps 4 and 5).
pub const fn value_of_row(c: usize) -> (usize, usize) {
    if c < K * L {
        (c % L, c / L)
    } else if c < K * (L + 1) {
        (L, c - K * L)
    } else {
        (L + 1, 0)
    }
}

/// One held key.
pub struct Key {
    rows: Vec<u8>,
    matrix: Vec<u8>,
    /// The key's tr, 64 bytes.
    pub tr: [u8; 64],
}
/// The byte at which value i of row k in column m begins.
const fn row_at(k: usize, m: usize, i: usize) -> usize {
    (16 * m + i % 32 / 2) * ROW_BLOCK + 48 * k + 3 * (i % 2 * 8 + i / 32)
}
/// Writes entry (k, m), three bytes a value.
fn put_entry(rows: &mut [u8], k: usize, m: usize, p: &Poly) {
    for i in 0..N {
        let at = row_at(k, m, i);
        rows[at] = p[i] as u8;
        rows[at + 1] = (p[i] >> 8) as u8;
        rows[at + 2] = (p[i] >> 16) as u8
    }
}
/// Writes row k of A-hat, and then the transform of 2^13 t1`[k]`.
fn put_row(rows: &mut [u8], k: usize, a: &[Poly; L], t: &Poly) {
    for m in 0..L {
        put_entry(rows, k, m, &a[m])
    }
    put_entry(rows, k, L, t)
}
fn pack_rows(a: &[[Poly; L]; K], t: &[Poly; K]) -> Vec<u8> {
    let mut rows = vec![0; ROW_BLOCK * ROW_BLOCKS + SPARE];
    for k in 0..K {
        put_row(&mut rows, k, &a[k], &t[k])
    }
    rows
}
/// Writes the eight values of one half that a block holds.
fn put_half(bytes: &mut [u8], block: usize, half: usize, values: &[u64]) {
    let mut top = 0;
    for lane in 0..8 {
        let (x, at) = (values[block + MATRIX_BLOCKS * lane], MATRIX_BLOCK * block + 40 * half + 5 * lane);
        bytes[at] = x as u8;
        bytes[at + 1] = (x >> 8) as u8;
        bytes[at + 2] = (x >> 16) as u8;
        bytes[at + 3] = (x >> 24) as u8;
        bytes[at + 4] = (x >> 32) as u8;
        top |= (((x >> 40) % 2) as u8) << lane
    }
    bytes[MATRIX_BLOCK * block + 80 + half] = top
}
/// Packs a matrix into blocks. A short matrix packs to no bytes.
fn pack_matrix(matrix: &Option<Matrix>) -> Vec<u8> {
    let Some(s) = matrix else {
        return Vec::new();
    };
    let mut bytes = vec![0; MATRIX_BLOCK * MATRIX_BLOCKS + SPARE];
    for block in 0..MATRIX_BLOCKS {
        put_half(&mut bytes, block, 0, &s.a);
        put_half(&mut bytes, block, 1, &s.b)
    }
    bytes
}
impl Key {
    /// A key from its parts: A-hat, the transform of 2^13 t1, tr and the matrix, all with reduced values.
    fn pack(a: &[[Poly; L]; K], t: &[Poly; K], tr: [u8; 64], s: &Option<Matrix>) -> Self {
        Self { rows: pack_rows(a, t), matrix: pack_matrix(s), tr }
    }
    /// Entry (k, m) of A-hat for m below L, and the transform of 2^13 t1`[k]` for m = L.
    pub fn row(&self, k: usize, m: usize) -> Poly {
        core::array::from_fn(|i| self.value(k, m, i))
    }
    /// Value i of `row(k, m)`.
    pub fn value(&self, k: usize, m: usize, i: usize) -> u32 {
        let (b, at) = (&self.rows, row_at(k, m, i));
        u32::from_le_bytes([b[at], b[at + 1], b[at + 2], 0])
    }
    /// Value t of `matrix_half(half)`, for a matrix that is not short.
    pub fn matrix_value(&self, half: usize, t: usize) -> u64 {
        let (block, lane) = (t % MATRIX_BLOCKS, t / MATRIX_BLOCKS);
        let (b, at) = (&self.matrix, MATRIX_BLOCK * block + 40 * half + 5 * lane);
        let top = (b[MATRIX_BLOCK * block + 80 + half] >> lane) % 2;
        u64::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3], b[at + 4], top, 0, 0])
    }
    /// All rows: entry `[k][m]` is `row(k, m)`.
    pub fn rows(&self) -> Box<[[Poly; L + 1]; K]> {
        let mut all = Box::new([[[0; N]; L + 1]; K]);
        for (block, bytes) in self.rows.as_chunks::<ROW_BLOCK>().0.iter().enumerate() {
            for (row, bytes) in all.iter_mut().zip(bytes.as_chunks::<48>().0) {
                for (x, b) in bytes.as_chunks::<3>().0.iter().enumerate() {
                    row[block / 16][x % 8 * 32 + block % 16 * 2 + x / 8] =
                        u32::from_le_bytes([b[0], b[1], b[2], 0])
                }
            }
        }
        all
    }
    /// Whether the key's matrix is short. The forms with a digest refuse such a key at a set index.
    pub fn has_short_matrix(&self) -> bool {
        self.matrix.is_empty()
    }
    /// The matrix's a (half 0) or b (half 1), with no value if the matrix is short.
    pub fn matrix_half(&self, half: usize) -> Vec<u64> {
        let mut values = vec![0; if self.has_short_matrix() { 0 } else { matrix::DEGREE }];
        for (s, block) in self.matrix.as_chunks::<MATRIX_BLOCK>().0.iter().enumerate() {
            for (lane, b) in block[40 * half..][..40].as_chunks::<5>().0.iter().enumerate() {
                let top = block[80 + half] >> lane & 1;
                values[MATRIX_BLOCKS * lane + s] =
                    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], top, 0, 0])
            }
        }
        values
    }
    /// The packed blocks of rows, followed by SPARE bytes.
    #[cfg(all(feature = "vector", not(feature = "gf192")))]
    pub(crate) fn packed_rows(&self) -> &[u8] {
        &self.rows
    }
    /// The packed blocks of the matrix, followed by SPARE bytes, or no bytes if the matrix is short.
    #[cfg(all(feature = "vector", not(feature = "gf192")))]
    pub(crate) fn packed_matrix(&self) -> &[u8] {
        &self.matrix
    }
    /// The key's address, from which its matrix is drawn.
    pub fn address(&self) -> u64 {
        address(&self.tr)
    }
}
/// The address: the first eight bytes of tr, read as a little-endian word.
fn address(tr: &[u8; 64]) -> u64 {
    u64::from_le_bytes([tr[0], tr[1], tr[2], tr[3], tr[4], tr[5], tr[6], tr[7]])
}

/// The least index of a key with another length than KEY_BYTES.
pub(crate) fn wrong_length(list: &[impl AsRef<[u8]>]) -> Option<usize> {
    for i in 0..list.len() {
        if list[i].as_ref().len() != KEY_BYTES {
            return Some(i);
        }
    }
    None
}
/// A copy of keys that all have KEY_BYTES bytes.
pub(crate) fn copied(list: &[impl AsRef<[u8]>]) -> Vec<[u8; KEY_BYTES]> {
    let mut out = Vec::new();
    for i in 0..list.len() {
        let mut key = [0; KEY_BYTES];
        key.copy_from_slice(list[i].as_ref());
        out.push(key)
    }
    out
}
/// The words of each key's tr, in index order.
pub(crate) fn hashes(keys: &[Box<Key>]) -> Vec<u64> {
    let mut words = Vec::new();
    for i in 0..keys.len() {
        put_words(&mut words, &keys[i].tr)
    }
    words
}
/// The keys of a list in index order, with kd, the digest of their bytes under the list's name.
#[cfg(not(feature = "gf192"))]
pub struct Held {
    #[expect(clippy::vec_box, reason = "keys are made in boxes, and callers hold references to them")]
    keys: Vec<Box<Key>>,
    digest: [u64; KEY_DIGEST],
}
#[cfg(not(feature = "gf192"))]
impl Held {
    /// Takes a list of 1 to MAX_KEYS keys, and refuses Unsupported otherwise or if ExpandA passes its bound on draws.
    /// It also refuses Unsupported if `tables_hold` fails.
    /// A key may repeat or have a short matrix. The forms with a digest refuse those at set indices, and the form
    /// with no digest takes them.
    ///
    /// Each key takes HELD_BYTES, so MAX_KEYS keys take about 71.5 MB. The process aborts if memory runs out.
    pub fn hold(list: &[[u8; KEY_BYTES]], run: &impl Runner) -> Result<Self, Refused> {
        if list.is_empty() || list.len() > MAX_KEYS || !crate::ext::tables_hold() {
            return Err(Refused::Unsupported);
        }
        let keys = expand(list, run)?;
        let digest = key_digest(&list_name(&hashes(&keys)), list);
        Ok(Self { keys, digest })
    }
    /// As `hold`, for keys whose lengths are not yet checked. It refuses KeyLength at the least index of a key with
    /// another length than KEY_BYTES, and then copies the list.
    pub fn hold_bytes(list: &[impl AsRef<[u8]>], run: &impl Runner) -> Result<Self, Refused> {
        if let Some(index) = wrong_length(list) {
            return Err(Refused::KeyLength(index));
        }
        if list.len() > MAX_KEYS {
            return Err(Refused::Unsupported);
        }
        Self::hold(&copied(list), run)
    }
    /// The held keys in index order.
    pub fn keys(&self) -> &[Box<Key>] {
        &self.keys
    }
    /// kd, the digest of the keys' bytes in index order, under the list's name.
    pub fn digest(&self) -> &[u64; KEY_DIGEST] {
        &self.digest
    }
}

#[cfg(test)]
pub(crate) mod short;
#[cfg(all(test, feature = "vector"))]
mod tests;
