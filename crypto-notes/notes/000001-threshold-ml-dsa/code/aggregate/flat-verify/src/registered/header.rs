//! The header of the registered form and its identifier.
//!
//! The header holds the word `nk + 2^32 fl`, the name, the root `rg` of tree 0 and, if `fl = 1`, the labels.
//! It follows moraine-flat.md, section 8 (Header), and moraine-flat-registered.md, section 1.
use super::log_indices;
use crate::Refused;
use crate::oracle::flat_id;
use crate::statement::words;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use alloc::vec;
use alloc::vec::Vec;

/// Bytes of an identifier.
pub const ID_BYTES: usize = 64;
/// An identifier: the identifier call on a header's words, as little-endian bytes.
pub type Id = [u8; ID_BYTES];
/// Words of a name.
pub const NAME_WORDS: usize = 8;
/// The name: the hash of each key's tr in index order, and the key of tree 0's calls.
pub type Name = [u64; NAME_WORDS];
/// The words before the labels: the first word, the name and the root.
const HEAD: usize = 1 + NAME_WORDS + DIGEST;

/// The header of a list of keys, from which the identifier is computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    /// The count of keys, `nk`.
    pub keys: usize,
    /// The class's `n`, so that the list has `2^n` indices.
    pub n: usize,
    /// The name, which keys the calls of tree 0.
    pub name: Name,
    /// The root `rg` of tree 0.
    pub root: Digest,
    /// The label of each index below `keys`, or empty if each index is its own label (`fl = 0`).
    labels: Vec<u16>,
}
/// Words as bytes, each in little-endian order.
fn bytes_of(words: &[u64]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for i in 0..words.len() {
        bytes.extend_from_slice(&words[i].to_le_bytes())
    }
    bytes
}
/// The identifier of a header's words.
fn digest(words: &[u64]) -> Id {
    let mut id = [0; ID_BYTES];
    id.copy_from_slice(&bytes_of(&flat_id(words)));
    id
}
/// The least index whose address is that of `index`.
fn least(addresses: &[u64], index: usize) -> usize {
    for j in 0..index {
        if addresses[j] == addresses[index] {
            return j;
        }
    }
    index
}
/// The label of each index, and whether each index is its own label.
fn labels_of(addresses: &[u64]) -> (Vec<u16>, bool) {
    let (mut labels, mut own) = (Vec::new(), true);
    for index in 0..addresses.len() {
        let label = least(addresses, index);
        labels.push(label as u16);
        own &= label == index
    }
    (labels, own)
}
/// The labels of n bits each as words, with the label of index i at bit n i, and then a spare word.
fn packed(labels: &[u16], n: usize) -> Vec<u64> {
    // The spare word takes the zero that a label at the end of the last word shifts out.
    let mut words = vec![0; (n * labels.len()).div_ceil(64) + 1];
    for index in 0..labels.len() {
        let at = n * index;
        let wide = (labels[index] as u128) << (at % 64);
        words[at / 64] |= wide as u64;
        words[at / 64 + 1] |= (wide >> 64) as u64
    }
    words
}
/// The label of an index in a header's words.
fn label_in(words: &[u64], n: usize, index: usize) -> u16 {
    let (word, bit) = (HEAD + n * index / 64, n * index % 64);
    // A label may cross into the next word; past the last word that part is zero.
    let next = if word + 1 < words.len() { words[word + 1] } else { 0 };
    ((words[word] as u128 | (next as u128) << 64) >> bit) as u16 & ((1 << n) - 1)
}
/// The first `count` labels in a header's words.
fn labels_in(words: &[u64], n: usize, count: usize) -> Vec<u16> {
    let mut labels = Vec::new();
    for index in 0..count {
        labels.push(label_in(words, n, index))
    }
    labels
}
impl Header {
    /// The header of keys with these addresses, in index order, 1 to 16,384 of them.
    ///
    /// An index's label is the least index with its address.
    pub(super) fn new(addresses: &[u64], n: usize, name: Name, root: Digest) -> Self {
        let (labels, own) = labels_of(addresses);
        Self { keys: addresses.len(), n, name, root, labels: if own { Vec::new() } else { labels } }
    }
    /// The header's words: `nk + 2^32 fl`, the name, the root, then the label of index `i` at bit `n i`.
    fn words(&self) -> Vec<u64> {
        let flag = if self.labels.is_empty() { 0 } else { 1 << 32 };
        let labels = packed(&self.labels, self.n);
        let mut words = Vec::new();
        words.push(self.keys as u64 | flag);
        words.extend_from_slice(&self.name);
        words.extend_from_slice(&self.root);
        words.extend_from_slice(&labels[..labels.len() - 1]);
        words
    }
    /// The header's bytes: its words, each in little-endian order.
    pub fn bytes(&self) -> Vec<u8> {
        bytes_of(&self.words())
    }
    /// The identifier of this header.
    pub fn id(&self) -> Id {
        digest(&self.words())
    }
    /// Reads a header's bytes, and refuses Header unless their first word, their length and their identifier fit.
    ///
    /// The identifier vouches for the labels, so their values and the bits after them meet no further test.
    pub fn parse(id: &[u8], bytes: &[u8]) -> Result<Self, Refused> {
        if bytes.len() < 8 {
            return Err(Refused::Header);
        }
        let first = words(&bytes[..8])[0];
        let (keys, flag) = (first as u32 as usize, first >> 32);
        let Some(n) = log_indices(keys) else {
            return Err(Refused::Header);
        };
        let labelled = if flag == 1 { keys } else { 0 };
        if flag > 1 || bytes.len() != 8 * (HEAD + (n * labelled).div_ceil(64)) {
            return Err(Refused::Header);
        }
        let words = words(bytes);
        if digest(&words)[..] != *id {
            return Err(Refused::Header);
        }
        let (mut name, mut root) = ([0; NAME_WORDS], [0; DIGEST]);
        name.copy_from_slice(&words[1..1 + NAME_WORDS]);
        root.copy_from_slice(&words[1 + NAME_WORDS..HEAD]);
        Ok(Self { keys, n, name, root, labels: labels_in(&words, n, labelled) })
    }
    /// The label of an index below `keys`.
    pub fn label(&self, index: usize) -> usize {
        if index < self.labels.len() { self.labels[index] as usize } else { index }
    }
    /// Refuses Address if two of these indices have one label.
    pub fn require_apart(&self, indices: &[usize]) -> Result<(), Refused> {
        if self.apart(indices) { Ok(()) } else { Err(Refused::Address) }
    }
    /// Whether the labels of these indices all differ. The answer is no for an index from 2^n on.
    pub fn apart(&self, indices: &[usize]) -> bool {
        let mut seen = vec![false; 1 << self.n];
        for j in 0..indices.len() {
            let label = self.label(indices[j]);
            if label >= seen.len() || seen[label] {
                return false;
            }
            seen[label] = true
        }
        true
    }
}
