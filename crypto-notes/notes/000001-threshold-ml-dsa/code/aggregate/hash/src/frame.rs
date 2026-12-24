//! The framing of the calls (moraine-two-layer.md, section 3; aggregate-proof-system.md, section 3).
//!
//! Each call is SHA-512 of B0, a head and a body. B0 has 128 bytes: the label, filled with zeros to 64 bytes,
//! and a key of 64 bytes (zeros if the call takes none). The head has 8 bytes and fixes the length of the
//! body, so no padded input begins another. Integers and words are little-endian.
//!
//! | call | head | body |
//! |-|-|-|
//! | row of a tree | u32 index, u8 0, u8 tree, u16 words | the row's words |
//! | node of a tree | u32 index, u8 height, u8 tree, u16 words | left digest, right digest |
//! | block j of round i | u32 m, u16 i, u8 system, u8 0 | chaining value, z zeros, m words, u32 j |
//! | key of a proof | u32 words, u16 0, u8 system, u8 0 | the words that the verifier knows |
//! | salt of a list | u32 words, u16 0, u8 version, u8 0 | tr of each key |
//! | digests and identifiers | u64 words | the keys, a header, tr of each key, or the salts of lists |
//! | block j of a stream | u32 j, u32 words | an address, or a salt and a slot |
//!
//! The digest of a list of keys takes the name of the list as its key.
//!
//! Round 0 starts from a chaining value of zeros. Block 0 of a round is the next chaining value, and the
//! round's words are those of blocks 1, 2 and so on. Only new words start a round. A nonce is the last word
//! of its message, and its test reads the first word of block 1.
use crate::sha512::IV;
use crate::sha512::compress_plain;
/// The last bit of the padding of a Keccak block, in its word.
pub const LAST: u64 = 0x80 << 56;
/// Words of the key of a proof's trees and rounds.
pub const KEY: usize = 8;
/// The state of SHA-512 after B0, from which the calls under one label and key start.
pub type Start = [u64; 8];
/// B0 in the words of SHA-512. The label has 1 to 64 bytes, none of them zero.
pub const fn first_block(label: &[u8], key: &[u64; KEY]) -> [u64; 16] {
    assert!(!label.is_empty() && label.len() <= 64);
    let mut b = [0u64; 16];
    let mut i = 0;
    while i < label.len() {
        assert!(label[i] != 0);
        b[i / 8] |= (label[i] as u64) << (56 - 8 * (i % 8));
        i += 1
    }
    i = 0;
    while i < KEY {
        b[8 + i] = key[i].swap_bytes();
        i += 1
    }
    b
}
/// The start of the calls under a label that take no key.
pub const fn prefix(label: &[u8]) -> Start {
    compress_plain(IV, first_block(label, &[0; KEY]))
}

/// The trees of a flat proof at 203 bits.
pub const TREE: &[u8] = b"aggregate/flat-203-tree";
/// The rounds of a flat proof at 203 bits.
pub const ROUND: &[u8] = b"aggregate/flat-203-round";
/// The key of a flat proof at 203 bits.
pub const STATEMENT: &[u8] = b"aggregate/flat-203-key";
/// The tree of a registered list at 203 bits, keyed by the list's name.
pub const LIST: &[u8] = b"aggregate/flat-203-list";
/// The name of a list of the flat forms.
pub const NAME: &[u8] = b"aggregate/flat-name";
/// The identifier of a registered list of the flat forms.
pub const FLAT_ID: &[u8] = b"aggregate/flat-id";
/// The digest of a list of keys.
pub const KEYS: &[u8] = b"aggregate/flat-keys";
/// The streams of the pairs of the flat forms.
pub const FLAT_PAIR: &[u8] = b"aggregate/flat-pair";
/// The start under [`STATEMENT`].
pub const STATEMENT_START: Start = prefix(STATEMENT);
/// The start under [`NAME`].
pub const NAME_START: Start = prefix(NAME);
/// The start under [`FLAT_ID`].
pub const FLAT_ID_START: Start = prefix(FLAT_ID);
/// The start under [`FLAT_PAIR`].
pub const FLAT_PAIR_START: Start = prefix(FLAT_PAIR);

/// The trees of an outer proof.
pub const OUTER_TREE: &[u8] = b"aggregate/outer-tree";
/// The rounds of an outer proof.
pub const OUTER_ROUND: &[u8] = b"aggregate/outer-round";
/// The key of an outer proof.
pub const OUTER_KEY: &[u8] = b"aggregate/outer-key";
/// The identifier of a header.
pub const LIST_ID: &[u8] = b"aggregate/id";
/// The stream of a key's pair under the ring digest.
pub const RING_PAIR_LABEL: &[u8] = b"aggregate/ring-pair";
/// The salt that is hashed from a list.
pub const LIST_SALT: &[u8] = b"aggregate/salt";
/// The stream of a key's matrix under the module digest.
pub const MATRIX_LABEL: &[u8] = b"aggregate/matrix";
/// The start under [`OUTER_KEY`].
pub const OUTER_KEY_START: Start = prefix(OUTER_KEY);
/// The start under [`LIST_ID`].
pub const LIST_ID_START: Start = prefix(LIST_ID);
/// The start under [`RING_PAIR_LABEL`].
pub const RING_PAIR_START: Start = prefix(RING_PAIR_LABEL);
/// The start under [`LIST_SALT`].
pub const LIST_SALT_START: Start = prefix(LIST_SALT);
/// The start under [`MATRIX_LABEL`].
pub const MATRIX_START: Start = prefix(MATRIX_LABEL);
/// The streams of the table of pairs for unregistered keys.
pub const ANY_PAIR_LABEL: &[u8] = b"aggregate/any-pair";
/// The constant salt for unregistered keys.
pub const ANY_SALT: &[u8] = b"aggregate/any-salt";
/// The identifier of the lists of an aggregate over unregistered keys.
pub const ANY_ID: &[u8] = b"aggregate/any-id";
/// The start under [`ANY_PAIR_LABEL`].
pub const ANY_PAIR_START: Start = prefix(ANY_PAIR_LABEL);
/// The start under [`ANY_SALT`].
pub const ANY_SALT_START: Start = prefix(ANY_SALT);
/// The start under [`ANY_ID`].
pub const ANY_ID_START: Start = prefix(ANY_ID);
/// Words of a list's salt.
pub const LIST_SALT_WORDS: usize = 7;

/// Words of a digest in the trees of an outer proof.
pub const OUTER_DIGEST: usize = 4;
/// Words of a digest in the trees of the outer proof near category 3.
pub const LEVEL3_DIGEST: usize = 6;
/// The number of the tree that a level of an outer opening commits.
pub const fn outer_tree(level: usize) -> u8 {
    assert!(level < 64);
    if level == 0 { C1 } else { LEVEL_0 - 1 + level as u8 }
}

/// The labels of a proof's trees, rounds and key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strings {
    /// The flat forms at 203 bits.
    Flat,
    /// The registered flat form at 142 bits.
    Flat142,
    /// The outer proofs, and the whole flat forms at 142 bits.
    Outer,
}
/// The trees of a registered flat proof at 142 bits.
pub const TREE_142: &[u8] = b"aggregate/flat-142-tree";
/// The rounds of a registered flat proof at 142 bits.
pub const ROUND_142: &[u8] = b"aggregate/flat-142-round";
/// The key of a registered flat proof at 142 bits.
pub const STATEMENT_142: &[u8] = b"aggregate/flat-142-key";
/// The tree of a registered list at 142 bits.
pub const LIST_142: &[u8] = b"aggregate/flat-142-list";
/// The start under [`STATEMENT_142`].
pub const STATEMENT_142_START: Start = prefix(STATEMENT_142);
impl Strings {
    /// The label of the trees.
    pub const fn tree(self) -> &'static [u8] {
        match self {
            Self::Flat => TREE,
            Self::Flat142 => TREE_142,
            Self::Outer => OUTER_TREE,
        }
    }
    /// The label of the rounds.
    pub const fn round(self) -> &'static [u8] {
        match self {
            Self::Flat => ROUND,
            Self::Flat142 => ROUND_142,
            Self::Outer => OUTER_ROUND,
        }
    }
    /// The start of the call that makes a proof's key.
    pub const fn statement_start(self) -> &'static Start {
        match self {
            Self::Flat => &STATEMENT_START,
            Self::Flat142 => &STATEMENT_142_START,
            Self::Outer => &OUTER_KEY_START,
        }
    }
    /// The flat labels that a level word under SHA-512 names. No word names the outer labels, since outer
    /// proofs pass theirs by value.
    pub const fn of_level(level: u64) -> Self {
        if level >> 24 == CODE_142 { Self::Flat142 } else { Self::Flat }
    }
}

/// The number of the tree of a registered list.
pub const REGISTRY: u8 = 0;
/// The number of a proof's first tree.
pub const C1: u8 = 1;
/// The number of a proof's second tree, where it has one.
pub const C2: u8 = 2;
/// The number of the first tree that an opening commits after the proof's own trees. The next ones follow.
pub const LEVEL_0: u8 = 16;

/// The head of a row or node without its count of words.
pub const fn tree_tail(tree: u8, height: u8, index: u32) -> u64 {
    index as u64 | (height as u64) << 32 | (tree as u64) << 40
}
/// Words of a chaining value, and of each block of output.
pub const CHAIN: usize = 8;
/// The head of a round, and with number 0 of a proof's key or a list's salt.
pub const fn counted_head(words: usize, number: u16, class: u8) -> u64 {
    assert!(words <= u32::MAX as usize);
    words as u64 | (number as u64) << 32 | (class as u64) << 48
}
/// The zero words before a message of m words. They put its last word and the counter in the last block of
/// 128 bytes, so each further block of output and each trial of a nonce costs one compression.
pub const fn zero_words(m: usize) -> usize {
    match (9 + m) % 16 {
        14 => 3,
        15 => 2,
        0 => 1,
        _ => 0,
    }
}
/// Bytes of an ML-DSA-65 public key.
pub const KEY_BYTES: usize = 1952;
/// Words of a digest of keys or of an identifier.
pub const KEY_DIGEST: usize = 8;

/// The hash of a proof's transcript and trees. A system names it in its level word. Under Keccak the word is
/// a tag below 2^16. Under SHA-512 its bytes are the system, the tree, the digest's words and a code, lowest
/// first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hash {
    /// The inner hash, which circuits evaluate.
    Keccak12,
    /// SHA-512 in this framing.
    Sha512(Class),
}
/// A parameter set under SHA-512.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class {
    /// The system byte. Under one set of labels it names one set, with each depth, length and table.
    pub number: u8,
    /// Words of a digest in the trees, at most [`CHAIN`].
    pub digest_words: u8,
}
/// One tree of a proof under SHA-512.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tree {
    /// The tree's number.
    pub number: u8,
    /// Words of its digests.
    pub digest_words: usize,
}
/// The top byte of a level word under SHA-512, one for each set of flat labels.
const CODE: u64 = 0xc5;
const CODE_142: u64 = 0xc6;
impl Class {
    /// The level word of the set under these labels. The outer labels take the code of the flat ones.
    pub const fn level_under(self, strings: Strings) -> u32 {
        assert!(self.digest_words >= 1 && self.digest_words as usize <= CHAIN);
        let code = match strings {
            Strings::Flat | Strings::Outer => CODE,
            Strings::Flat142 => CODE_142,
        };
        self.number as u32 | (self.digest_words as u32) << 16 | (code as u32) << 24
    }
}
impl Hash {
    /// The hash that a level word names: each word without one of the two codes names Keccak. The word comes
    /// from a system's parameters, never from a proof.
    pub const fn of_level(level: u64) -> Self {
        if level >> 24 == CODE || level >> 24 == CODE_142 {
            Self::Sha512(Class { number: level as u8, digest_words: (level >> 16) as u8 })
        } else {
            Self::Keccak12
        }
    }
}
impl Tree {
    /// The tree that a level word names under SHA-512, or none under Keccak. It panics on a word that names
    /// no tree or no length of digest.
    pub const fn of_level(level: u32) -> Option<Self> {
        match Hash::of_level(level as u64) {
            Hash::Keccak12 => None,
            Hash::Sha512(c) => {
                let number = (level >> 8) as u8;
                assert!(number != 0, "this level word names no tree");
                assert!(
                    c.digest_words >= 1 && c.digest_words as usize <= CHAIN,
                    "this level word names no digest length"
                );
                Some(Self { number, digest_words: c.digest_words as usize })
            }
        }
    }
}
/// The level word of one tree of a system. Under Keccak all trees share the system's word.
pub const fn tree_level(level: u32, tree: u8) -> u32 {
    match Hash::of_level(level as u64) {
        Hash::Keccak12 => level,
        Hash::Sha512(c) => c.level_under(Strings::of_level(level as u64)) | (tree as u32) << 8,
    }
}
