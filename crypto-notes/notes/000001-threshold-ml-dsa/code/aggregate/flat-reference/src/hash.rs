//! The hash calls (scheme 3; flat 2; tools 3). Each is SHA-512 on B0 || head || body, where B0 is a label filled with zeros to
//! 64 bytes and a key of 64 bytes, and the head is one word.
use crate::class::Category;
use crate::{bytes_of, words_of};
use sha2::{Digest, Sha512};

/// The label of kd.
pub const KEYS: &str = "aggregate/flat-keys";
/// The label of the name of a list.
pub const NAME: &str = "aggregate/flat-name";

/// The labels of one family of proofs, and the words HW of its digests.
#[derive(Clone, Copy)]
pub struct Family {
    /// The label of st.
    pub key: &'static str,
    /// The label of rounds.
    pub round: &'static str,
    /// The label of rows and nodes.
    pub tree: &'static str,
    /// HW.
    pub digest_words: usize,
}
/// The whole forms at category 1 take the labels of the outer proof (flat 7).
pub const OUTER: Family = Family {
    key: "aggregate/outer-key",
    round: "aggregate/outer-round",
    tree: "aggregate/outer-tree",
    digest_words: 4,
};
/// The registered form at category 1.
const FLAT_142: Family = Family {
    key: "aggregate/flat-142-key",
    round: "aggregate/flat-142-round",
    tree: "aggregate/flat-142-tree",
    digest_words: 4,
};
/// All forms at category 3.
const FLAT_203: Family = Family {
    key: "aggregate/flat-203-key",
    round: "aggregate/flat-203-round",
    tree: "aggregate/flat-203-tree",
    digest_words: 6,
};

/// The labels of the forms outside flat 7 at a category, and the label of tree 0.
pub fn family(category: Category) -> (Family, &'static str) {
    match category {
        Category::One => (FLAT_142, "aggregate/flat-142-list"),
        Category::Three => (FLAT_203, "aggregate/flat-203-list"),
    }
}

/// The eight words of a call's output, or a key.
pub type Output = [u64; 8];
/// The key of a call for which none is named.
pub const NO_KEY: Output = [0; 8];

/// A call in progress.
#[derive(Clone)]
pub struct Call(Sha512);

impl Call {
    /// The state after B0.
    pub fn new(label: &str, key: &Output) -> Call {
        let mut first = [0u8; 128];
        first[..label.len()].copy_from_slice(label.as_bytes());
        first[64..].copy_from_slice(&bytes_of(key));
        Call(Sha512::new_with_prefix(first))
    }
    /// Appends bytes.
    pub fn bytes(mut self, bytes: &[u8]) -> Call {
        self.0.update(bytes);
        self
    }
    /// Appends words.
    pub fn words(self, words: &[u64]) -> Call {
        self.bytes(&bytes_of(words))
    }
    /// The output.
    pub fn end(self) -> Output {
        let words = words_of(&self.0.finalize());
        core::array::from_fn(|i| words[i])
    }
}

/// A call whose head is the count of the body's words: kd, the name and the identifier.
pub fn counted(label: &str, key: &Output, body: &[u64]) -> Output {
    Call::new(label, key).words(&[body.len() as u64]).words(body).end()
}

/// The identifier of a header.
pub fn identifier(cb: &[u64]) -> Output {
    counted("aggregate/flat-id", &NO_KEY, cb)
}

/// st, the key of one proof, on the known words of message 0.
pub fn statement_key(family: &Family, system: u8, known: &[u64]) -> Output {
    let head = known.len() as u64 | u64::from(system) << 48;
    Call::new(family.key, &NO_KEY).words(&[head]).words(known).end()
}

/// The first n words of the matrix stream at an address.
pub fn matrix_stream(address: &[u8], n: usize) -> Vec<u64> {
    let first = Call::new("aggregate/flat-pair", &NO_KEY);
    let block = |j: u64| first.clone().words(&[j | 1 << 32]).bytes(address).end();
    (0..).flat_map(block).take(n).collect()
}

/// A digest of HW words, filled with zeros to six.
pub type Node = [u64; 6];

/// The calls for rows and nodes under one label and key.
#[derive(Clone)]
pub struct Trees {
    first: Call,
    /// HW.
    pub digest_words: usize,
}

impl Trees {
    /// The calls under this label and key.
    pub fn new(label: &str, key: &Output, digest_words: usize) -> Trees {
        Trees { first: Call::new(label, key), digest_words }
    }
    /// The first HW words as a digest.
    pub fn digest(&self, words: &[u64]) -> Node {
        core::array::from_fn(|i| if i < self.digest_words { words[i] } else { 0 })
    }
    /// The digest of a row: the head is u32 index, u8 0, u8 tree, u16 count of words.
    pub fn row(&self, tree: u8, index: u64, words: &[u64]) -> Node {
        let head = index | u64::from(tree) << 40 | (words.len() as u64) << 48;
        self.digest(&self.first.clone().words(&[head]).words(words).end())
    }
    /// The digest of a node: the head is u32 index, u8 height, u8 tree, u16 2 HW.
    pub fn node(&self, tree: u8, height: usize, index: u64, left: &Node, right: &Node) -> Node {
        let hw = self.digest_words;
        let head = index | (height as u64) << 32 | u64::from(tree) << 40 | (2 * hw as u64) << 48;
        self.digest(&self.first.clone().words(&[head]).words(&left[..hw]).words(&right[..hw]).end())
    }
}
