//! The calls of the forms with rounds and trees of their own.
use super::NO_KEY;
use super::begun;
use super::call;
use super::hashed;
use super::put;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use alloc::vec::Vec;

#[cfg(not(feature = "gf192"))]
mod labels {
    pub const TREE: &[u8] = b"aggregate/flat-203-tree";
    pub const ROUND: &[u8] = b"aggregate/flat-203-round";
    pub const KEY: &[u8] = b"aggregate/flat-203-key";
    pub const LIST: &[u8] = b"aggregate/flat-203-list";
}
#[cfg(feature = "gf192")]
mod labels {
    pub const TREE: &[u8] = b"aggregate/flat-142-tree";
    pub const ROUND: &[u8] = b"aggregate/flat-142-round";
    pub const KEY: &[u8] = b"aggregate/flat-142-key";
    pub const LIST: &[u8] = b"aggregate/flat-142-list";
}
const ID: &[u8] = b"aggregate/flat-id";

/// A head of u32 words, u16 number, u8 byte and u8 zero.
fn counted(words: usize, number: u16, byte: u8) -> u64 {
    assert!(words <= 0xffff_ffff);
    words as u64 | u64::from(number) << 32 | u64::from(byte) << 48
}
fn first(d: &[u64; 8]) -> Digest {
    let mut out = [0; DIGEST];
    for i in 0..DIGEST {
        out[i] = d[i]
    }
    out
}

/// The identifier of a registered list, from the words of its header.
pub fn flat_id(words: &[u64]) -> [u64; 8] {
    call(ID, &NO_KEY, words.len() as u64, words)
}
/// The key of a proof's trees and rounds, from the words that the verifier knows.
pub fn statement_key(class: u8, words: &[u64]) -> [u64; 8] {
    call(labels::KEY, &NO_KEY, counted(words.len(), 0, class), words)
}

/// What the calls of a tree begin with: the label of a list's tree or of a proof's trees, and the key.
#[derive(Clone, Copy)]
pub struct Start {
    list: bool,
    key: [u64; 8],
}
/// The start of the calls of tree 0, under the list's name.
pub fn list_start(name: &[u64; 8]) -> Start {
    Start { list: true, key: *name }
}
fn tree_call(start: &Start, head: u64, body: &[u64]) -> [u64; 8] {
    if start.list {
        call(labels::LIST, &start.key, head, body)
    } else {
        call(labels::TREE, &start.key, head, body)
    }
}
/// The digests of rows or nodes of `width` words at one height of a tree: `at[j]` is the index of input j, and its
/// words follow those of input j - 1. The words hold all inputs, and `width` is below 2^16.
pub fn tree_calls(
    start: &Start,
    tree: u8,
    height: u8,
    at: &[u32],
    words: &[u64],
    width: usize,
) -> Vec<Digest> {
    assert!(width < 1 << 16);
    let mut out = Vec::with_capacity(at.len());
    for j in 0..at.len() {
        let head = u64::from(at[j]) | u64::from(height) << 32 | u64::from(tree) << 40 | (width as u64) << 48;
        out.push(first(&tree_call(start, head, &words[j * width..j * width + width])))
    }
    out
}

/// The rounds of one proof, under its key.
pub struct Chain {
    key: [u64; 8],
    class: u8,
    /// The open round: its number, its chaining value and the words absorbed so far.
    round: u16,
    cv: [u64; 8],
    open: Vec<u64>,
    /// The last round's input without its counter, the block in use, its number and the next word to read.
    last: Vec<u8>,
    out: [u64; 8],
    block: u32,
    read: usize,
    /// Whether words were absorbed since the last round, or no round has ended yet.
    fresh: bool,
}
/// The zero words before a message of m words.
fn zero_words(m: usize) -> usize {
    match (9 + m % 16) % 16 {
        14 => 3,
        15 => 2,
        0 => 1,
        _ => 0,
    }
}
/// Block j of a round's output.
fn output(last: &[u8], j: u32) -> [u64; 8] {
    let mut input = last.to_vec();
    input.extend_from_slice(&j.to_le_bytes());
    hashed(&input)
}
impl Chain {
    /// The rounds under a key and a system byte.
    pub fn keyed(key: &[u64; 8], class: u8) -> Self {
        Self {
            key: *key,
            class,
            round: 0,
            cv: [0; 8],
            open: Vec::new(),
            last: Vec::new(),
            out: [0; 8],
            block: 0,
            read: 0,
            fresh: true,
        }
    }
    /// The start of the calls of the proof's trees.
    pub fn tree_start(&self) -> Start {
        Start { list: false, key: self.key }
    }
    /// Adds words to the open message.
    pub fn absorb_words(&mut self, words: &[u64]) {
        self.fresh |= !words.is_empty();
        self.open.extend_from_slice(words)
    }
    fn end_round(&mut self) {
        let m = self.open.len();
        let mut input = begun(labels::ROUND, &self.key, counted(m, self.round, self.class));
        put(&mut input, &self.cv);
        put(&mut input, &[0; 3][..zero_words(m)]);
        put(&mut input, &self.open);
        self.cv = output(&input, 0);
        self.last = input;
        self.open = Vec::new();
        // No check comes near 2^16 rounds.
        self.round = self.round.wrapping_add(1);
        self.block = 0;
        self.read = 8;
        self.fresh = false
    }
    /// The next word of the round's output. The first squeeze after new words ends the open round.
    pub fn squeeze(&mut self) -> u64 {
        if self.fresh {
            self.end_round()
        }
        if self.read == 8 {
            self.block += 1;
            self.out = output(&self.last, self.block);
            self.read = 0
        }
        self.read += 1;
        self.out[self.read - 1]
    }
}
