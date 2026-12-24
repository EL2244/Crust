//! The calls on whole inputs: SHA-512 of a label and a key, a head that fixes the body's length, and the
//! body.
use crate::ext::sha512;
use crate::oracle::SALT_WORDS;
use crate::oracle::Stream;
use alloc::vec::Vec;

const TREE: &[u8] = b"aggregate/outer-tree";
const ROUND: &[u8] = b"aggregate/outer-round";
const KEY: &[u8] = b"aggregate/outer-key";
const ID: &[u8] = b"aggregate/id";
const SALT: &[u8] = b"aggregate/salt";
const MATRIX: &[u8] = b"aggregate/matrix";
const RING_PAIR: &[u8] = b"aggregate/ring-pair";
const ANY_PAIR: &[u8] = b"aggregate/any-pair";
const ANY_SALT: &[u8] = b"aggregate/any-salt";
const ANY_ID: &[u8] = b"aggregate/any-id";
const NO_KEY: [u64; 8] = [0; 8];

fn put(input: &mut Vec<u8>, words: &[u64]) {
    for i in 0..words.len() {
        input.extend_from_slice(&words[i].to_le_bytes())
    }
}
/// The first block and the head.
fn begun(label: &[u8], key: &[u64; 8], head: u64) -> Vec<u8> {
    let mut input = Vec::new();
    input.extend_from_slice(label);
    input.resize(64, 0);
    put(&mut input, key);
    put(&mut input, &[head]);
    input
}
fn hashed(input: &[u8]) -> [u64; 8] {
    let d = sha512(input);
    let mut out = [0; 8];
    for i in 0..8 {
        let at = 8 * i;
        out[i] = u64::from_le_bytes([
            d[at],
            d[at + 1],
            d[at + 2],
            d[at + 3],
            d[at + 4],
            d[at + 5],
            d[at + 6],
            d[at + 7],
        ])
    }
    out
}
fn call(label: &[u8], key: &[u64; 8], head: u64, body: &[u64]) -> [u64; 8] {
    let mut input = begun(label, key, head);
    put(&mut input, body);
    hashed(&input)
}
/// A head of u32 words, u16 number, u8 byte and u8 zero.
fn counted(words: usize, number: u16, byte: u8) -> u64 {
    assert!(words <= 0xffff_ffff);
    words as u64 | u64::from(number) << 32 | u64::from(byte) << 48
}
fn first<const N: usize>(d: &[u64; 8]) -> [u64; N] {
    let mut out = [0; N];
    for i in 0..N {
        out[i] = d[i]
    }
    out
}

/// The identifier of a header, from its words.
pub(crate) fn list_id(words: &[u64]) -> [u64; 8] {
    call(ID, &NO_KEY, words.len() as u64, words)
}
/// The salt of a list under a version byte, from tr of each key.
pub(crate) fn list_salt(version: u8, trs: &[u64]) -> [u64; SALT_WORDS] {
    first(&call(SALT, &NO_KEY, counted(trs.len(), 0, version), trs))
}
/// The identifier of the lists of an aggregate over unregistered keys, from their salts.
pub(crate) fn any_id(salts: &[u64]) -> [u64; 8] {
    call(ANY_ID, &NO_KEY, salts.len() as u64, salts)
}
/// The constant salt for unregistered keys.
pub(crate) fn any_salt() -> [u64; SALT_WORDS] {
    first(&call(ANY_SALT, &NO_KEY, 0, &[]))
}
/// The key of a proof's trees and rounds, from the words that the verifier knows.
pub(crate) fn statement_key(class: u8, words: &[u64]) -> [u64; 8] {
    call(KEY, &NO_KEY, counted(words.len(), 0, class), words)
}
/// Block j of the stream at an address.
fn stream_block(stream: Stream, j: usize, address: u64) -> [u64; 8] {
    match stream {
        Stream::Matrix => call(MATRIX, &NO_KEY, j as u64 | 1 << 32, &[address]),
        Stream::RingPair => call(RING_PAIR, &NO_KEY, j as u64 | 1 << 32, &[address]),
        Stream::AnyPair(salt) => {
            let mut body = salt.to_vec();
            body.push(address);
            call(ANY_PAIR, &NO_KEY, j as u64 | (body.len() as u64) << 32, &body)
        }
    }
}
/// The streams of the first count addresses: `out[i][k]` is word i of stream k.
pub(crate) fn streams(stream: Stream, addresses: &[u64; 8], count: usize, out: &mut [[u64; 8]]) {
    for j in 0..out.len() / 8 {
        for k in 0..count {
            let block = stream_block(stream, j, addresses[k]);
            for i in 0..8 {
                out[8 * j + i][k] = block[i]
            }
        }
    }
}

/// The rounds and the trees of one proof, under its key.
pub(crate) struct Chain {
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
fn tree_call(key: &[u64; 8], head: u64, body: &[u64]) -> [u64; 8] {
    call(TREE, key, head, body)
}
/// Block j of a round's output.
fn output(last: &[u8], j: u32) -> [u64; 8] {
    let mut input = last.to_vec();
    input.extend_from_slice(&j.to_le_bytes());
    hashed(&input)
}
impl Chain {
    pub(crate) fn keyed(key: &[u64; 8], class: u8) -> Self {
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
    pub(crate) fn absorb(&mut self, w: u64) {
        self.open.push(w);
        self.fresh = true
    }
    pub(crate) fn absorb_words(&mut self, words: &[u64]) {
        self.fresh |= !words.is_empty();
        self.open.extend_from_slice(words)
    }
    /// The counts of rounds and blocks follow from a system's parameters, and stay far below their widths.
    fn end_round(&mut self) {
        let m = self.open.len();
        let mut input = begun(ROUND, &self.key, counted(m, self.round, self.class));
        put(&mut input, &self.cv);
        put(&mut input, &[0; 3][..zero_words(m)]);
        put(&mut input, &self.open);
        self.cv = output(&input, 0);
        self.last = input;
        self.open = Vec::new();
        self.round += 1;
        self.block = 0;
        self.read = 8;
        self.fresh = false
    }
    /// The next word of the round's output. The first squeeze after new words ends the open round.
    pub(crate) fn squeeze(&mut self) -> u64 {
        if self.fresh {
            self.end_round()
        }
        if self.read == 8 {
            self.block += 1;
            self.out = output(&self.last, self.block);
            self.read = 0
        }
        self.read += 1;
        #[cfg(test)]
        if let Some(word) = super::tests::planted() {
            return word;
        }
        self.out[self.read - 1]
    }
    fn placed_as<const N: usize>(
        &self,
        (tree, height): (u8, u8),
        words: usize,
        index: &[u64],
        rows: &[u64],
    ) -> Vec<[u64; N]> {
        assert!(words < 1 << 16);
        let mut out = Vec::with_capacity(index.len());
        for j in 0..index.len() {
            let head = u64::from(index[j] as u32)
                | u64::from(height) << 32
                | u64::from(tree) << 40
                | (words as u64) << 48;
            out.push(first(&tree_call(&self.key, head, &rows[j * words..j * words + words])))
        }
        out
    }
    /// The digests of inputs of equal length at one height of a tree: `index[j]` is the index of input j, and
    /// its words follow those of input j - 1 in rows.
    pub(crate) fn placed(&self, at: (u8, u8), words: usize, index: &[u64], rows: &[u64]) -> Vec<[u64; 4]> {
        self.placed_as(at, words, index, rows)
    }
    /// placed, with the longer digests of the form near category 3.
    pub(crate) fn placed_level3(
        &self,
        at: (u8, u8),
        words: usize,
        index: &[u64],
        rows: &[u64],
    ) -> Vec<[u64; 6]> {
        self.placed_as(at, words, index, rows)
    }
}
