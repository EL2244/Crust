//! The calls of the framing, over any form of the compression function.
use crate::frame::ANY_ID_START;
use crate::frame::ANY_SALT_START;
use crate::frame::CHAIN;
use crate::frame::FLAT_ID_START;
use crate::frame::KEY;
use crate::frame::KEY_BYTES;
use crate::frame::KEY_DIGEST;
use crate::frame::KEYS;
use crate::frame::LIST_ID_START;
use crate::frame::LIST_SALT_START;
use crate::frame::LIST_SALT_WORDS;
use crate::frame::NAME_START;
use crate::frame::Start;
use crate::frame::Strings;
use crate::frame::counted_head;
use crate::frame::first_block;
use crate::frame::zero_words;
use crate::sha512::Blocks;
use crate::sha512::IV;
use crate::sha512::Lone;
use alloc::vec::Vec;

/// The word that starts the padding of SHA-512 after whole words.
const PAD: u64 = 0x80 << 56;
/// The count of bits of an input with this many bytes after B0.
const fn bits(bytes: usize) -> u64 {
    8 * (128 + bytes as u64)
}

/// The compressions that a row or node of this many words takes.
pub const fn tree_blocks(words: usize) -> usize {
    (words + 4).div_ceil(16)
}
/// The first D words of the digests of rows or nodes, one in each state. get(k) is word k of each input, and
/// place is each input's head without its count.
#[inline(always)]
pub fn tree_call_from<S: Blocks, const D: usize>(
    f: &S,
    start: &Start,
    words: usize,
    get: impl Fn(usize) -> S::V,
    place: S::V,
) -> [S::V; D] {
    const { assert!(D <= 8) }
    assert!(words < 1 << 16, "a row has fewer than 2^16 words");
    let mut h = [f.all(0); 8];
    for i in 0..8 {
        h[i] = f.all(start[i])
    }
    // Word 0 after B0 is the head, and word k + 1 is word k of the input.
    let head = f.turn(f.mix(place, f.all((words as u64) << 48)));
    let (mut block, mut at) = ([head; 16], 0);
    while at + 16 <= words + 1 {
        for i in 0..16 {
            block[i] = if at + i == 0 { head } else { f.turn(get(at + i - 1)) }
        }
        f.compress(&mut h, &block);
        at += 16
    }
    let left = words + 1 - at;
    for i in 0..16 {
        block[i] = if i >= left {
            f.all(if i == left { PAD } else { 0 })
        } else if at + i == 0 {
            head
        } else {
            f.turn(get(at + i - 1))
        }
    }
    if left > 13 {
        f.compress(&mut h, &block);
        block = [f.all(0); 16]
    }
    block[15] = f.all(bits(8 + 8 * words));
    f.compress(&mut h, &block);
    let mut d = [h[0]; D];
    for i in 0..D {
        d[i] = f.turn(h[i])
    }
    d
}

/// A call that still reads words: its state, its open block and the count of words after B0.
struct Open {
    h: [u64; 8],
    block: [u64; 16],
    words: usize,
}
impl Open {
    fn new(start: &Start, head: u64) -> Self {
        let mut block = [0; 16];
        block[0] = head.swap_bytes();
        Self { h: *start, block, words: 1 }
    }
    #[inline]
    fn put<S: Blocks<V = u64>>(&mut self, f: &S, w: u64) {
        self.block[self.words % 16] = w.swap_bytes();
        self.words += 1;
        if self.words % 16 == 0 {
            f.compress(&mut self.h, &self.block);
            self.block = [0; 16]
        }
    }
    fn close<S: Blocks<V = u64>>(mut self, f: &S) -> [u64; 8] {
        let at = self.words % 16;
        self.block[at] = PAD;
        if at > 13 {
            f.compress(&mut self.h, &self.block);
            self.block = [0; 16]
        }
        self.block[15] = bits(8 * self.words);
        f.compress(&mut self.h, &self.block);
        self.h.map(u64::swap_bytes)
    }
}
fn digest<S: Blocks<V = u64>>(f: &S, start: &Start, head: u64, words: &[u64]) -> [u64; 8] {
    let mut call = Open::new(start, head);
    for w in words {
        call.put(f, *w)
    }
    call.close(f)
}

/// The digest of a list of keys, in the list's order, under the list's name.
pub fn key_digest<'a, S: Blocks<V = u64>>(
    f: &S,
    name: &[u64; KEY],
    keys: impl IntoIterator<Item = &'a [u8; KEY_BYTES], IntoIter: ExactSizeIterator>,
) -> [u64; KEY_DIGEST] {
    const { assert!(KEY_BYTES.is_multiple_of(8)) }
    let keys = keys.into_iter();
    let words = keys.len() * (KEY_BYTES / 8);
    let mut call = Open::new(&keyed_start(f, KEYS, name), words as u64);
    for key in keys {
        for w in key.as_chunks::<8>().0 {
            call.put(f, u64::from_le_bytes(*w))
        }
    }
    assert!(call.words == words + 1, "the list has the length that it names");
    call.close(f)
}
/// The identifier of a registered list of the flat forms, from the words of its header.
pub fn flat_id<S: Blocks<V = u64>>(f: &S, words: &[u64]) -> [u64; KEY_DIGEST] {
    digest(f, &FLAT_ID_START, words.len() as u64, words)
}
/// The identifier of a header, from its words.
pub fn list_id<S: Blocks<V = u64>>(f: &S, words: &[u64]) -> [u64; KEY_DIGEST] {
    digest(f, &LIST_ID_START, words.len() as u64, words)
}
/// The identifier of the lists of an aggregate over unregistered keys, from their salts.
pub fn any_id<S: Blocks<V = u64>>(f: &S, salts: &[u64]) -> [u64; KEY_DIGEST] {
    digest(f, &ANY_ID_START, salts.len() as u64, salts)
}
/// The name of a list of the flat forms, from tr of each key.
pub fn list_name<S: Blocks<V = u64>>(f: &S, trs: &[u64]) -> [u64; KEY] {
    digest(f, &NAME_START, trs.len() as u64, trs)
}
/// The key of a proof's trees and rounds, from the system byte and the words that the verifier knows.
pub fn statement_key<S: Blocks<V = u64>>(f: &S, strings: Strings, class: u8, words: &[u64]) -> [u64; KEY] {
    digest(f, strings.statement_start(), counted_head(words.len(), 0, class), words)
}
/// The salt of a list under a version byte, from tr of each key.
/// The caller clears the five low bits of word 5 before the inner hash takes these words.
pub fn list_salt<S: Blocks<V = u64>>(f: &S, suite: u8, trs: &[u64]) -> [u64; LIST_SALT_WORDS] {
    let d = digest(f, &LIST_SALT_START, counted_head(trs.len(), 0, suite), trs);
    core::array::from_fn(|i| d[i])
}
/// The constant salt for unregistered keys: the first words of the call on the empty body.
pub fn any_salt<S: Blocks<V = u64>>(f: &S) -> [u64; LIST_SALT_WORDS] {
    let d = digest(f, &ANY_SALT_START, 0, &[]);
    core::array::from_fn(|i| d[i])
}
/// Block j of the streams under a label, one in each state, on a body of at most 12 words.
#[inline(always)]
pub fn stream_block<S: Blocks>(f: &S, start: &Start, j: u32, body: &[S::V]) -> [S::V; 8] {
    let n = body.len();
    assert!(n <= 12);
    let (mut h, mut block) = ([f.all(0); 8], [f.all(0); 16]);
    for i in 0..8 {
        h[i] = f.all(start[i])
    }
    block[0] = f.all((u64::from(j) | (n as u64) << 32).swap_bytes());
    for i in 0..n {
        block[1 + i] = f.turn(body[i])
    }
    block[1 + n] = f.all(PAD);
    block[15] = f.all(bits(8 + 8 * n));
    f.compress(&mut h, &block);
    for i in 0..8 {
        h[i] = f.turn(h[i])
    }
    h
}
/// The state from which the calls under a label and a key start.
pub fn keyed_start<S: Blocks<V = u64>>(f: &S, label: &[u8], key: &[u64; KEY]) -> Start {
    let mut h = IV;
    f.compress(&mut h, &first_block(label, key));
    h
}

/// A round's input up to its last block: the state before that block, the block, and the place of the
/// counter.
#[derive(Clone, Copy, Debug)]
struct Last {
    h: [u64; 8],
    block: [u64; 16],
    at: usize,
}
impl Last {
    /// The last block with the counter j, which the first byte of the padding follows.
    fn counted(&self, j: u32) -> [u64; 16] {
        let mut block = self.block;
        block[self.at] = u64::from(j.swap_bytes()) << 32 | 0x80 << 24;
        block
    }
    /// Blocks j to j + n - 1 of the output, in the first n entries, for n up to 4.
    fn output<S: Lone>(&self, f: &S, j: u32, n: usize) -> [[u64; CHAIN]; 4] {
        let blocks = [0, 1, 2, 3].map(|i| self.counted(j + i));
        f.each(&self.h, &blocks, n).map(|h| h.map(u64::swap_bytes))
    }
}
/// The transcript: a chain of calls, one for each round. Prover and verifier absorb and squeeze the same
/// words in the same order. It starts from a key alone, and has no form as bytes or words.
#[derive(Clone)]
pub struct Chain<S: Lone> {
    f: S,
    /// The starts of the proof's tree calls and round calls.
    tree: Start,
    start: Start,
    class: u8,
    /// The open round: its number, its chaining value and the words absorbed so far.
    round: u16,
    cv: [u64; CHAIN],
    open: Vec<u64>,
    /// The last round's input, the blocks of output at hand, and the place of the next word to read.
    last: Last,
    out: [[u64; CHAIN]; 4],
    held: (usize, usize),
    read: usize,
    /// Whether words were absorbed since the last round, or no round has ended yet.
    fresh: bool,
}
impl<S: Lone> Chain<S> {
    /// The transcript of a proof under these labels, this key and this system byte.
    pub fn keyed(f: S, strings: Strings, key: &[u64; KEY], class: u8) -> Self {
        let (tree, start) = (keyed_start(&f, strings.tree(), key), keyed_start(&f, strings.round(), key));
        let last = Last { h: [0; 8], block: [0; 16], at: 0 };
        Self {
            f,
            tree,
            start,
            class,
            round: 0,
            cv: [0; CHAIN],
            open: Vec::new(),
            last,
            out: [[0; CHAIN]; 4],
            held: (0, 0),
            read: 0,
            fresh: true,
        }
    }
    /// The start of the calls of the proof's trees.
    pub fn tree_start(&self) -> &Start {
        &self.tree
    }
    /// Adds a word to the open message.
    #[inline]
    pub fn absorb(&mut self, w: u64) {
        self.open.push(w);
        self.fresh = true
    }
    /// Adds words to the open message.
    pub fn absorb_words(&mut self, words: &[u64]) {
        self.fresh |= !words.is_empty();
        self.open.extend_from_slice(words)
    }
    /// The open round's input, with more zero words after its message.
    fn closed(&self, more: usize) -> Last {
        let m = self.open.len() + more;
        let mut call = Open::new(&self.start, counted_head(m, self.round, self.class));
        let zeros = core::iter::repeat_n(&0, zero_words(m));
        for w in self.cv.iter().chain(zeros).chain(&self.open).chain(core::iter::repeat_n(&0, more)) {
            call.put(&self.f, *w)
        }
        call.block[15] = bits(8 * call.words + 4);
        Last { h: call.h, block: call.block, at: call.words % 16 }
    }
    /// The next word of the round's output. The first squeeze after new words ends the open round.
    #[inline]
    pub fn squeeze(&mut self) -> u64 {
        if self.fresh {
            self.last = self.closed(0);
            self.hold(0, self.f.at_once().max(2));
            self.cv = self.out[0];
            self.open.clear();
            self.round = self.round.checked_add(1).expect("a transcript has fewer than 2^16 rounds");
            (self.read, self.fresh) = (CHAIN, false)
        }
        if self.read >= self.held.1 {
            self.hold(self.read / CHAIN, self.f.at_once())
        }
        self.read += 1;
        self.out.as_flattened()[self.read - 1 - self.held.0]
    }
    /// Makes n blocks of the last round's output from block j on.
    fn hold(&mut self, j: usize, n: usize) {
        self.out =
            self.last.output(&self.f, u32::try_from(j).expect("a round gives fewer than 2^32 blocks"), n);
        self.held = (CHAIN * j, CHAIN * (j + n))
    }
    /// The open round, for trials of a nonce as the last word of its message.
    pub fn trial(&self) -> Trial {
        let last = self.closed(1);
        Trial { h: last.h, block: last.counted(1), at: last.at - 1 }
    }
}

/// An open round that lacks only its nonce.
#[derive(Clone, Copy, Debug)]
pub struct Trial {
    h: [u64; 8],
    block: [u64; 16],
    at: usize,
}
impl Trial {
    /// The state and the last block in each state of f. A search makes them once.
    #[inline(always)]
    pub fn spread<S: Blocks>(&self, f: &S) -> ([S::V; 8], [S::V; 16]) {
        (self.h.map(|w| f.all(w)), self.block.map(|w| f.all(w)))
    }
    /// The word that the test reads after each nonce, as the transcript would squeeze it.
    #[inline(always)]
    pub fn word<S: Blocks>(&self, f: &S, spread: &([S::V; 8], [S::V; 16]), nonces: S::V) -> S::V {
        let (mut h, mut block) = *spread;
        block[self.at] = f.turn(nonces);
        f.compress(&mut h, &block);
        f.turn(h[0])
    }
}
