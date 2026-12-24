//! The random oracles of the scheme (section 3) and of the outer proof (section 3): H_out for the identifier, the
//! outer proof's key, trees and rounds, then H_mat and H_salt. Each call is SHA-512(B0 || head || body): B0 is a label
//! filled with zeros to 64 bytes and then a 64-byte key (zeros if none), and the 8-byte head fixes the body's length.
use crate::constants::{
    LABEL_ID, LABEL_MATRIX, LABEL_OUTER_KEY, LABEL_OUTER_ROUND, LABEL_OUTER_TREE, LABEL_SALT, VERSION,
};
use sha2::{Digest, Sha256, Sha512};

/// The bytes of the matrix stream.
pub const MATRIX_BYTES: usize = 57_936;

/// SHA-512(B0 || head || body).
pub fn framed(label: &[u8], key: &[u8; 64], head: [u8; 8], body: &[&[u8]]) -> [u8; 64] {
    let mut b0 = [0u8; 128];
    b0[..label.len()].copy_from_slice(label);
    b0[64..].copy_from_slice(key);
    let mut h = Sha512::new();
    h.update(b0);
    h.update(head);
    for part in body {
        h.update(part);
    }
    h.finalize().into()
}

/// The SHA-256 digest of a file in hexadecimal, which pins it. It is no oracle of the scheme.
pub fn file_digest(file: &[u8]) -> String {
    let mut text = String::new();
    for b in Sha256::digest(file) {
        text.push_str(&format!("{b:02x}"));
    }
    text
}

/// Words as little-endian bytes.
pub fn bytes_of(words: &[u64]) -> Vec<u8> {
    let mut b = Vec::with_capacity(8 * words.len());
    for w in words {
        b.extend_from_slice(&w.to_le_bytes());
    }
    b
}

/// The first N words of a digest.
fn first_words<const N: usize>(d: &[u8; 64]) -> [u64; N] {
    let mut w = [0u64; N];
    for i in 0..N {
        let mut b = [0u8; 8];
        b.copy_from_slice(&d[8 * i..8 * i + 8]);
        w[i] = u64::from_le_bytes(b);
    }
    w
}

/// A head of four fields: u32, u16, u8, u8.
fn head(a: u32, b: u16, c: u8, d: u8) -> [u8; 8] {
    let (a, b) = (a.to_le_bytes(), b.to_le_bytes());
    [a[0], a[1], a[2], a[3], b[0], b[1], c, d]
}

/// id = H_out(aggregate/id; the header), with the head u64 count of words.
pub fn identifier(header: &[u8]) -> [u8; 64] {
    framed(LABEL_ID, &[0; 64], (header.len() as u64 / 8).to_le_bytes(), &[header])
}

/// H_mat(address): 57,936 bytes, block j being one call with the head u32 j, u32 1.
pub fn matrix_stream(address: &[u8; 8]) -> Vec<u8> {
    let mut out = vec![0u8; MATRIX_BYTES];
    for j in 0..MATRIX_BYTES.div_ceil(64) {
        let (jb, one) = ((j as u32).to_le_bytes(), 1u32.to_le_bytes());
        let block = framed(
            LABEL_MATRIX,
            &[0; 64],
            [jb[0], jb[1], jb[2], jb[3], one[0], one[1], one[2], one[3]],
            &[address],
        );
        let end = if 64 * j + 64 < MATRIX_BYTES { 64 * j + 64 } else { MATRIX_BYTES };
        out[64 * j..end].copy_from_slice(&block[..end - 64 * j]);
    }
    out
}

/// H_salt(tr_0 || ... || tr_(N-1)): the first 56 bytes, under the head u32 count of words, u16 0, the version byte, 0.
pub fn salt_of_list(trs: &[[u8; 64]]) -> [u8; 56] {
    let parts: Vec<&[u8]> = trs.iter().map(|t| &t[..]).collect();
    let d = framed(LABEL_SALT, &[0; 64], head(8 * trs.len() as u32, 0, VERSION as u8, 0), &parts);
    let mut out = [0u8; 56];
    out.copy_from_slice(&d[..56]);
    out
}

/// The key st of one outer proof, under which all its trees and rounds are hashed.
#[derive(Clone, Copy)]
pub struct Key(pub [u8; 64]);

/// st = H_out(aggregate/outer-key; id, a zero word, stmt[1..]) under the system byte.
pub fn outer_key(system: u8, id: &[u8; 64], stmt: &[u64]) -> Key {
    let rest = bytes_of(if stmt.is_empty() { stmt } else { &stmt[1..] });
    let words = 8 + 1 + rest.len() / 8;
    Key(framed(LABEL_OUTER_KEY, &[0; 64], head(words as u32, 0, system, 0), &[id, &[0; 8], &rest]))
}

/// A row's digest in tree number tree, at its index: the head u32 index, u8 0, u8 tree, u16 count of words.
pub fn tree_row(key: &Key, words: &[u64], index: u32, tree: u8) -> [u64; 4] {
    let (i, n) = (index.to_le_bytes(), (words.len() as u16).to_le_bytes());
    first_words(&framed(
        LABEL_OUTER_TREE,
        &key.0,
        [i[0], i[1], i[2], i[3], 0, tree, n[0], n[1]],
        &[&bytes_of(words)],
    ))
}

/// A node: left and right, under the new node's own index and height.
pub fn tree_node(key: &Key, left: &[u64; 4], right: &[u64; 4], index: u32, height: u8, tree: u8) -> [u64; 4] {
    let body = bytes_of(&[&left[..], &right[..]].concat());
    let (i, n) = (index.to_le_bytes(), 8u16.to_le_bytes());
    first_words(&framed(
        LABEL_OUTER_TREE,
        &key.0,
        [i[0], i[1], i[2], i[3], height, tree, n[0], n[1]],
        &[&body],
    ))
}

/// The output of one round: its block 0, the next cv, then blocks 1, 2, ... for the draws, made as they are read.
pub struct RoundOutput {
    /// The chaining value for the next round.
    pub cv: [u64; 8],
    /// The proof's key, the system byte and the round's number.
    key: Key,
    system: u8,
    round: u16,
    /// The message's count of words, and the body before j: cv, z zero words, the message.
    m: usize,
    body: Vec<u8>,
    /// The block being read, its number and the words read.
    block: u32,
    words: [u64; 8],
    at: usize,
}

/// Round i's call on cv and the open message.
pub fn round(key: &Key, system: u8, i: u16, cv: &[u64; 8], msg: &[u64]) -> RoundOutput {
    // z zero words put the message's last word and j in the last block, so that a nonce's trial is one compression.
    let m = msg.len();
    let z = match (9 + m) % 16 {
        14 => 3,
        15 => 2,
        0 => 1,
        _ => 0,
    };
    let body = [bytes_of(cv), vec![0u8; 8 * z], bytes_of(msg)].concat();
    let block0 = round_block(key, system, i, m, &body, 0);
    RoundOutput { cv: block0, key: *key, system, round: i, m, body, block: 0, words: [0; 8], at: 8 }
}

/// Block j of round i: the head u32 m, u16 i, u8 system byte, u8 0, and the body cv, z zeros, the message, u32 j.
fn round_block(key: &Key, system: u8, i: u16, m: usize, body: &[u8], j: u32) -> [u64; 8] {
    first_words(&framed(LABEL_OUTER_ROUND, &key.0, head(m as u32, i, system, 0), &[body, &j.to_le_bytes()]))
}

impl RoundOutput {
    /// The next drawn word.
    pub fn word(&mut self) -> u64 {
        if self.at == 8 {
            self.block += 1;
            self.words = round_block(&self.key, self.system, self.round, self.m, &self.body, self.block);
            self.at = 0;
        }
        self.at += 1;
        self.words[self.at - 1]
    }
}
