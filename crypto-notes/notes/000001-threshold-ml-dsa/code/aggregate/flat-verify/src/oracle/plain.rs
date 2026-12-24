//! The calls on whole inputs: SHA-512 of a label and a key, a head that fixes the body's length, and the body.
use crate::ext::sha512;
use crate::matrix;
#[cfg(not(feature = "gf192"))]
use crate::mldsa::KEY_BYTES;
use alloc::vec::Vec;

#[cfg(not(feature = "gf128"))]
mod keyed;
#[cfg(not(feature = "gf128"))]
pub use keyed::*;

#[cfg(not(feature = "gf192"))]
const KEYS: &[u8] = b"aggregate/flat-keys";
const NAME: &[u8] = b"aggregate/flat-name";
const PAIR: &[u8] = b"aggregate/flat-pair";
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

/// The name of a list, from tr of each key.
pub fn list_name(trs: &[u64]) -> [u64; 8] {
    call(NAME, &NO_KEY, trs.len() as u64, trs)
}
/// kd, the digest of a list of keys in its order, under the list's name.
#[cfg(not(feature = "gf192"))]
pub fn key_digest(name: &[u64; 8], list: &[[u8; KEY_BYTES]]) -> [u64; 8] {
    let mut input = begun(KEYS, name, list.len() as u64 * (KEY_BYTES / 8) as u64);
    input.extend_from_slice(list.as_flattened());
    hashed(&input)
}
/// Block j of an address's stream.
fn pair_block(address: u64, j: usize) -> [u64; 8] {
    call(PAIR, &NO_KEY, j as u64 | 1 << 32, &[address])
}
/// The words of an address's stream that its matrix reads.
pub fn pair_stream(address: u64) -> Vec<u64> {
    let mut words = Vec::new();
    for j in 0..matrix::WORDS / 8 + 1 {
        words.extend_from_slice(&pair_block(address, j))
    }
    words.truncate(matrix::WORDS);
    words
}
