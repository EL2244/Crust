//! Draws modulo Q from several streams side by side. Each gives the values that Zq::fill reads from it alone.
use super::{Zq, keep};
use crate::lanes::{LANES, Sponges, soak};
use mldsa::keccak::keccak_p;
use zeroize::{Zeroize, Zeroizing};

/// A sponge of cSHAKE256 that has taken its input.
pub struct Start([u64; 25]);

impl Drop for Start {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Appends encode_string of SP 800-185, for a string of under 2^29 bytes.
fn string(out: &mut Vec<u8>, s: &[u8]) {
    let (bits, mut size) = ((8 * s.len() as u32).to_be_bytes(), 1);
    while size < 4 && (8 * s.len()) >> (8 * size) != 0 {
        size += 1;
    }
    out.push(size as u8);
    out.extend_from_slice(&bits[4 - size..]);
    out.extend_from_slice(s);
}

/// Appends the parts from this one on as strings.
fn strings(out: &mut Vec<u8>, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        string(out, parts[from]);
        strings(out, parts, from + 1);
    }
}

/// Room for these strings.
fn room(parts: &[&[u8]], from: usize) -> usize {
    if from < parts.len() { parts[from].len() + 5 + room(parts, from + 1) } else { 0 }
}

/// Appends bytepad of two strings, or of the first alone.
fn padded(out: &mut Vec<u8>, first: &[u8], second: Option<&[u8]>) {
    out.extend_from_slice(&[1, 136]);
    string(out, first);
    if let Some(second) = second {
        string(out, second);
    }
    out.resize(out.len().div_ceil(136) * 136, 0);
}

/// Appends the block of the key, if there is one.
fn keyed(out: &mut Vec<u8>, key: Option<&[u8; 32]>) {
    if let Some(key) = key {
        padded(out, key, None);
    }
}

/// Appends what ends the input: right_encode(0) under a key, and the suffix.
fn ended(out: &mut Vec<u8>, keyed: bool) {
    if keyed {
        out.extend_from_slice(&[0, 1]);
    }
    out.push(0x04);
}

impl Start {
    /// cSHAKE256 under a label, or KMACXOF256 if a key is given, on a first part and further parts as strings.
    pub fn new(key: Option<&[u8; 32]>, label: &str, first: &[u8], parts: &[&[u8]]) -> Start {
        let room = 4 * 136 + label.len() + first.len() + room(parts, 0);
        let mut bytes = Zeroizing::new(Vec::with_capacity(room));
        padded(&mut bytes, if key.is_some() { b"KMAC" } else { b"" }, Some(label.as_bytes()));
        keyed(&mut bytes, key);
        string(&mut bytes, first);
        strings(&mut bytes, parts, 0);
        ended(&mut bytes, key.is_some());
        let blocks = bytes.len().div_ceil(136);
        bytes.resize(136 * blocks, 0);
        bytes[136 * blocks - 1] ^= 0x80;
        Start::after(&bytes)
    }

    /// The state after whole blocks, before the last permutation.
    fn after(bytes: &[u8]) -> Start {
        let mut state = Start([0; 25]);
        for block in 0..bytes.len() / 136 {
            if block > 0 {
                keccak_p(&mut state.0, 24);
            }
            soak(&mut state.0, bytes, block);
        }
        state
    }
}

/// Stream l fills out from l count on with count values, for up to LANES streams.
pub fn fill(starts: &[Start], count: usize, out: &mut [Zq]) {
    let (mut sponges, mut done) = (Sponges::<LANES>::empty(), [0; LANES]);
    let (mut bytes, mut eight, mut left) = ([0u8; 136], [Zq::ZERO; 8], starts.len() * count);
    for l in 0..starts.len() {
        for w in 0..25 {
            sponges.state[w][l] = starts[l].0[w];
        }
    }
    while left > 0 {
        sponges.whole();
        for l in 0..starts.len() {
            for w in 0..17 {
                bytes[8 * w..8 * w + 8].copy_from_slice(&sponges.state[w][l].to_le_bytes());
            }
            let (kept, due, at) = (keep(&bytes, &mut eight, 0), count - done[l], l * count + done[l]);
            let taken = if kept < due { kept } else { due };
            out[at..at + taken].copy_from_slice(&eight[..taken]);
            done[l] += taken;
            left -= taken;
        }
    }
    bytes.zeroize();
    eight.zeroize();
}
