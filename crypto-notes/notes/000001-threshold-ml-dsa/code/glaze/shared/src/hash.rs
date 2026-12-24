//! The hash that the proof treats as a random oracle: cSHAKE256 under one label for each use, on parts that carry
//! their lengths.
use crate::field::Fe;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;

/// A digest, root or name.
pub type Digest = [u8; 64];
/// A seed or a pair key.
pub type Seed = [u8; 32];

/// Absorbs the parts from one on, each with its length. No call of the crate has more than a dozen parts.
fn absorb(x: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        x.absorb_string(parts[from]);
        absorb(x, parts, from + 1);
    }
}

/// The same for all of a list of owned parts.
fn absorb_all(x: &mut Xof, parts: &[Vec<u8>]) {
    for i in 0..parts.len() {
        x.absorb_string(&parts[i]);
    }
}

/// The output for a label and a list of parts.
pub fn xof(label: &str, parts: &[&[u8]]) -> Stream {
    let mut x = Xof::labelled(label.as_bytes());
    absorb(&mut x, parts, 0);
    x.finish()
}

/// The same for two lists of parts, one after the other.
pub fn xof_two(label: &str, parts: &[&[u8]], more: &[Vec<u8>]) -> Stream {
    let mut x = Xof::labelled(label.as_bytes());
    absorb(&mut x, parts, 0);
    absorb_all(&mut x, more);
    x.finish()
}

/// The first N bytes of the output.
pub fn bytes<const N: usize>(label: &str, parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0u8; N];
    xof(label, parts).squeeze(&mut out);
    out
}

/// The first 64 bytes of the output.
pub fn digest(label: &str, parts: &[&[u8]]) -> Digest {
    bytes::<64>(label, parts)
}

/// The next field value of a stream, from 32 bytes.
pub fn field(s: &mut Stream) -> Fe {
    let mut b = [0u8; 32];
    s.squeeze(&mut b);
    Fe::of_stream(&b)
}

/// A number of a party, place, block or attempt, in two bytes.
pub fn number(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}
