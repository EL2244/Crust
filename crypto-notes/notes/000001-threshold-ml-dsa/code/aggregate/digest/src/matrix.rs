//! The public matrix of a key, read from a hash of the key's address.
use crate::ext;
use crate::ring::{self, P, Poly};
use alloc::boxed::Box;

/// The bytes of an address's stream: 9,656 draws of 6 bytes.
pub const STREAM_BYTES: usize = 57936;
const DRAWS: usize = 9656;
/// The coefficients of a matrix: 18 rows, 2 columns and 256 coefficients an entry.
const VALUES: usize = 9216;
const LOW: u64 = 1 << 46;
const LABEL: [u8; 16] = *b"aggregate/matrix";

/// The hash output at an address.
pub type Stream = [u8; STREAM_BYTES];

/// A matrix of 18 rows and 2 columns over R_P. Rows 0 to 15 are G, and rows 16 and 17 are G'.
#[derive(Clone)]
pub struct KeyMatrix {
    /// Entry (t, c) stands at place 2 t + c.
    pub(crate) entries: Box<[Poly; 36]>,
}

impl KeyMatrix {
    /// The zero matrix, from which a sum of matrices starts.
    pub fn zero() -> Self {
        Self { entries: Box::new([[0; 256]; 36]) }
    }

    /// The entries, with entry (t, c) at place 2 t + c.
    pub fn entries(&self) -> &[[u64; 256]; 36] {
        &self.entries
    }

    /// Adds another matrix. The decoder reads the sum of the signers' matrices.
    pub fn add(&mut self, other: &Self) {
        for i in 0..36 {
            ring::add_to(&mut self.entries[i], &other.entries[i]);
        }
    }
}

/// The address of a public key: the first 8 bytes of tr = H(pk, 64).
pub fn address(pk: &[u8]) -> [u8; 8] {
    let tr = mldsa::hash::tr(pk);
    [tr[0], tr[1], tr[2], tr[3], tr[4], tr[5], tr[6], tr[7]]
}

/// The input of block j: the label in 64 bytes, 64 zero bytes, j, the count 1 of words that follow, and the
/// address.
fn frame(address: &[u8; 8], j: u32) -> [u8; 144] {
    let mut y = [0; 144];
    for i in 0..16 {
        y[i] = LABEL[i];
    }
    for i in 0..4 {
        y[128 + i] = (j >> (8 * i)) as u8;
    }
    y[132] = 1;
    for i in 0..8 {
        y[136 + i] = address[i];
    }
    y
}

/// The stream of an address: blocks of SHA-512 under a counter, which a security proof models as a random
/// oracle.
pub fn stream(address: &[u8; 8]) -> Stream {
    let mut x = [0; STREAM_BYTES];
    let mut block = [0; 64];
    for i in 0..STREAM_BYTES {
        if i % 64 == 0 {
            block = ext::sha512(&frame(address, (i / 64) as u32));
        }
        x[i] = block[i % 64];
    }
    x
}

/// Draw i: six bytes, low end first.
fn draw(x: &Stream, i: usize) -> u64 {
    let mut d: u64 = 0;
    for b in 0..6 {
        d += (x[6 * i + b] as u64) << (8 * b);
    }
    d
}

fn put(x: &mut Stream, i: usize, d: u64) {
    for b in 0..6 {
        x[6 * i + b] = (d >> (8 * b)) as u8;
    }
}

/// The matrix that a stream gives: its draws mod 2^46 that lie below P, in order. A stream that keeps fewer
/// than 9,216 draws gives none. For a uniform stream this has a chance below 2^-250.
pub fn matrix_of(x: &Stream) -> Option<KeyMatrix> {
    let mut m = KeyMatrix::zero();
    let mut kept = 0;
    for i in 0..DRAWS {
        let v = draw(x, i) % LOW;
        if v < P && kept < VALUES {
            m.entries[kept / 256][kept % 256] = v;
            kept += 1;
        }
    }
    if kept < VALUES { None } else { Some(m) }
}

/// Writes m over the low 46 bits of the first kept draws.
fn overwrite(x: &mut Stream, m: &KeyMatrix) {
    let mut kept = 0;
    for i in 0..DRAWS {
        let d = draw(x, i);
        if d % LOW < P && kept < VALUES {
            put(x, i, d / LOW * LOW + m.entries[kept / 256][kept % 256]);
            kept += 1;
        }
    }
}

/// Writes m into the stream, so that the stream gives m. A stream with no matrix stays. A security proof
/// programs the random oracle in this way; no honest party does.
pub fn plant(x: &mut Stream, m: &KeyMatrix) {
    if matrix_of(x).is_some() {
        overwrite(x, m);
    }
}
