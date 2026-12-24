//! The random bytes of one masked proof, and the hedge against repeated bytes.
//!
//! An attempt reads a tape (t0, t1) from the system, and uses the draws
//! t1 + F(2, in, t0 + F(1, in, t1)), where `in` is all else that it reads. F is keyed BLAKE3: the
//! input is hashed once under the prover's key, and the result keys the two calls.

use prime_rows::circuits::small_shape;
use std::arch::x86_64::{_rdrand64_step, _rdseed64_step};

/// Bytes that a proof of the mergeable shape draws, and the bytes of its table.
pub struct Sizes {
    /// The random first positions of each row.
    pub zone: usize,
    /// One more row, with an element of GF(2^192) at each position.
    pub mask_row: usize,
    /// A salt for each column, and the key that mixes the salts in.
    pub salts: usize,
    pub salt_key: usize,
    /// The table outside the zone, which bounds the witness.
    pub table: usize,
}

impl Sizes {
    pub fn mergeable() -> Sizes {
        let shape = small_shape();
        let zone = 8 * shape.zb() * shape.words();
        Sizes {
            zone,
            mask_row: 24 * shape.dim(0),
            salts: 8 * shape.ns * (shape.lv[0].t << shape.lv[0].d),
            salt_key: 8 * shape.nkey(),
            table: 8 * shape.rows * shape.dim(0) - zone,
        }
    }

    pub fn draws(&self) -> usize {
        self.zone + self.mask_row + self.salts + self.salt_key
    }
}

/// Fills `out` from the operating system's generator.
pub fn from_system(out: &mut [u8]) {
    let mut done = 0;
    while done < out.len() {
        let got = unsafe { libc::getrandom(out[done..].as_mut_ptr().cast(), out.len() - done, 0) };
        assert!(got > 0);
        done += got as usize;
    }
}

/// Fills `out` from the processor's generator.
pub fn from_rdrand(out: &mut [u64]) {
    for x in out {
        while unsafe { _rdrand64_step(x) } == 0 {}
    }
}

/// Fills `out` from the processor's entropy source.
pub fn from_rdseed(out: &mut [u64]) {
    for x in out {
        while unsafe { _rdseed64_step(x) } == 0 {}
    }
}

/// Turns the tape `t1` into the draws.
pub fn hedge(key: &[u8; 32], input: &[u8], t0: &[u8; 32], t1: &mut [u8]) {
    let bound = blake3::keyed_hash(key, input);
    let call = |number: u8| {
        let mut hasher = blake3::Hasher::new_keyed(bound.as_bytes());
        hasher.update(&[number]);
        hasher
    };
    let inner = call(1).update(t1).finalize();
    let mixed: [u8; 32] = std::array::from_fn(|i| t0[i] ^ inner.as_bytes()[i]);
    let mut stream = call(2).update(&mixed).finalize_xof();
    let mut pad = [0; 1 << 14];
    for piece in t1.chunks_mut(pad.len()) {
        stream.fill(&mut pad[..piece.len()]);
        piece.iter_mut().zip(&pad).for_each(|(x, y)| *x ^= y);
    }
}
