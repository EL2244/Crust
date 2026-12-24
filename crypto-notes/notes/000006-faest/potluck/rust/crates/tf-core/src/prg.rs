//! Randomness: the operating system's generator and an AES-CTR stream.

use crate::aes::{Aes128, last_round, ordered_round, round};
use crate::shake::tagged_hash;
use crate::{BitMatrix, Gf128, ct, tally, unroll};
use std::array::from_fn;
use std::ffi::c_int;
use std::time::UNIX_EPOCH;

unsafe extern "C" {
    fn getentropy(buffer: *mut u8, length: usize) -> c_int;
}

/// An AES key followed by a starting block, which salts the stream against multi-target search.
/// The counter never touches the last byte, so seeds that differ there never share an AES input.
pub type Seed = [u8; 32];

/// Fresh bytes from the operating system. Panics if there is no randomness: nothing is safe without it.
///
/// The system's generator can repeat when a machine is resumed from a snapshot, so its output gets a pad
/// that depends on the time. The pad's key is a separate draw. A good generator therefore still gives
/// uniform bytes, whatever the hash and the clock do.
pub fn os_random<const N: usize>() -> [u8; N] {
    let (mut bytes, mut key) = (entropy::<N>(), entropy::<32>());
    let time = UNIX_EPOCH.elapsed().unwrap_or_else(|before| before.duration());
    let mut padded: [u8; N] = tagged_hash("tf-core draw", &[&key, &time.as_nanos().to_le_bytes()]).bytes();
    padded.iter_mut().zip(&bytes).for_each(|(pad, byte)| *pad ^= byte);
    ct::wipe(&mut bytes);
    ct::wipe(&mut key);
    padded
}

/// Unlike `/dev/urandom`, this waits until the kernel's generator has been seeded.
fn entropy<const N: usize>() -> [u8; N] {
    let mut bytes = [0; N];
    for chunk in bytes.chunks_mut(256) {
        // SAFETY: `chunk` is writable for its whole length.
        assert!(unsafe { getentropy(chunk.as_mut_ptr(), chunk.len()) } == 0, "no system randomness");
    }
    bytes
}

/// The encoding of a counter as a block. Its two lowest octal digits each have a diagonal of the AES
/// state to themselves (bytes 0 and 1), and the rest lies in the other two diagonals.
#[inline(always)]
fn encode(counter: u64) -> Gf128 {
    let field =
        |start: u32, bits: u32, byte: u32| u128::from(counter >> start & ((1 << bits) - 1)) << (8 * byte);
    Gf128::new(field(0, 3, 0) | field(3, 3, 1) | field(6, 24, 2) | field(30, 24, 7) | field(54, 10, 13))
}

/// The AES state after two rounds. It is a sum of four terms, one for each diagonal of `block`.
#[inline(always)]
fn two_rounds(aes: &Aes128, block: Gf128) -> Gf128 {
    let keys = aes.round_keys();
    round(round(block ^ keys[0], keys[1]), keys[2])
}

/// AES-128 in counter mode. Every call consumes whole blocks, so holders of one seed agree only
/// if they make the same sequence of calls.
///
/// Blocks never repeat, which distinguishes `q` of them from uniform with advantage `q^2 / 2^129`.
///
/// The output is that of the full cipher, but its first two rounds are shared by 64 blocks.
pub struct Prg {
    aes: Aes128,
    salt: Gf128,
    counter: u64,
    /// The state after two rounds for the counter rounded down to a multiple of 64.
    state: Gf128,
    /// What each of the counter's two lowest octal digits adds to that state.
    by_digit: [[Gf128; 8]; 2],
}

impl Prg {
    /// The stream that `seed` determines.
    pub fn new(seed: Seed) -> Self {
        let (halves, _) = seed.as_chunks::<16>();
        let (aes, salt) = (Aes128::new(Gf128::from_bytes(halves[0])), Gf128::from_bytes(halves[1]));
        let state = two_rounds(&aes, salt);
        let by_digit =
            [1, 8].map(|unit| from_fn(|digit| state ^ two_rounds(&aes, salt ^ encode(unit * digit as u64))));
        Self { aes, salt, counter: 0, state, by_digit }
    }

    /// A stream seeded by the operating system.
    pub fn from_os() -> Self {
        Self::new(os_random())
    }

    /// The next `N` blocks. This is fastest if every call asks for a multiple of eight.
    #[inline(always)]
    pub fn blocks<const N: usize>(&mut self) -> [Gf128; N] {
        let mut blocks = [Gf128::ZERO; N];
        for blocks in blocks.chunks_mut(8) {
            let mut states = self.advance(blocks.len());
            let keys = self.aes.round_keys();
            unroll!(r in [3, 4, 5, 6, 7, 8, 9] {
                for i in 0..N.min(8) {
                    states[i] = ordered_round(states[i], keys[r]);
                }
            });
            for i in 0..blocks.len() {
                blocks[i] = last_round(states[i], keys[10]);
            }
        }
        blocks
    }

    /// The next `count` states after two rounds, followed by unused entries. Even the rare case must be
    /// inlined: an array that any call can see is kept in memory through all the rounds.
    #[inline(always)]
    fn advance(&mut self, count: usize) -> [Gf128; 8] {
        let (first, before) = (self.counter as usize % 64, self.state);
        self.counter += count as u64;
        if first + count >= 64 {
            self.state = two_rounds(&self.aes, self.salt ^ encode(self.counter & !63));
        }
        let ([low, high], mut states) = (&self.by_digit, [Gf128::ZERO; 8]);
        if first % 8 + count <= 8 {
            let (common, low) = (before ^ high[first / 8], &low[first % 8..][..count]);
            for i in 0..count {
                states[i] = common ^ low[i];
            }
        } else {
            for i in 0..8 {
                let at = first + i;
                states[i] = (if at < 64 { before } else { self.state }) ^ high[at / 8 % 8] ^ low[at % 8];
            }
        }
        states
    }

    /// A uniform field element.
    pub fn gf128(&mut self) -> Gf128 {
        self.blocks::<1>()[0]
    }

    /// Overwrites `out` with uniform bytes.
    pub fn fill(&mut self, out: &mut [u8]) {
        let (head, out) = out.split_at_mut(out.len().min(16 * (self.counter.wrapping_neg() as usize % 8)));
        let (wide, tail) = out.as_chunks_mut::<128>();
        self.fill_singly(head);
        for chunk in wide {
            for (bytes, block) in chunk.as_chunks_mut::<16>().0.iter_mut().zip(self.blocks::<8>()) {
                *bytes = block.to_bytes();
            }
        }
        self.fill_singly(tail);
    }

    fn fill_singly(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(16) {
            chunk.copy_from_slice(&self.gf128().to_bytes()[..chunk.len()]);
        }
    }

    /// `N` uniform bytes.
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        self.fill(&mut out);
        out
    }

    /// A uniform matrix.
    pub fn matrix(&mut self, rows: usize, lanes: usize) -> BitMatrix {
        let mut out = BitMatrix::zero(rows, lanes);
        self.fill(crate::bits::bytes_mut(out.words_mut()));
        out.clear_padding();
        out
    }
}

impl Drop for Prg {
    fn drop(&mut self) {
        tally::note("stream blocks", self.counter);
        ct::wipe(std::slice::from_mut(&mut self.state));
        ct::wipe(&mut self.by_digit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn system_randomness_fills_every_part_of_a_long_request() {
        let [first, second] = [(); 2].map(|_| os_random::<600>());
        assert!(first.chunks(8).zip(second.chunks(8)).all(|(a, b)| a != b));
        // The standard deviation is 35.
        assert!((2100..2700).contains(&first.iter().map(|byte| byte.count_ones()).sum::<u32>()));
    }

    #[test]
    fn no_counter_is_skipped_or_reused() {
        let (aes, salt) = (Aes128::new(Gf128::from_bytes([1; 16])), Gf128::from_bytes([2; 16]));
        for first in [0].into_iter().chain((13..64).map(|bit| (1 << bit) - 4096)) {
            let mut blocks = (first..).map(|counter| aes.encrypt([salt ^ encode(counter)])[0].to_bytes());
            let mut prg = Prg::new(from_fn(|i| 1 + i as u8 / 16));
            if first > 0 {
                prg.counter = first - 1;
                prg.gf128();
            }
            for length in 0..300 {
                let mut output = vec![0; length];
                prg.fill(&mut output);
                assert!(output.chunks(16).all(|chunk| blocks.next().unwrap().starts_with(chunk)));
                let output = [&prg.blocks::<4>()[..], &prg.blocks::<8>(), &prg.blocks::<19>()].concat();
                assert!(output.iter().all(|block| Some(block.to_bytes()) == blocks.next()));
                assert_eq!(Some(prg.bytes()), blocks.next());
            }
        }
    }

    #[test]
    fn every_bit_of_the_counter_has_its_own_place() {
        assert!((0..64).all(|bit| encode(1 << bit).to_u128().count_ones() == 1));
        assert_eq!(encode(u64::MAX).to_u128().count_ones(), 64);
        assert_eq!(encode(u64::MAX).to_bytes()[15], 0);
    }
}
