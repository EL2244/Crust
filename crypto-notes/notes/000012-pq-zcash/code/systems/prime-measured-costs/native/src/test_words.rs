//! Words for tests and timings.

use crate::Word;

/// Limb number i of the stream is the SplitMix64 finalizer of i + 1.
pub struct TestWords {
    next: u64,
    zero_bits: u32,
}

impl TestWords {
    /// The stream from word number `first`, with the top `zero_bits` bits of each word cleared.
    pub fn new(first: u64, zero_bits: u32) -> TestWords {
        TestWords { next: 4 * first, zero_bits }
    }

    pub fn limb(&mut self) -> u64 {
        self.next += 1;
        let mut x = self.next.wrapping_mul(0x9e3779b97f4a7c15);
        x = (x ^ x >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ x >> 27).wrapping_mul(0x94d049bb133111eb);
        x ^ x >> 31
    }

    pub fn word(&mut self) -> Word {
        [self.limb(), self.limb(), self.limb(), self.limb() >> self.zero_bits]
    }

    pub fn words(&mut self, n: usize) -> Vec<Word> {
        (0..n).map(|_| self.word()).collect()
    }
}
