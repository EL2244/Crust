//! The pieces of the held seeds, for sources whose forms the caller computes itself.
use crate::Set;
use crate::ext::Block;
use crate::ext::Cipher;
use crate::ext::Sink;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::Long;
use crate::lanes;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::long::aes;
use crate::program::Use;
use zeroize::Zeroize;

/// Runs of fewer blocks are encrypted together.
const SHORT: usize = 32;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 15;

/// The streams release of all held seeds under one name. read and fill run once for each set, so the drop wipes the
/// stack for all of them. It reaches 32 KiB below its frame, and the caller wipes what lies elsewhere.
pub struct Pieces {
    long: Long,
    sets: Vec<Set>,
    streams: Vec<Kappa>,
    reader: Box<Reader>,
    numbers: Vec<Block>,
    blocks: Vec<Block>,
    runs: Vec<(usize, usize)>,
}

impl Drop for Pieces {
    fn drop(&mut self) {
        ct::wiped!(STACK, {
            self.streams.zeroize();
            self.blocks.zeroize();
        })
    }
}

/// Words that take a run from place from on.
struct Words {
    out: Vec<u64>,
    from: usize,
}

impl Sink for Words {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let to = &mut self.out[self.from + 2 * at..][..bytes.len() / 8];
        for i in 0..to.len() {
            to[i] = lanes::word(bytes, i);
        }
    }
}

/// Blocks that take a run from block from on.
struct Blocks {
    out: Vec<Block>,
    from: usize,
}

impl Sink for Blocks {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        self.out[self.from + at..][..bytes.len() / 16].as_flattened_mut().copy_from_slice(bytes);
    }
}

/// Appends the numbers of count blocks from first on.
fn number(numbers: &mut Vec<Block>, first: usize, count: usize) {
    for b in first..first + count {
        numbers.push((b as u128).to_le_bytes());
    }
}

impl Pieces {
    /// The caller gives a name that serves one batch or step and no call of draw::outside, which reads the same stream,
    /// and reads each position for one value.
    pub fn new(keys: &Keys, name: &Digest) -> Pieces {
        ct::wiped!(STACK, {
            let (long, sets) = (keys.terms.long, keys.sets.clone());
            let streams = long::keys(&keys.seeds, &sets, Use::Release, &keys.name, name);
            let (numbers, blocks, runs) = (Vec::new(), Vec::new(), Vec::new());
            Pieces { long, sets, streams, reader: Box::new(Reader::new(long)), numbers, blocks, runs }
        })
    }

    /// The same on Keccak, whatever form the set-up names. The name serves no call of new either.
    #[cfg(feature = "whitened")]
    pub fn hashed(keys: &Keys, name: &Digest) -> Pieces {
        let mut out = Pieces::new(keys, name);
        (out.long, out.reader) = (Long::Keccak, Box::new(Reader::new(Long::Keccak)));
        out
    }

    /// The held sets, rising.
    pub fn sets(&self) -> &[Set] {
        &self.sets
    }

    /// Writes runs of blocks (first block, count) of the stream of set number at, one after another, as words of eight
    /// bytes. The caller wipes the words.
    pub fn read(&mut self, at: usize, runs: &[(usize, usize)], out: &mut Vec<u64>) {
        let mut words = Words { out: core::mem::take(out), from: 0 };
        if self.long == Long::Keccak {
            for i in 0..runs.len() {
                self.reader.pour(&self.streams[at], runs[i].0, runs[i].1, &mut words);
                words.from += 2 * runs[i].1;
            }
        } else {
            let cipher = aes!(self.long, self.streams[at]);
            self.long_runs(&cipher, runs, &mut words);
            self.short_runs(&cipher, runs, &mut words);
        }
        *out = words.out;
    }

    /// Writes the long runs, and lists the blocks of the short ones.
    fn long_runs(&mut self, cipher: &Cipher, runs: &[(usize, usize)], words: &mut Words) {
        self.numbers.clear();
        for i in 0..runs.len() {
            let (first, count) = runs[i];
            if count >= SHORT {
                cipher.pour(first as u64, count, words);
            } else {
                number(&mut self.numbers, first, count);
            }
            words.from += 2 * count;
        }
    }

    /// Encrypts the listed blocks, and writes the short runs.
    fn short_runs(&mut self, cipher: &Cipher, runs: &[(usize, usize)], words: &mut Words) {
        let (len, mut from) = (self.numbers.len(), 0);
        if self.blocks.len() < len {
            self.blocks.zeroize();
            self.blocks = vec![[0; 16]; 2 * len];
        }
        cipher.encrypt(&self.numbers, &mut self.blocks[..len]);
        words.from = 0;
        for i in 0..runs.len() {
            let count = runs[i].1;
            if count < SHORT {
                words.take(0, self.blocks[from..from + count].as_flattened());
                from += count;
            }
            words.from += 2 * count;
        }
    }

    /// Names runs that fill reads, until the next call of fix or read.
    pub fn fix(&mut self, runs: &[(usize, usize)]) {
        self.numbers.clear();
        for i in 0..runs.len() {
            number(&mut self.numbers, runs[i].0, runs[i].1);
        }
        self.blocks.zeroize();
        (self.blocks, self.runs) = (vec![[0; 16]; self.numbers.len()], runs.to_vec());
    }

    /// Reads these runs of the stream of set number at, one after another.
    pub fn fill(&mut self, at: usize) {
        if aes!(self.long) {
            let len = self.numbers.len();
            aes!(self.long, self.streams[at]).encrypt(&self.numbers, &mut self.blocks[..len]);
        } else {
            let mut blocks = Blocks { out: core::mem::take(&mut self.blocks), from: 0 };
            for i in 0..self.runs.len() {
                let (first, count) = self.runs[i];
                self.reader.pour(&self.streams[at], first, count, &mut blocks);
                blocks.from += count;
            }
            self.blocks = blocks.out;
        }
    }

    /// What fill has read. It follows fill, with no call of fix or read between.
    pub fn filled(&self) -> &[u8] {
        self.blocks[..self.numbers.len()].as_flattened()
    }

    /// The residue modulo q that takes the place of a refused string of four bytes with this number in the stream.
    pub fn spare(&self, at: usize, string: usize) -> u32 {
        ct::wiped!(STACK, { long::spare(self.long, &self.streams[at], string, false) })
    }

    /// The first of the 16 spares under room, or 0, for a refused string of eight bytes that starts at this string of
    /// four bytes.
    pub fn spare_under(&self, at: usize, string: usize, room: u64) -> u64 {
        ct::wiped!(STACK, { long::spare_under(self.long, &self.streams[at], string, room) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::{Terms, deal};

    #[test]
    fn runs_follow_the_streams() {
        for long in long::tests::FORMS {
            let terms = Terms { n: 4, f: 1, holders: [0; 64], long, slots: 2 };
            let keys = deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(2);
            let (mut pieces, runs) =
                (Pieces::new(&keys, &[5; 64]), [(7, 3), (1 << 34, 100), (66, 5), (0, 32)]);
            let streams = long::keys(&keys.seeds, &keys.sets, Use::Release, &keys.name, &[5; 64]);
            for at in 0..3 {
                let mut got = vec![0; 280];
                pieces.read(at, &runs, &mut got);
                let all = runs.iter().flat_map(|r| long::tests::plain(long, &streams[at], r.0, r.1));
                let want: Vec<u8> = all.flatten().collect();
                assert!(got.iter().flat_map(|w| w.to_le_bytes()).eq(want.clone()));
                pieces.fix(&runs);
                for _ in 0..2 {
                    pieces.fill(at);
                    assert!(pieces.filled() == want);
                }
            }
        }
    }

    #[cfg(feature = "whitened")]
    #[test]
    fn hashed_pieces_follow_keccak() {
        let terms = Terms { n: 4, f: 1, holders: [0; 64], long: Long::Whitened, slots: 2 };
        let mut keys = deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(2);
        keys.seeds[0] = keys.seeds[1];
        let (mut pieces, mut got) = (Pieces::hashed(&keys, &[5; 64]), vec![0; 200]);
        assert!(pieces.streams[0] != pieces.streams[1]);
        let key = long::keys(&keys.seeds, &keys.sets, Use::Release, &keys.name, &[5; 64])[1];
        pieces.read(1, &[(7, 100)], &mut got);
        let want = long::tests::plain(Long::Keccak, &key, 7, 100);
        assert!(got.iter().flat_map(|w| w.to_le_bytes()).eq(want.into_iter().flatten()));
        assert_eq!(pieces.spare_under(1, 9, 1 << 63), long::spare_under(Long::Keccak, &key, 9, 1 << 63));
    }
}
