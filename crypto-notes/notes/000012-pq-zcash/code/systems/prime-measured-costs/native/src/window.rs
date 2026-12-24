//! The set of one epoch's words: a log of the words, and an index into it.

use crate::arena::Arena;
use crate::Word;
use std::arch::x86_64::*;

/// Entries in a line of the index, and the mean number at which the index grows.
const SLOTS: usize = 10;
const FULL: usize = 8;
/// The mean number in an epoch of the expected size.
const PLANNED: usize = 7;

/// One cache line: short fingerprints, and the places in the log that they stand for.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line {
    print: [u16; SLOTS],
    count: u32,
    place: [u32; SLOTS],
}

// Integers, with no padding between them.
unsafe impl prover::pcs::Plain for Line {}

/// A secret key of the validator, so that nobody can aim words at one line.
#[derive(Clone, Copy)]
pub struct Scatter(pub [u64; 6]);

impl Scatter {
    #[inline(always)]
    pub fn hash(&self, w: &Word) -> u64 {
        let k = &self.0;
        let product = |i: usize| w[i].wrapping_add(k[i]) as u128 * w[i + 1].wrapping_add(k[i + 1]) as u128;
        let sum = product(0).wrapping_add(product(2));
        let low = (sum as u64).wrapping_mul(k[4] | 1);
        low.wrapping_add(((sum >> 64) as u64).wrapping_mul(k[5] | 1))
    }
}

pub struct EpochSet {
    scatter: Scatter,
    log: Arena<Word>,
    len: usize,
    lines: Arena<Line>,
}

impl EpochSet {
    /// An empty set that holds up to `most` words and is sized for `expected`.
    pub fn new(scatter: Scatter, expected: usize, most: usize) -> EpochSet {
        EpochSet { scatter, log: Arena::new(most), len: 0, lines: Arena::new(expected / PLANNED + 1) }
    }

    /// The words, in the order in which they came.
    pub fn words(&self) -> &[Word] {
        &self.log[..self.len]
    }

    /// Bytes held by the log and by the index.
    pub fn bytes(&self) -> (usize, usize) {
        (32 * self.len, 64 * self.lines.len())
    }

    #[inline(always)]
    fn home(&self, hash: u64) -> usize {
        (hash as u128 * self.lines.len() as u128 >> 64) as usize
    }

    #[inline(always)]
    fn after(&self, line: usize) -> usize {
        if line + 1 == self.lines.len() { 0 } else { line + 1 }
    }

    /// Starts to fetch the line for a hash, and the line after it.
    #[inline(always)]
    pub fn prefetch(&self, hash: u64) {
        let line = self.lines.as_ptr().wrapping_add(self.home(hash));
        unsafe {
            _mm_prefetch::<_MM_HINT_T0>(line.cast());
            _mm_prefetch::<_MM_HINT_T0>(line.wrapping_add(1).cast());
        }
    }

    /// The first line with room on the word's way, or nothing if the word is in the set.
    #[inline(always)]
    fn room(&self, w: &Word, hash: u64) -> Option<usize> {
        let print = unsafe { _mm256_set1_epi16((hash >> 8) as i16) };
        let mut at = self.home(hash);
        loop {
            let line = &self.lines[at];
            let used = (1 << line.count) - 1;
            let prints = unsafe { _mm256_load_si256((line as *const Line).cast()) };
            let mut hits = unsafe { _mm256_mask_cmpeq_epi16_mask(used, prints, print) };
            while hits != 0 {
                if self.log[line.place[hits.trailing_zeros() as usize] as usize] == *w {
                    return None;
                }
                hits &= hits - 1;
            }
            if (line.count as usize) < SLOTS {
                return Some(at);
            }
            at = self.after(at);
        }
    }

    #[inline(always)]
    pub fn contains(&self, w: &Word, hash: u64) -> bool {
        self.room(w, hash).is_none()
    }

    /// Adds the word, unless it is there already.
    #[inline(always)]
    pub fn insert(&mut self, w: &Word, hash: u64) -> bool {
        if self.len >= FULL * self.lines.len() {
            self.grow();
        }
        let Some(at) = self.room(w, hash) else { return false };
        let line = &mut self.lines[at];
        line.print[line.count as usize] = (hash >> 8) as u16;
        line.place[line.count as usize] = self.len as u32;
        line.count += 1;
        self.log[self.len] = *w;
        self.len += 1;
        true
    }

    /// Drops the newest words, so that `len` remain. The newest entry is the last of its line.
    pub fn truncate(&mut self, len: usize) {
        while self.len > len {
            self.len -= 1;
            let mut at = self.home(self.scatter.hash(&self.log[self.len]));
            while self.lines[at].place[self.lines[at].count as usize - 1] != self.len as u32 {
                at = self.after(at);
            }
            self.lines[at].count -= 1;
        }
    }

    fn grow(&mut self) {
        self.lines = Arena::new(2 * self.lines.len());
        for i in 0..std::mem::take(&mut self.len) {
            let w = self.log[i];
            self.insert(&w, self.scatter.hash(&w));
        }
    }
}
