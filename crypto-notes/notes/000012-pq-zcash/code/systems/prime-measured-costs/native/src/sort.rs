//! Sorting 32-byte words.
//!
//! An epoch's words are dealt into 2,048 buckets as they arrive, by their leading bits. At the end
//! each bucket, which fits in the cache, is sorted by counting on the next bits. A bucket is a list
//! of fixed-size pages, so the words are held once and no count is needed in advance. Words can be
//! ground to share their leading bits: a bucket that grows too large is dealt again on later bits,
//! and a comparison sort is the last resort.

use crate::arena::Arena;
use crate::Word;
use std::arch::x86_64::*;
use std::cmp::Ordering;

/// A total order on words, with the 64 bits that weigh most in it.
///
/// # Safety
/// `lead` must be a function of the word alone.
pub unsafe trait Order {
    fn lead(w: &Word) -> u64;
    fn compare(a: &Word, b: &Word) -> Ordering;
}

/// Words as little-endian integers: the order of epoch trees.
pub struct Numeric;

/// Words as strings of bytes: the order of lists.
pub struct Bytewise;

unsafe impl Order for Numeric {
    #[inline(always)]
    fn lead(w: &Word) -> u64 {
        w[3]
    }
    #[inline(always)]
    fn compare(a: &Word, b: &Word) -> Ordering {
        a[3].cmp(&b[3]).then_with(|| [a[2], a[1], a[0]].cmp(&[b[2], b[1], b[0]]))
    }
}

unsafe impl Order for Bytewise {
    #[inline(always)]
    fn lead(w: &Word) -> u64 {
        w[0].swap_bytes()
    }
    #[inline(always)]
    fn compare(a: &Word, b: &Word) -> Ordering {
        let rest = || a.map(u64::swap_bytes).cmp(&b.map(u64::swap_bytes));
        Self::lead(a).cmp(&Self::lead(b)).then_with(rest)
    }
}

/// Sorts by insertion. Quick when every word is near its place.
#[inline(always)]
pub fn insertion_sort<O: Order>(v: &mut [Word]) {
    for i in 1..v.len() {
        if O::lead(&v[i - 1]) < O::lead(&v[i]) {
            continue;
        }
        let x = v[i];
        let mut j = i;
        while j > 0 && O::compare(&x, &v[j - 1]).is_lt() {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
    }
}

/// The most words that `CountingSort` takes.
pub const SMALL: usize = u16::MAX as usize;
/// The most bits that one counting pass reads.
const MAX_DIGIT: u32 = 15;
/// A class with more words than this goes to a comparison sort.
const CROWDED: u16 = 24;

/// Sorts up to `SMALL` words that agree on some leading bits.
#[derive(Default)]
pub struct CountingSort {
    place: Vec<u16>,
}

impl CountingSort {
    /// Writes the words of `pieces`, in order, to `out`, whose length is their number. All words
    /// agree on the first `skip` bits of their lead, and `skip` is at most 64 - `MAX_DIGIT`.
    pub fn sort<O: Order>(&mut self, pieces: &[&[Word]], skip: u32, out: &mut [Word]) {
        assert!(out.len() <= SMALL && skip + MAX_DIGIT <= 64);
        // With this, no count overflows and every place lies in `out`.
        assert_eq!(pieces.iter().map(|p| p.len()).sum::<usize>(), out.len());
        let bits = (out.len().max(2).ilog2() + 2).min(MAX_DIGIT);
        let class = |w: &Word| (O::lead(w) << skip >> (64 - bits)) as usize;
        self.place.clear();
        self.place.resize(1 << bits, 0);
        let place = &mut self.place[..];
        for piece in pieces {
            for w in *piece {
                unsafe { *place.get_unchecked_mut(class(w)) += 1 };
            }
        }
        let mut total = 0usize;
        let mut largest = 0;
        for p in place.iter_mut() {
            let count = *p;
            *p = total as u16;
            total += count as usize;
            largest = largest.max(count);
        }
        for piece in pieces {
            for w in *piece {
                unsafe {
                    let p = place.get_unchecked_mut(class(w));
                    *out.get_unchecked_mut(*p as usize) = *w;
                    *p += 1;
                }
            }
        }
        if largest > CROWDED {
            let mut start = 0;
            for &end in place.iter() {
                if end - start > CROWDED {
                    out[start as usize..end as usize].sort_unstable_by(O::compare);
                }
                start = end;
            }
        }
        insertion_sort::<O>(out);
    }
}

/// Bits read by one deal, words in a page, and words written to memory at once.
const DEAL: u32 = 11;
const BUCKETS: usize = 1 << DEAL;
const PAGE: usize = 128;
const BURST: usize = 4;
/// Deals in a row before the comparison sort takes over.
const MAX_DEALS: u32 = 4;
const NONE: u32 = u32::MAX;

/// The pages, with the link from each to the next of its list.
struct Pool {
    words: Arena<Word>,
    next: Vec<u32>,
    free: u32,
}

impl Pool {
    fn take(&mut self) -> u32 {
        if self.free == NONE {
            self.next.push(NONE);
            assert!(self.next.len() * PAGE <= self.words.len(), "more words than were announced");
            return self.next.len() as u32 - 1;
        }
        let page = self.free;
        self.free = self.next[page as usize];
        self.next[page as usize] = NONE;
        page
    }

    fn give(&mut self, page: u32) {
        self.next[page as usize] = self.free;
        self.free = page;
    }
}

#[derive(Clone, Copy)]
#[repr(align(64))]
struct Burst([Word; BURST]);

/// One deal: the buckets for the bits after the first `skip`.
struct Deal {
    skip: u32,
    count: Vec<u32>,
    first: Vec<u32>,
    last: Vec<u32>,
    waiting: Vec<Burst>,
}

impl Deal {
    fn new(skip: u32) -> Deal {
        Deal {
            skip,
            count: vec![0; BUCKETS],
            first: vec![NONE; BUCKETS],
            last: vec![NONE; BUCKETS],
            waiting: vec![Burst([[0; 4]; BURST]); BUCKETS],
        }
    }

    #[inline(always)]
    fn push(&mut self, pool: &mut Pool, w: &Word) {
        let b = (Numeric::lead(w) << self.skip >> (64 - DEAL)) as usize;
        unsafe {
            let count = self.count.get_unchecked_mut(b);
            let slot = *count as usize % BURST;
            *count += 1;
            self.waiting.get_unchecked_mut(b).0[slot] = *w;
            if slot == BURST - 1 {
                self.flush(pool, b);
            }
        }
    }

    /// Writes the waiting words of bucket `b` to its last page, past the cache.
    #[inline(always)]
    fn flush(&mut self, pool: &mut Pool, b: usize) {
        let offset = (self.count[b] as usize - 1) % PAGE / BURST * BURST;
        if offset == 0 {
            let page = pool.take();
            match self.last[b] {
                NONE => self.first[b] = page,
                last => pool.next[last as usize] = page,
            }
            self.last[b] = page;
        }
        let to = &mut pool.words[self.last[b] as usize * PAGE + offset..][..BURST];
        let to = to.as_mut_ptr() as *mut __m512i;
        let from = self.waiting[b].0.as_ptr() as *const __m512i;
        for i in 0..BURST / 2 {
            unsafe { _mm512_stream_si512(to.add(i), _mm512_load_si512(from.add(i))) };
        }
    }

    /// The pages of bucket `b`, each with the number of words that it holds.
    fn pages(&self, pool: &Pool, b: usize, list: &mut Vec<(u32, usize)>) {
        list.clear();
        let mut page = self.first[b];
        let mut left = self.count[b] as usize;
        while left > 0 {
            list.push((page, left.min(PAGE)));
            left -= left.min(PAGE);
            page = pool.next[page as usize];
        }
    }

    /// Hands the words to `sink` in order, a bucket at a time, and frees their pages.
    fn drain(&mut self, pool: &mut Pool, work: &mut Work, sink: &mut dyn FnMut(&[Word])) {
        for b in 0..BUCKETS {
            if self.count[b] as usize % BURST != 0 {
                self.flush(pool, b);
            }
        }
        unsafe { _mm_sfence() };
        let skip = self.skip + DEAL;
        let mut list = Vec::new();
        for b in 0..BUCKETS {
            let n = self.count[b] as usize;
            self.pages(pool, b, &mut list);
            let piece = |&(page, len): &(u32, usize)| &pool.words[page as usize * PAGE..][..len];
            if n <= SMALL {
                let out = &mut work.sorted[..n];
                work.counting.sort::<Numeric>(&list.iter().map(piece).collect::<Vec<_>>(), skip, out);
                sink(out);
                list.iter().for_each(|p| pool.give(p.0));
            } else if skip < MAX_DEALS * DEAL {
                let mut inner = Deal::new(skip);
                let mut copy = [[0; 4]; PAGE];
                for &(page, len) in &list {
                    copy[..len].copy_from_slice(&pool.words[page as usize * PAGE..][..len]);
                    pool.give(page);
                    copy[..len].iter().for_each(|w| inner.push(pool, w));
                }
                inner.drain(pool, work, sink);
            } else {
                let mut all: Vec<Word> = list.iter().flat_map(piece).copied().collect();
                all.sort_unstable_by(Numeric::compare);
                sink(&all);
                list.iter().for_each(|p| pool.give(p.0));
            }
        }
    }
}

struct Work {
    counting: CountingSort,
    sorted: Arena<Word>,
}

/// Sorts an epoch's words as integers.
pub struct EpochSort {
    pool: Pool,
    deal: Deal,
    work: Work,
}

impl EpochSort {
    /// Makes room for up to `capacity` words.
    pub fn new(capacity: usize) -> EpochSort {
        let spare = (MAX_DEALS as usize * BUCKETS + 1) * PAGE;
        EpochSort {
            pool: Pool { words: Arena::new(capacity + spare), next: Vec::new(), free: NONE },
            deal: Deal::new(0),
            work: Work { counting: CountingSort::default(), sorted: Arena::new(SMALL) },
        }
    }

    /// Takes more words.
    pub fn push(&mut self, words: &[Word]) {
        for w in words {
            self.deal.push(&mut self.pool, w);
        }
    }

    /// Hands all the words to `sink` in ascending order, in pieces, and is empty again.
    pub fn drain(&mut self, sink: &mut dyn FnMut(&[Word])) {
        self.deal.drain(&mut self.pool, &mut self.work, sink);
        self.deal = Deal::new(0);
        self.pool.next.clear();
        self.pool.free = NONE;
    }

}

impl Drop for EpochSort {
    /// Writes that went past the cache must end before the memory is freed.
    fn drop(&mut self) {
        unsafe { _mm_sfence() };
    }
}
