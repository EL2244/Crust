//! A search of memory for secrets, shared by the tests of erasure: an allocator that reads each block that watched
//! code frees, and readers of dead stack and of all memory of the process.
#![allow(dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// The bytes of dead stack that are read, more than a round uses.
pub const DEPTH: usize = 1 << 20;

/// Secrets in forms that are no copy: points as sets of bits, and seeds and keys in pieces of eight bytes with each
/// bit turned.
pub struct Sought {
    /// The points of the run, those that keys keep after it, and the last values of lists.
    points: [Vec<u64>; 3],
    pub pieces: Vec<u64>,
    /// The first pieces go early, and the pieces up to run go with the run. Keys keep those up to kept. The test
    /// holds the rest itself, so they are sought in freed blocks alone.
    pub early: usize,
    pub run: usize,
    pub kept: usize,
}

impl Sought {
    pub fn new() -> Sought {
        Sought { points: [(); 3].map(|_| vec![0; 1 << 17]), pieces: Vec::new(), early: 0, run: 0, kept: 0 }
    }

    pub fn point(&mut self, values: &[u32]) {
        values.iter().for_each(|&v| self.points[0][v as usize / 64] |= 1 << (v % 64));
    }

    pub fn kept_point(&mut self, values: &[u32]) {
        values.iter().for_each(|&v| self.points[1][v as usize / 64] |= 1 << (v % 64));
    }

    /// Notes the last value of a list, which a short list that a loop fills again and again holds at its end.
    pub fn last(&mut self, values: &[u32]) {
        values.last().into_iter().for_each(|&v| self.points[2][v as usize / 64] |= 1 << (v % 64));
    }

    /// Strikes points that have been opened.
    pub fn public(&mut self, values: &[u32]) {
        values.iter().for_each(|&v| self.points[0][v as usize / 64] &= !(1 << (v % 64)));
    }

    pub fn string(&mut self, bytes: &[u8]) {
        self.pieces.extend(bytes.as_chunks::<8>().0.iter().map(|c| !u64::from_le_bytes(*c)));
    }

    /// Whether 8 of 16 words in a row are points, or 8 words in a row at steps of 8. Words below 2^16, such as the
    /// high halves of addresses, do not count, nor does the low half before such a high half. Chance gives a hit at
    /// under one place in 10^8.
    fn points_in(&self, bytes: &[u8], kept: bool) -> bool {
        let (mut near, mut apart) = (0u16, [0u8; 8]);
        let set = |v: usize| self.points[0][v / 64] | if kept { self.points[1][v / 64] } else { 0 };
        let words = bytes.as_chunks::<4>().0;
        let high =
            |i: usize| words.get(i).is_some_and(|w| (0x5000..0x8000).contains(&u32::from_le_bytes(*w)));
        words.iter().enumerate().any(|(i, w)| {
            let v = u32::from_le_bytes(*w) as usize;
            let hit =
                v >> 16 != 0 && v >> 23 == 0 && set(v) >> (v % 64) & 1 == 1 && !(i % 2 == 0 && high(i + 1));
            near = near << 1 | hit as u16;
            apart[i % 8] = apart[i % 8] << 1 | hit as u8;
            near.count_ones() >= 8 || apart[i % 8] == 0xff
        })
    }

    /// Whether one of the first count pieces stands at any place.
    fn pieces_in(&self, bytes: &[u8], count: usize) -> bool {
        let mut first = [false; 256];
        self.pieces[..count].iter().for_each(|&p| first[p as u8 as usize] = true);
        let turned = |w: &[u8]| !u64::from_le_bytes(w.try_into().unwrap());
        bytes.windows(8).any(|w| first[!w[0] as usize] && self.pieces[..count].contains(&turned(w)))
    }

    /// Whether a block of under eight words holds a last value, and nothing else but zeros.
    fn short_list(&self, bytes: &[u8]) -> bool {
        let mut words = bytes.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w) as usize);
        let last = |v: usize| v >> 23 == 0 && self.points[2][v / 64] >> (v % 64) & 1 == 1;
        bytes.len() < 32 && words.clone().any(|v| v != 0) && words.all(|v| v == 0 || last(v))
    }

    fn any_in(&self, bytes: &[u8], count: usize) -> bool {
        self.points_in(bytes, true) || self.pieces_in(bytes, count)
    }
}

pub static SOUGHT: OnceLock<Sought> = OnceLock::new();
/// The blocks that watched code freed with a secret in them.
pub static FREED: AtomicUsize = AtomicUsize::new(0);
/// Until the secrets are known, the live blocks of words that a noted thread made in one of these sizes.
pub static SIZES: OnceLock<Vec<usize>> = OnceLock::new();
static LIVE: [(AtomicUsize, AtomicUsize); 64] = [const { (AtomicUsize::new(0), AtomicUsize::new(0)) }; 64];
thread_local! {
    static WATCHED: Cell<bool> = const { Cell::new(false) };
    pub static NOTED: Cell<bool> = const { Cell::new(false) };
}

/// An allocator that counts the blocks that watched code frees with a secret in them. It then clears every block, so
/// that the search of memory reads live blocks alone. A block that grows always moves.
struct Search;

#[global_allocator]
static SEARCH: Search = Search;

// SAFETY: calls pass their arguments to System. Unset bytes of a block are read too, outside Rust's rules.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if let (Ok(true), None, Some(sizes)) = (NOTED.try_with(Cell::get), SOUGHT.get(), SIZES.get())
            && layout.align() == 4
            && sizes.contains(&layout.size())
        {
            let free = |s: &&(AtomicUsize, AtomicUsize)| s.0.load(Relaxed) == 0;
            let slot = LIVE.iter().find(free).unwrap_or_else(|| std::process::abort());
            slot.0.store(block as usize, Relaxed);
            slot.1.store(layout.size(), Relaxed);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let bytes = unsafe { std::slice::from_raw_parts_mut(block, layout.size()) };
        match (WATCHED.try_with(Cell::get), SOUGHT.get()) {
            (Ok(true), Some(sought)) => {
                let found = sought.short_list(bytes) || sought.any_in(bytes, sought.pieces.len());
                FREED.fetch_add(found as usize, Relaxed);
            }
            (_, None) => {
                let held = LIVE.iter().filter(|s| s.0.load(Relaxed) == block as usize);
                held.for_each(|s| s.0.store(0, Relaxed));
            }
            _ => {}
        }
        bytes.fill(0);
        black_box(bytes);
        unsafe { System.dealloc(block, layout) }
    }
}

/// The first words, up to most, of each noted block that is live. The noted thread waits meanwhile.
pub fn noted(most: usize) -> Vec<Vec<u32>> {
    let (memory, mut blocks) = (std::fs::File::open("/proc/self/mem").unwrap(), Vec::new());
    for (at, len) in LIVE.iter().map(|s| (s.0.load(Relaxed), s.1.load(Relaxed))).filter(|s| s.0 != 0) {
        let mut bytes = vec![0u8; len.min(4 * most)];
        memory.read_exact_at(&mut bytes, at as u64).unwrap();
        blocks.push(bytes.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect());
    }
    blocks
}

#[inline(never)]
pub fn below<T>(work: impl FnOnce() -> T) -> T {
    work()
}

/// Runs watched code under a pad, in whose place later frames lie, and gives the pad's address. The dead stack lies
/// below it.
#[inline(never)]
pub fn watched<T>(work: impl FnOnce() -> T) -> (T, u64) {
    let pad = black_box([0u8; 1 << 15]);
    WATCHED.set(true);
    let out = below(work);
    WATCHED.set(false);
    (out, black_box(&pad).as_ptr() as u64 & !15)
}

/// Whether a secret lies in the stack below the address.
pub fn in_dead_stack(top: u64) -> bool {
    let mut bytes = vec![0u8; DEPTH];
    std::fs::File::open("/proc/self/mem").unwrap().read_exact_at(&mut bytes, top - DEPTH as u64).unwrap();
    SOUGHT.get().is_some_and(|sought| sought.any_in(&bytes, sought.kept))
}

/// Whether writable memory holds points, and whether it holds one of the first count pieces. The points that keys
/// keep count when their pieces do.
pub fn in_memory(count: usize) -> (bool, bool) {
    let (sought, mut found) = (SOUGHT.get().unwrap(), (false, false));
    let (memory, mut page) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0u8; 1 << 16]);
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    for line in maps.lines().filter(|line| line.contains(" rw-p ")) {
        let mut ends = line.split([' ', '-']).map(|x| u64::from_str_radix(x, 16).unwrap_or(0));
        let (from, to) = (ends.next().unwrap(), ends.next().unwrap());
        for at in (from..to).step_by(page.len() - 256) {
            let read = memory.read_at(&mut page, at).unwrap_or(0);
            found.0 |= sought.points_in(&page[..read], count > sought.run);
            found.1 |= sought.pieces_in(&page[..read], count);
        }
    }
    found
}

/// Fills the stack below the caller with copies of the bytes.
#[inline(never)]
pub fn litter(bytes: &[u8; 32]) {
    let mut room = [[0u8; 32]; DEPTH / 32];
    room.fill(*bytes);
    black_box(&mut room);
}
