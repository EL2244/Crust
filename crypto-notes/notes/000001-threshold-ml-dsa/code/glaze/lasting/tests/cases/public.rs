//! A watch on all blocks of the heap that the roles of a run free. It names the blocks of party 0 that hold more than
//! public bytes, which are those that a message, the coordinator or two other parties hold too.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// The coordinator, and whoever forms public values.
pub const ALL: usize = 31;

thread_local! {
    static WHO: Cell<Option<usize>> = const { Cell::new(None) };
    static FREED: RefCell<Vec<(usize, Vec<u8>)>> = const { RefCell::new(Vec::new()) };
}

/// Bits 32 to 47 of the addresses of all blocks so far.
static HIGH: [AtomicBool; 1 << 16] = [const { AtomicBool::new(false) }; 1 << 16];

fn high(x: u64) -> &'static AtomicBool {
    &HIGH[(x >> 32) as u16 as usize]
}

/// Bits 26 to 47 of the same.
static NEAR: [AtomicBool; 1 << 22] = [const { AtomicBool::new(false) }; 1 << 22];

fn near(x: u64) -> &'static AtomicBool {
    &NEAR[(x >> 26) as usize % NEAR.len()]
}

/// An allocator that keeps a copy of each block that a role frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        high(block.addr() as u64).store(true, Relaxed);
        near(block.addr() as u64).store(true, Relaxed);
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some(who)) = WHO.try_with(Cell::take) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push((who, bytes.to_vec())));
            }
            WHO.set(Some(who));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work of a role, or of nobody. Parties past 3 are not watched.
pub fn by<T>(who: Option<usize>, work: impl FnOnce() -> T) -> T {
    by_any(who.filter(|&x| x < 4 || x == ALL), work)
}

/// The same for all parties.
pub fn by_any<T>(who: Option<usize>, work: impl FnOnce() -> T) -> T {
    let before = WHO.replace(who);
    let out = work();
    WHO.set(before);
    out
}

/// Makes values public as they lie in memory.
pub fn open<T>(x: &[T]) {
    let bytes = unsafe { std::slice::from_raw_parts(x.as_ptr().cast::<u8>(), size_of_val(x)) };
    by(None, || FREED.with_borrow_mut(|freed| freed.push((ALL, bytes.to_vec()))));
}

/// Lends the blocks so far with their roles, so that a test can name those that are public by their form.
#[allow(dead_code)]
pub fn blocks(work: impl FnOnce(&mut Vec<(usize, Vec<u8>)>)) {
    by(None, || FREED.with_borrow_mut(work));
}

/// A short hash, since each byte of each message is looked up.
#[derive(Default)]
struct Fold(u64);

impl Hasher for Fold {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        let rest = rest.iter().map(|&b| b as u64);
        for word in words.iter().map(|w| u64::from_le_bytes(*w)).chain(rest) {
            self.0 = (self.0.rotate_left(29) ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
    }

    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
}

type Keys<T> = HashMap<T, u32, BuildHasherDefault<Fold>>;

/// Whether these roles are the coordinator or two parties.
fn public(roles: u32) -> bool {
    roles >= 1 << ALL || roles.count_ones() > 1
}

/// Drops the keys that are public. Messages are read at each byte, and blocks of other roles at whole words.
fn mark<const K: usize>(keys: &mut Keys<[u8; K]>, messages: &[Vec<u8>], others: &Keys<&[u8]>) {
    // A small table on the first word spares most looks.
    let first = |x: &[u8]| u64::from_le_bytes(*x.first_chunk().expect("a word"));
    let bit = |x: &[u8]| (first(x).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 42) as usize;
    let mut any = vec![false; 1 << 22];
    keys.keys().for_each(|x| any[bit(x)] = true);
    let others = others.iter().map(|x| (*x.1, *x.0, 8));
    for (roles, block, step) in messages.iter().map(|x| (1 << ALL, &x[..], 1)).chain(others) {
        for window in block.windows(K).step_by(step).filter(|x| any[bit(x)]) {
            keys.get_mut(window).into_iter().for_each(|x| *x |= roles);
        }
    }
    keys.retain(|_, x| !public(*x));
}

fn small(w: &[u8; 8]) -> bool {
    i64::from_le_bytes(*w).unsigned_abs() < 1 << 24
}

/// The places and values of all rows of 32 numbers under 16 in size, in any width, where 14 differ from the one before.
/// No row crosses a word that ends names.
fn tiny(block: &[u8], ends: impl Fn(&[u8; 8]) -> bool, mut each: impl FnMut(usize, &[u8; 32])) {
    for (width, from) in
        [1, 2, 4, 8, 16, 24].into_iter().flat_map(|w| (0..w).step_by(8).map(move |at| (w, at)))
    {
        let (mut row, mut changes) = (Vec::new(), vec![0]);
        for (i, x) in block.get(from..).unwrap_or_default().chunks_exact(width).enumerate() {
            let sign = (x[0] as i8 >> 7) as u8;
            let large = (x[0] as i8).unsigned_abs() > 15 || x[1..].iter().any(|&b| b != sign);
            if large || block[(from + width * i) & !7..].first_chunk().is_some_and(&ends) {
                row.clear();
                changes.truncate(1);
                continue;
            }
            changes.push(changes[row.len()] + row.last().is_some_and(|&b| b != x[0]) as usize);
            row.push(x[0]);
            let Some(last) = row.last_chunk().filter(|_| changes[row.len()] - changes[row.len() - 31] > 13)
            else {
                continue;
            };
            // Small numbers in whole words are read in their own width.
            let at = from + width * (i - 31);
            if width > 4 || !block[at & !7..at + 32 * width].as_chunks().0.iter().all(small) {
                each(at, last);
            }
        }
    }
}

/// Size and place of each finding: two words in a row that are not public, six such words in a block, one in a block
/// of up to 64 bytes, or a run of short numbers, of few words or of bits. Fewer single words pass, since unset parts hold old bytes of
/// the stack. So do blocks under 16 bytes. Lists of numbers of up to 32 bits can pass if they are short, take
/// few values, lie in part in upper halves or among addresses or public words, or lie 32 bytes or more apart.
pub fn findings(messages: &[Vec<u8>]) -> Vec<[usize; 2]> {
    let (freed, maps) = (FREED.take(), std::fs::read_to_string("/proc/self/maps").unwrap_or_default());
    for end in maps.lines().flat_map(|line| line.split([' ', '-']).take(2)) {
        let end = u64::from_str_radix(end, 16).expect("an address");
        high(end).fetch_or(end >> 56 == 0, Relaxed);
        near(end).fetch_or(end >> 48 == 0, Relaxed);
    }
    // Counts, lengths, addresses and their halves say nothing by themselves.
    let plain = |w: &[u8; 8]| {
        let x = u64::from_le_bytes(*w);
        small(w) || x >> 32 == 0 || x << 32 == 0 || x >> 56 == 0 && high(x).load(Relaxed)
    };
    // Equal blocks are read once, and those that are public as a whole are left out.
    let mut others = Keys::<&[u8]>::default();
    freed.iter().filter(|x| x.0 > 0).for_each(|x| *others.entry(&x.1).or_default() |= 1 << x.0);
    let whole = |x: &[u8]| others.get(x).is_some_and(|&roles| public(roles));
    let own = Vec::from_iter(freed.iter().filter(|x| x.0 == 0 && !whole(&x.1)).map(|x| &x.1));
    let own = || own.iter().copied();
    let filled = |x: &&[u8; 16]| x.iter().filter(|&&b| b > 0 && b < 255).count() > 3;
    let pairs = own().flat_map(|x| x.array_windows::<16>().step_by(8)).filter(filled);
    let mut pairs = Keys::from_iter(pairs.map(|x| (*x, 0)));
    mark(&mut pairs, messages, &others);
    // Two public words may meet at this party alone, so each word is also sought by itself.
    let words = pairs.keys().flat_map(|x| x.as_chunks::<8>().0).filter(|x| !plain(x));
    let mut words = Keys::from_iter(words.map(|x| (*x, 0)));
    mark(&mut words, messages, &others);
    // Numbers of up to 32 bits are sought 24 words at a time, where five differ in each half. Limbs of 44 bits hold
    // those below zero as residues.
    let short = |w: &[u8; 8]| {
        i64::from_le_bytes(*w).unsigned_abs() < 1 << 32
            || (1u64 << 44).wrapping_sub(u64::from_le_bytes(*w)) < 1 << 24
    };
    let mixed = |x: &[[u8; 8]]| x.iter().all(short) && x.iter().collect::<HashSet<_>>().len() > 4;
    let runs = own().flat_map(|x| x.array_windows::<192>().step_by(8));
    let runs = runs.filter(|x| x.as_chunks::<8>().0.chunks(12).all(mixed));
    let mut runs = Keys::from_iter(runs.map(|x| (*x, 0)));
    mark(&mut runs, &[], &others);
    // So are lists over few large words, such as small numbers times a constant, whose words and pairs others hold too.
    let few = |block: &Vec<u8>| {
        let mut counts = Keys::<[u8; 8]>::default();
        block.as_chunks().0.iter().for_each(|w| *counts.entry(*w).or_default() += 1);
        let half = |x: &[[u8; 8]]| {
            x.iter().all(|w| short(w) || counts[w] > 3)
                && x.iter().any(|w| !plain(w) || !short(w) && u64::from_le_bytes(*w) >> 48 != 0)
                && x.iter().collect::<HashSet<_>>().len() > 2
        };
        let windows = block.array_windows::<192>().step_by(8);
        Vec::from_iter(windows.filter(|x| x.as_chunks().0.chunks(12).all(half)).map(|x| (*x, 0)))
    };
    let mut lists = Keys::from_iter(own().filter(|x| x.len() >= 192).flat_map(few));
    mark(&mut lists, messages, &others);
    runs.extend(lists);
    // Numbers below 2^8 in half words are sought 16 at a time, where five differ and three whole words are not small.
    let halves = |x: &&[u8; 64]| {
        let (halves, words) = (x.as_chunks::<4>().0, x.as_chunks::<8>().0);
        halves.iter().all(|h| i32::from_le_bytes(*h).unsigned_abs() < 1 << 8)
            && halves.iter().collect::<HashSet<_>>().len() > 4
            && words.iter().filter(|w| !small(w)).count() > 2
    };
    let halves = own().flat_map(|x| x.array_windows::<64>().step_by(8)).filter(halves);
    let mut halves = Keys::from_iter(halves.map(|x| (*x, 0)));
    mark(&mut halves, messages, &others);
    // Bits, one in each byte, are sought 32 at a time.
    let bits = |x: &&[u8; 32]| x.iter().all(|&b| b < 2) && (8..25).contains(&x.iter().sum::<u8>());
    let bits = own().flat_map(|x| x.array_windows::<32>().step_by(8)).filter(bits);
    let mut bits = Keys::from_iter(bits.map(|x| (*x, 0)));
    mark(&mut bits, &[], &others);
    // An address that begins with ffff, as on AArch64, can consist of such numbers alone.
    let address = |w: &[u8; 8]| {
        let x = u64::from_le_bytes(*w);
        x >> 48 == 0 && x >> 32 != 0 && near(x).load(Relaxed)
    };
    let mut rows = Keys::default();
    own().for_each(|x| tiny(x, address, |_, row| rows.extend([(*row, 0)])));
    let sent = messages.iter().map(|x| (1 << ALL, &x[..]));
    for (roles, block) in others.iter().map(|x| (*x.1, *x.0)).chain(sent) {
        tiny(block, |_| false, |_, row| rows.get_mut(row).into_iter().for_each(|x| *x |= roles));
    }
    rows.retain(|_, x| !public(*x));
    let mut out = Vec::new();
    for block in own() {
        let found = |x: &[u8; 16]| {
            let count = x.as_chunks::<8>().0.iter().filter(|w| words.contains_key(*w)).count();
            pairs.contains_key(x) && count > (block.len() > 64) as usize
        };
        let pair = block.array_windows::<16>().step_by(8).position(found);
        let run = block.array_windows::<192>().step_by(8).position(|x| runs.contains_key(x));
        let half = block.array_windows::<64>().step_by(8).position(|x| halves.contains_key(x));
        let bit = block.array_windows::<32>().step_by(8).position(|x| bits.contains_key(x));
        let single = block.as_chunks::<8>().0.iter().filter(|w| words.contains_key(*w));
        let many = (single.collect::<HashSet<_>>().len() > 5).then_some(0);
        let mut row = None;
        tiny(block, address, |at, x| row = row.or(rows.contains_key(x).then_some(at / 8)));
        out.extend(pair.or(run).or(half).or(bit).or(many).or(row).map(|at| [block.len(), 8 * at]));
    }
    out
}

#[test]
fn the_watch_finds_what_one_party_or_one_pair_holds() {
    let bits = Vec::from_iter((0..99u8).map(|x| x.count_ones() as u8 & 1));
    let numbers = Vec::from_iter(
        (0..8i64).flat_map(|x| [x * x - 9, (x - 3) >> 9, (x - 3) >> 9]).flat_map(i64::to_le_bytes),
    );
    let spread = Vec::from_iter((1..7u8).flat_map(|x| [[x; 8], [0; 8], [0; 8]].concat()));
    let all = [bits, Vec::from_iter(40..57), numbers, spread];
    let free = |who: &[usize], x: &[u8]| who.iter().for_each(|&i| by(Some(i), || drop(x.to_vec())));
    for others in [&[0][..], &[0, 1]] {
        all.iter().for_each(|x| free(others, x));
        assert_eq!(findings(&[]), [[99, 0], [17, 0], [192, 0], [144, 0]]);
    }
    // Signs count in each width, also where others hold each 17 in a row, and so do words of 32 bits.
    let signs = |from: i64| (from..from + 41).map(|x| (x * x * x % 37 % 3) - 1);
    for width in [1, 2, 4, 8, 16, 24] {
        let wide =
            |x: i64| [x.to_le_bytes(), [(x >> 9) as u8; 8], [(x >> 9) as u8; 8]].concat()[..width].to_vec();
        let [own, other] = [0, 40].map(|from| Vec::from_iter(signs(from).flat_map(wide)));
        free(&[0], &own);
        own.windows(17 * width).step_by(width).for_each(|x| free(&[1, 2], x));
        assert_eq!(findings(&[]).len(), 1, "{width}");
        free(&[0, 1, 2], &other);
        assert_eq!(findings(&[]), [[0; 2]; 0]);
    }
    // The bytes of addresses do not. No block lies at these, and their bytes count until one is said to.
    let list =
        Vec::from_iter([3, 0x0a0b_0c01_0203, 3, 3, 0x0a0b_0c04_0506, 3].map(u64::to_le_bytes)).concat();
    for count in [1, 0] {
        free(&[0], &list);
        high(0x0a0b << 32).store(true, Relaxed);
        assert_eq!(findings(&[]).len(), count);
        near(0x0a0b_0c00 << 16).store(true, Relaxed);
    }
    free(&[0], &Vec::from_iter((1..25u64).flat_map(|x| (x << 27).to_le_bytes())));
    assert_eq!(findings(&[]), [[192, 0]]);
    // Signs times a number count where others hold each pair, also modulo a prime.
    for scale in [|x: i64| x * 0x0123_4567_89ab_cdef, |x: i64| (x << 20).rem_euclid((1 << 50) - 591)] {
        let scaled = Vec::from_iter(signs(0).flat_map(|x| scale(x).to_le_bytes()));
        free(&[0], &scaled);
        scaled.windows(16).step_by(8).for_each(|x| free(&[1, 2], x));
        assert_eq!(findings(&[]).len(), 1);
    }
    // Bits count also where others hold each of their words.
    free(&[0], &all[0]);
    free(&[1, 2], &[[&all[0][..8]; 2], [&all[0][8..16]; 2], [&all[0][..8]; 2]].concat().concat());
    assert_eq!(findings(&[]), [[99, 8]]);
    // So do small numbers in half words, and residues on both sides of zero.
    let halves = Vec::from_iter((0..16i32).flat_map(|x| (x * 5 % 9 * 25 - 100).to_le_bytes()));
    let limbs = |x: u64| [x, 0, 0, (1 << 44) - 10_239 - x, (1 << 44) - 1, (1 << 44) - 1];
    let residues = Vec::from_iter((1..5).flat_map(limbs).flat_map(u64::to_le_bytes));
    for x in [halves, residues] {
        free(&[0], &x);
        free(&[1, 2], &Vec::from_iter(x.rchunks(8).flatten().copied()));
        assert_eq!(findings(&[]), [[x.len(), 0]]);
    }
    all.iter().for_each(|x| free(&[0, 1, 2], x));
    free(&[0], &[7; 16]);
    assert_eq!(findings(&[vec![7; 17]]), [[0; 2]; 0]);
}
