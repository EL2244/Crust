//! What a dealing leaves on the stacks of the engine's pool, and in heap that any thread frees. A test names Watch as
//! its global allocator, and reads the stacks through the file of the process's memory.
#![allow(unsafe_code)]
use crate::search::leave;
use graupel::dealer::Secrets;
use rayon::ThreadPoolBuilder;
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::HashSet;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU32, AtomicU64, AtomicUsize, Ordering::SeqCst};

/// A dealing on a seed, with a call that writes the main rows.
pub type Deal = fn(&[u8; 64], &mut dyn FnMut(&Secrets, &mut Vec<u8>));

const RUN: usize = 32;
const LISTS: usize = 8;
/// The values sought, with all bits flipped, so that the list itself is no copy.
static RUNS: [[AtomicI64; RUN]; LISTS] = [const { [const { AtomicI64::new(0) }; RUN] }; LISTS];
static SEEKS: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicU32 = AtomicU32::new(0);
static HASHES: [AtomicU64; 1 << 20] = [const { AtomicU64::new(0) }; 1 << 20];
static HASHED: AtomicUsize = AtomicUsize::new(0);
static RECORDS: AtomicBool = AtomicBool::new(false);
/// The count of blocks that took along 16 old bytes of a painted stack.
static STAINED: AtomicUsize = AtomicUsize::new(0);
/// The count of blocks of 512 bytes or more that held zeros alone.
static ZEROS: AtomicUsize = AtomicUsize::new(0);

/// An allocator that reads each block before it frees it. A block that grows always moves.
pub struct Watch;

// SAFETY: each call goes to the system's allocator with the same arguments, and a block is read before it is freed.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let (seeks, records) = (SEEKS.load(SeqCst), RECORDS.load(SeqCst));
        if seeks || records {
            let (words, rest) = unsafe { std::slice::from_raw_parts(block, layout.size()) }.as_chunks::<8>();
            if seeks {
                seek(words);
            }
            if records {
                let all = words.iter().map(plain).chain(rest.iter().map(|&x| x.into()));
                let hash = all.fold(1u64, |h, x| (h ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29));
                HASHES[HASHED.fetch_add(1, SeqCst)].store(hash, SeqCst);
                STAINED.fetch_add(words.windows(2).any(|w| w == [[PAINT; 8]; 2]) as usize, SeqCst);
                ZEROS.fetch_add((words.len() >= 64 && words.iter().all(|w| *w == [0; 8])) as usize, SeqCst);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

/// Addresses change from run to run, so they count as zero.
fn plain(word: &[u8; 8]) -> u64 {
    Some(u64::from_le_bytes(*word)).filter(|x| !(1 << 46..1 << 48).contains(x)).unwrap_or(0)
}

fn seek(words: &[[u8; 8]]) {
    let runs = RUNS.each_ref().map(|run| run.each_ref().map(|x| x.load(SeqCst)));
    for at in words.windows(RUN).filter(|at| at[0] != [0; 8]) {
        for (k, run) in runs.iter().enumerate() {
            if at.iter().zip(run).all(|(x, y)| !i64::from_le_bytes(*x) == *y) {
                FOUND.fetch_or(1 << k, SeqCst);
            }
        }
    }
}

/// One bit for each vector of small integers of which a thread frees a copy during the work.
pub fn freed_copies(lists: [&[i64]; LISTS], work: impl FnOnce()) -> u32 {
    for (list, run) in lists.into_iter().zip(&RUNS) {
        // A run that starts off zero and has five such values, so that a sparse vector has a name too.
        let named = |at: &&[i64]| at[0] != 0 && at.iter().filter(|&&x| x != 0).count() >= 5;
        list.windows(RUN).find(named).unwrap().iter().zip(run).for_each(|(&x, to)| to.store(!x, SeqCst));
    }
    FOUND.store(0, SeqCst);
    SEEKS.store(true, SeqCst);
    work();
    SEEKS.store(false, SeqCst);
    FOUND.load(SeqCst)
}

/// The hashes of the blocks that all threads free during the work.
fn freed(work: impl FnOnce()) -> HashSet<u64> {
    HASHED.store(0, SeqCst);
    RECORDS.store(true, SeqCst);
    work();
    RECORDS.store(false, SeqCst);
    HASHES[..HASHED.load(SeqCst)].iter().map(|hash| hash.load(SeqCst)).collect()
}

/// The count of blocks of 512 bytes or more that the drop of a value frees with zeros alone.
pub fn wiped_blocks<T>(value: T) -> usize {
    ZEROS.store(0, SeqCst);
    freed(|| drop(value));
    ZEROS.load(SeqCst)
}

/// The bytes of stack that are painted and read, twice as many as a dealing overwrites.
const DEPTH: usize = 1 << 20;
const PAINT: u8 = 0xa5;

#[inline(never)]
fn paint<const BYTES: usize>() {
    black_box(&mut [PAINT; BYTES]);
}

/// Paints the stack of each thread of the pool, and gives the address from which each is read.
fn painted() -> Vec<usize> {
    rayon::broadcast(|_| {
        let here = 0u8;
        paint::<{ DEPTH + 8192 }>();
        black_box(&raw const here) as usize / 8 * 8
    })
}

fn below(top: usize) -> Vec<u8> {
    let mut bytes = vec![0; DEPTH];
    std::fs::File::open("/proc/self/mem").unwrap().read_exact_at(&mut bytes, (top - DEPTH) as u64).unwrap();
    bytes
}

fn written(x: &u8) -> bool {
    *x != PAINT && *x != 0
}

/// Four runs, on two seeds in turn. A value follows the secrets if it repeats with the seed and changes with it.
const SEEDS: [[u8; 64]; 4] = [[1; 64], [2; 64], [1; 64], [2; 64]];

/// The count of words of 4 bytes that follow the secrets, and the most that lie side by side. A thread that waits for
/// work may have written its frames in some runs alone, so words that are zero in a run do not count.
fn words_that_follow(stacks: &[Vec<u8>]) -> (usize, usize) {
    let halves = |w: &[u8; 8]| [plain(w) as u32, (plain(w) >> 32) as u32];
    let [a, b, c, d] = [0, 1, 2, 3].map(|k| Vec::from_iter(stacks[k].as_chunks().0.iter().flat_map(halves)));
    let follows = |k: usize| a[k] == c[k] && b[k] == d[k] && a[k] != b[k] && a[k] != 0 && b[k] != 0;
    let follows = Vec::from_iter((0..a.len()).map(follows));
    (follows.iter().filter(|&&x| x).count(), follows.split(|&x| !x).map(<[bool]>::len).max().unwrap())
}

/// The most small integers of 8 bytes that follow the secrets among 64 words side by side. Their high halves do not
/// follow, and a sparse secret has zeros in most places, so the count above does not see them.
fn small_words_that_follow(stacks: &[Vec<u8>]) -> usize {
    let [a, b, c, d] =
        [0, 1, 2, 3].map(|k| Vec::from_iter(stacks[k].as_chunks().0.iter().map(|w| i64::from_le_bytes(*w))));
    let small = |x: i64| x.unsigned_abs() < 1 << 32;
    let follows = |k: usize| a[k] == c[k] && b[k] == d[k] && a[k] != b[k] && small(a[k]) && small(b[k]);
    let follows = Vec::from_iter((0..a.len()).map(follows));
    follows.windows(64).map(|at| at.iter().filter(|&&x| x).count()).max().unwrap()
}

fn blocks_that_follow(freed: &[HashSet<u64>]) -> usize {
    freed[0].intersection(&freed[2]).filter(|x| !freed[1].contains(x) && !freed[3].contains(x)).count()
}

/// Runs one ignored test in a process of its own on the portable kernel. Each processor has this kernel, and it works
/// on values in its frames.
pub fn apart(test: &str) {
    let mut again = std::process::Command::new(std::env::current_exe().unwrap());
    again.args(["--ignored", "--exact", "--nocapture", test]).env("GRAUPEL_KERNEL", "portable");
    let out = again.output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && text.contains("1 passed"), "{text}");
}

/// With one thread in the pool, so that runs repeat. No block that is freed while rows are formed follows the secrets
/// or holds 16 bytes of the paint, and no 16 bytes of the thread's stack follow them once the dealing has ended, nor
/// do four small integers in 512 bytes. rows gives its rows back, since they are public.
pub fn nothing_follows_the_secrets(deal: Deal, rows: fn(&Secrets, &[u8; 64]) -> Vec<Vec<u32>>) {
    ThreadPoolBuilder::new().num_threads(1).stack_size(8 << 20).build_global().unwrap();
    let (mut blocks, mut during, mut after) = (vec![], vec![], vec![]);
    for seed in &SEEDS {
        let top = painted()[0];
        deal(seed, &mut |secrets, _| {
            let mut kept = vec![];
            paint::<{ 1 << 17 }>();
            blocks.push(freed(|| kept = rows(secrets, seed)));
            during.push(below(top));
        });
        // The thread falls asleep first, so that its own frames are the same in each run.
        std::thread::sleep(std::time::Duration::from_millis(20));
        after.push(below(top));
    }
    let reach = DEPTH - during.iter().map(|stack| stack.iter().position(written).unwrap()).min().unwrap();
    println!("before the wipe: depth {reach}, words that follow {:?}", words_that_follow(&during));
    println!(
        "after it: {:?}, of {} blocks {}",
        words_that_follow(&after),
        blocks[2].len(),
        blocks_that_follow(&blocks)
    );
    assert!(reach < 1 << 17, "the rows reach {reach} bytes down");
    assert!(words_that_follow(&after).1 < 4);
    println!("small integers: {} and {}", small_words_that_follow(&during), small_words_that_follow(&after));
    assert!(small_words_that_follow(&after) < 4);
    assert_eq!((blocks_that_follow(&blocks), STAINED.load(SeqCst)), (0, 0));
    // The controls: a copy that a thread of the pool leaves on its stack or frees, and a block with paint.
    let left = SEEDS.map(|seed| {
        let top = painted()[0];
        rayon::broadcast(|_| leave(&seed[..16]));
        below(top)
    });
    assert!(words_that_follow(&left).1 >= 4);
    let left = SEEDS.map(|seed| {
        let main = Secrets::draw(&seed).main[..64].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        let top = painted()[0];
        rayon::broadcast(|_| leave(&main));
        below(top)
    });
    assert!(
        words_that_follow(&left).1 < 4 && small_words_that_follow(&left) >= 4,
        "64 values of the main key"
    );
    let copies = SEEDS.map(|seed| freed(|| _ = rayon::broadcast(|_| drop(black_box(seed[..16].to_vec())))));
    assert_eq!(blocks_that_follow(&copies), 1);
    freed(|| drop(black_box(vec![PAINT; 16])));
    assert_eq!(STAINED.load(SeqCst), 1);
}

/// The most bytes that work leaves on a thread of the global pool, which this call starts, apart from addresses. It
/// does not read the first 8 kB, which a thread uses while it waits.
pub fn left_after(work: impl FnOnce()) -> usize {
    ThreadPoolBuilder::new().stack_size(8 << 20).build_global().unwrap();
    let tops = painted();
    work();
    let count = |word: &[u8; 8]| plain(word).to_le_bytes().iter().filter(|x| written(x)).count();
    tops.into_iter()
        .map(|top| below(top)[..DEPTH - 8192].as_chunks().0.iter().map(count).sum())
        .max()
        .unwrap()
}
