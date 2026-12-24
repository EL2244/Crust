//! placed SET OPERATION BLOCKS STEP [stack|heap|image [FROM TO]]: times an operation on eight secrets, with its
//! memory placed so that words of one region share the cache set and the way-predictor tag of words of
//! another. With FROM and TO it tests every placement between them. README.md explains the method.
#![allow(static_mut_refs)]

use fastfrodo::{self as f, DecapsulationKey};
use std::alloc::{GlobalAlloc, Layout, System};
use std::arch::asm;
use std::hint::black_box;

const CLASSES: usize = 8;
/// The tag is a function of the address bits 12 to 27, so addresses this far apart have the same.
const ALIAS: usize = 1 << 28;
const REGION: usize = 4 << 20;
/// The most allocations that an operation and its inputs make.
const SLOTS: usize = 40;
/// A placement is tested if it makes the operation slower than the median placement does by this many
/// ticks, about ten collisions.
const RISE: i64 = 200;
/// A placement with z above SUSPECT runs again, four times as long, and is a hit if z is then above HIT.
const SUSPECT: f64 = 2.5;
const HIT: f64 = 4.5;

/// Where the stamped variant writes the clock at each call that makes rows of A, by the first row.
const STAMPS: usize = 1 << 44;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}

fn clock() -> u64 {
    let (low, high): (u64, u64);
    // SAFETY: reads the time-stamp counter.
    unsafe { asm!("lfence", "rdtsc", "lfence", out("rax") low, out("rdx") high) };
    high << 32 | low
}

fn spin(steps: u64) {
    // SAFETY: touches a scratch register and the flags.
    unsafe { asm!(".p2align 5", "2:", "dec {n}", "jnz 2b", n = inout(reg) steps => _) };
}

/// A load can also pass on stale data of the store queue, so the program's own copies are pushed out.
#[inline(never)]
fn overwrite_store_queue() {
    let mut zeros = [0u64; 80];
    for word in &mut zeros {
        // SAFETY: the pointer comes from a reference.
        unsafe { std::ptr::write_volatile(word, 0) };
    }
}

fn map(address: usize, length: usize) {
    unsafe extern "C" {
        fn mmap(a: usize, length: usize, protection: i32, flags: i32, file: i32, offset: i64) -> usize;
    }
    // SAFETY: private, anonymous, populated, and refused where something is mapped already.
    assert_eq!(unsafe { mmap(address, length, 3, 0x10_8022, -1, 0) }, address);
}

/// While ON, allocations follow one another from NEXT, and each is JUMP further than that.
static mut ON: bool = false;
static mut NEXT: usize = 0;
static mut JUMP: usize = 0;
/// The start and size of each allocation. The size is zero if it is dropped before MARK is set.
static mut MADE: [(usize, usize); SLOTS] = [(0, 0); SLOTS];
static mut MARK: Option<(usize, usize)> = None;
static mut COUNT: usize = 0;
static mut LOW: usize = usize::MAX;
struct Arena;

// SAFETY: the program has one thread, the regions are mapped before ON is set, and NEXT goes back only
// when no allocation of the arena is live.
unsafe impl GlobalAlloc for Arena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            if !ON {
                return System.alloc(layout);
            }
            let at = NEXT.next_multiple_of(layout.align().max(16));
            NEXT = if JUMP == 0 { at + layout.size() } else { at + JUMP };
            MADE[COUNT] = (at, layout.size());
            COUNT += 1;
            at as *mut u8
        }
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        unsafe {
            if (at as usize).wrapping_sub(LOW) >= (SLOTS + 2) * ALIAS {
                System.dealloc(at, layout)
            } else if MARK.is_none() {
                MADE.iter_mut().filter(|made| made.0 == at as usize).for_each(|made| made.1 = 0);
            }
        }
    }
}

#[global_allocator]
static ARENA: Arena = Arena;

/// Runs the closure with the stack pointer at top, a multiple of 16 in a mapped region.
fn on_stack(top: usize, mut run: &mut dyn FnMut()) {
    extern "C" fn enter(run: &mut &mut dyn FnMut()) {
        run()
    }
    // SAFETY: r12 is kept across the call, and nothing unwinds.
    unsafe {
        asm!("xchg rsp, r12", "call {enter}", "mov rsp, r12", enter = sym enter,
            inout("r12") top => _, in("rdi") &mut run, clobber_abi("C"))
    };
}

type Coins = [u8; 112];
static mut COINS: Coins = [0; 112];

fn source(dest: &mut [u8]) -> Result<(), f::error::OpaqueError> {
    // SAFETY: the program has one thread.
    dest.copy_from_slice(unsafe { &COINS[..dest.len()] });
    overwrite_store_queue();
    Ok(())
}

/// The next draw expands the seed. seedA is public, so all keys share z, at this offset.
fn next_draw(seed: u64, z: usize) {
    let mut rng = Rng(seed);
    // SAFETY: the program has one thread.
    let coins = unsafe { &mut COINS };
    coins.as_chunks_mut::<8>().0.iter_mut().for_each(|word| *word = rng.next().to_le_bytes());
    coins[z..z + 16].fill(9);
}

/// The time of the loop over the rows of A, from the middle half of its passes: most operations at the
/// SHAKE sets are interrupted, but few of their passes.
fn stamped() -> Option<u64> {
    // SAFETY: the region is mapped, and only the routines write it.
    let stamps = unsafe { &*(STAMPS as *const [u32; 1344]) };
    let mut passes = [0; 336];
    let mut count = 0;
    let written = || stamps.iter().step_by(4).filter(|&&s| s != 0);
    for (earlier, later) in written().zip(written().skip(1)) {
        passes[count] = later.wrapping_sub(*earlier) as u64;
        count += 1;
    }
    passes[..count].sort_unstable();
    (count > 0).then(|| 2 * passes[count / 4..count / 4 + count / 2].iter().sum::<u64>())
}

struct Test {
    alg: &'static f::Algorithm,
    operation: String,
    ciphertext: Vec<u8>,
    rng: Rng,
    least: f64,
}

#[derive(Clone, Copy)]
struct Place {
    stack: usize,
    heap: usize,
    jump: usize,
}

impl Test {
    /// One untimed and one timed operation. The secret is the seed of the key, or of the message.
    fn time(&mut self, place: Place, seed: u64) -> u64 {
        let (alg, z) = (self.alg, 3 * self.alg.shared_secret_len());
        // SAFETY: the program has one thread, and the last operation has dropped its values.
        unsafe { (ON, NEXT, JUMP, COUNT, MARK) = (true, place.heap, place.jump, 0, None) };
        let key = (self.operation != "keygen").then(|| {
            next_draw(if self.operation == "decaps" { seed } else { 1 }, z);
            DecapsulationKey::generate(alg).unwrap()
        });
        let public = (self.operation == "encaps").then(|| key.as_ref().unwrap().encapsulation_key());
        let ciphertext = self.ciphertext.clone();
        let once = || match (&public, &key) {
            (Some(public), _) => drop(public.encapsulate_with(|secret| black_box(secret[0]))),
            (_, Some(key)) => drop(key.decapsulate_with(&ciphertext, |secret| black_box(secret[0]))),
            _ => drop(DecapsulationKey::generate(alg)),
        };
        // SAFETY: as above. Each operation drops what it allocates.
        unsafe { MARK = Some((NEXT, COUNT)) };
        let delay = 256 + self.rng.next() % 32;
        let mut ticks = 0;
        on_stack(place.stack, &mut || {
            next_draw(1, z);
            once();
            unsafe { (NEXT, COUNT) = MARK.unwrap() };
            next_draw(seed, z);
            overwrite_store_queue();
            let start = clock();
            spin(delay);
            once();
            ticks = clock() - start;
        });
        drop((public, key, ciphertext));
        // SAFETY: as above.
        unsafe { ON = false };
        stamped().unwrap_or(ticks)
    }

    /// The median of the time at one place less the time at another.
    fn rise(&mut self, place: Place, apart: Place) -> i64 {
        let mut rises: Vec<i64> =
            (0..101).map(|_| self.time(place, 2) as i64 - self.time(apart, 2) as i64).collect();
        rises.sort_unstable();
        rises[50]
    }

    /// The z of the least noisy of up to three windows: one with twice the least error so far runs again.
    fn quiet_window(&mut self, label: &str, place: Place, blocks: usize) -> f64 {
        let mut best = (f64::MAX, 0.0);
        for _ in 0..3 {
            let (noise, z) = self.window(label, place, blocks);
            best = if noise < best.0 { (noise, z) } else { best };
            self.least = self.least.min(noise);
            if noise < 2.0 * self.least {
                break;
            }
        }
        best.1
    }

    /// Prints a line. Returns the deviation of the kept times, and z of the test that the eight secrets
    /// take the same time.
    fn window(&mut self, label: &str, place: Place, blocks: usize) -> (f64, f64) {
        let mut order: [usize; CLASSES] = std::array::from_fn(|i| i);
        let mut times = vec![[0i64; CLASSES]; blocks];
        let mut medians = Vec::with_capacity(blocks);
        for block in &mut times {
            for i in (1..CLASSES).rev() {
                order.swap(i, (((self.rng.next() >> 32) * (i as u64 + 1)) >> 32) as usize);
            }
            let mut row = [(0, 0); CLASSES];
            for (entry, class) in row.iter_mut().zip(order) {
                *entry = (class, self.time(place, 1000 + class as u64) as i64);
            }
            row.iter().for_each(|&(class, ticks)| block[class] = ticks);
            let mut sorted = *block;
            sorted.sort_unstable();
            medians.push(sorted[CLASSES / 2]);
            block.iter_mut().for_each(|t| *t -= sorted[CLASSES / 2]);
        }
        let mut sizes: Vec<i64> = times.iter().flatten().map(|d| d.abs()).collect();
        sizes.sort_unstable();
        medians.sort_unstable();
        let bound = sizes[sizes.len() / 2];
        let kept = |class: usize| times.iter().map(move |b| b[class]).filter(|d| d.abs() <= bound);
        let count = |class| kept(class).count() as f64;
        let means: Vec<f64> = (0..CLASSES).map(|c| kept(c).sum::<i64>() as f64 / count(c)).collect();
        let all: f64 = (0..CLASSES).map(count).sum();
        let mean = (0..CLASSES).map(|c| means[c] * count(c)).sum::<f64>() / all;
        let within = (0..CLASSES).flat_map(|c| kept(c).map(move |d| (d, c)));
        let variance = within.map(|(d, c)| (d as f64 - means[c]).powi(2)).sum::<f64>() / all;
        let chi: f64 = (0..CLASSES).map(|c| (means[c] - mean).powi(2) * count(c) / variance).sum();
        // Wilson and Hilferty: the cube root of chi-square over its degrees is close to normal.
        let degrees = (CLASSES - 1) as f64;
        let spread = 2.0 / (9.0 * degrees);
        let z = ((chi / degrees).cbrt() - 1.0 + spread) / spread.sqrt();
        // A class with no time near the median differs.
        let z = if (0..CLASSES).any(|c| count(c) == 0.0) { f64::INFINITY } else { z };
        print!("{label} z {z:5.1} median {} error {:.0} means", medians[blocks / 2], (variance * CLASSES as f64 / all).sqrt());
        means.iter().for_each(|m| print!(" {:.0}", m - mean));
        println!();
        (variance.sqrt(), z)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let sets = [
        &f::FRODO_640_AES,
        &f::FRODO_640_SHAKE,
        &f::FRODO_976_AES,
        &f::FRODO_976_SHAKE,
        &f::FRODO_1344_AES,
        &f::FRODO_1344_SHAKE,
    ];
    let alg = *sets.iter().find(|s| s.name().ends_with(&args[1])).expect("640-AES to 1344-SHAKE");
    let (blocks, step): (usize, usize) = (args[3].parse().unwrap(), args[4].parse().unwrap());
    let mode = args.get(5).map_or("stack", String::as_str);
    assert!(step % 16 == 0);
    f::rng::install_entropy_source(source).unwrap();
    let mut rng = Rng(clock());
    let ciphertext = (0..alg.ciphertext_len()).map(|_| rng.next() as u8).collect();
    let mut test = Test { alg, operation: args[2].clone(), ciphertext, rng, least: f64::MAX };

    unsafe extern "C" {
        static etext: u8;
        static end: u8;
    }
    let (text, data) = (&raw const etext as usize & !4095, &raw const end as usize - (&raw const etext as usize & !4095));
    // base has the tag of the first page after the code of the program.
    let base = (1 << 45) + text % ALIAS;
    // SAFETY: the program has one thread.
    unsafe { LOW = base - REGION };
    (0..SLOTS + 1).for_each(|k| map(base - REGION + k * ALIAS, 2 * REGION));
    map(STAMPS, 8192);
    let stack = base + SLOTS * ALIAS;
    // Half a megabyte apart, no page of one region has the tag of a page of another.
    let apart = Place { stack: stack - (1 << 18), heap: base + (1 << 19), jump: 0 };
    assert!(data < 1 << 19);

    // SAFETY: the region is mapped, and is no stack now.
    let below = || unsafe { std::slice::from_raw_parts_mut((apart.stack - (1 << 17)) as *mut u8, 1 << 17) };
    below().fill(0xa5);
    test.time(apart, 1);
    let depth = (1 << 17) - below().iter().position(|&b| b != 0xa5).unwrap();
    // SAFETY: as above.
    let (used, made) = unsafe { ((NEXT - apart.heap).next_multiple_of(16), &MADE[..COUNT]) };
    let live: Vec<_> = made.iter().filter(|m| m.1 > 0).map(|m| (m.0 - apart.heap, m.1)).collect();
    let largest = live.iter().map(|m| m.1).max().unwrap();
    assert!(used + depth < 1 << 18);
    println!("{} {} {mode}: stack {depth} bytes, data {data}, allocations (start, size) {live:?}", alg.name(), args[2]);

    let to = match mode {
        "stack" => used + depth,
        "heap" => largest,
        _ => data + used + depth,
    };
    let bound = |at: usize, otherwise| args.get(at).map_or(otherwise, |x| x.parse().unwrap());
    let place = |x| match mode {
        // The top of the stack is over byte x of the heap.
        "stack" => Place { stack: stack + (1 << 19) + x, ..apart },
        // Each allocation starts over byte x of the one before.
        "heap" => Place { stack: stack - (1 << 21), heap: base + (1 << 19), jump: ALIAS + x },
        // The stack lies just below the heap, whose end is over byte x of the data of the program.
        _ => Place { stack: stack + x - used, heap: base + x - used, jump: 0 },
    };
    let meets = |x| mode != "stack" || live.iter().any(|&(start, size)| start < x && x < start + size + depth);
    let rises: Vec<_> =
        (bound(6, 0)..bound(7, to)).step_by(step).filter(|&x| meets(x)).map(|x| (x, test.rise(place(x), apart))).collect();
    let mut sorted: Vec<_> = rises.iter().map(|r| r.1).collect();
    sorted.sort_unstable();
    let (mut hits, mut tested, count) = (0, 0, rises.len());
    test.window("apart", apart, blocks);
    for (x, rise) in rises {
        let rise = rise - sorted[count / 2];
        if rise < RISE && args.len() <= 6 {
            println!("{x:6} rise {rise}");
            continue;
        }
        tested += 1;
        if test.quiet_window(&format!("{x:6} rise {rise}"), place(x), blocks) > SUSPECT {
            hits += usize::from(test.quiet_window("again ", place(x), 4 * blocks) > HIT);
        }
    }
    test.window("apart", apart, blocks);
    println!("{} {} {mode}: {hits} hits in {tested} tested of {count} placements", alg.name(), args[2]);
}
