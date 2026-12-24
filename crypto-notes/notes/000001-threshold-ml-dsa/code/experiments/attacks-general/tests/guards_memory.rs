//! What a later read of memory finds after a value has wiped itself, in a model with no crate behind it, under the
//! allocator of the system and with no hook in it. The read goes through /proc/self/mem, so it needs Linux. The search
//! holds each key with all bits flipped, and counts a key only if all 32 bytes stand in one place. How long a copy
//! lasts under later work depends on the allocator, so the lines on later work expect nothing.
#![cfg(target_os = "linux")]
use attacks_general::report;
use mldsa::Xof;
use std::fs::File;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use std::sync::Mutex;
use zeroize::{Zeroize, Zeroizing};

type Key = [u8; 32];
const RUNS: u64 = 100;
/// The room of the search, which lies outside heap and stack.
static PAGE: Mutex<[u8; 1 << 20]> = Mutex::new([0; 1 << 20]);

fn draw(run: u64, i: usize, out: &mut Key) {
    ct::wiped!(8192, { Xof::shake256().with(&run.to_le_bytes()).with(&[i as u8]).finish().squeeze(out) })
}

/// The count of keys of a run that stand in writable memory, on the stack of this thread or outside it.
fn found(run: u64, count: usize, on_stack: bool, maps: &mut String) -> usize {
    let page = &mut PAGE.lock().unwrap()[..];
    let mut flipped = [[0; 32]; 16];
    for (i, key) in flipped[..count].iter_mut().enumerate() {
        draw(run, i, key);
        key.iter_mut().for_each(|b| *b = !*b);
    }
    let (here, own, mut seen) = (&raw const run as u64, page.as_ptr() as u64, [false; 16]);
    maps.clear();
    std::io::Read::read_to_string(&mut File::open("/proc/self/maps").unwrap(), maps).unwrap();
    let memory = File::open("/proc/self/mem").unwrap();
    for line in maps.lines().filter(|line| line.contains(" rw-p ")) {
        let (from, to) = line.split_once(' ').unwrap().0.split_once('-').unwrap();
        let (from, to) = (u64::from_str_radix(from, 16).unwrap(), u64::from_str_radix(to, 16).unwrap());
        if (from..to).contains(&here) != on_stack || (from..to).contains(&own) {
            continue;
        }
        for at in (from..to).step_by(page.len() - 32) {
            let got = memory.read_at(page, at).unwrap_or(0).min((to - at) as usize);
            for window in page[..got].windows(32) {
                for i in 0..count {
                    seen[i] |=
                        window[0] == !flipped[i][0] && window.iter().zip(&flipped[i]).all(|(a, b)| *a == !*b);
                }
            }
        }
    }
    page.zeroize();
    seen.iter().filter(|&&x| x).count()
}

/// A party keeps one key for each peer in a list that wipes itself, and a message of each peer in a block of its own.
fn kept(run: u64, count: usize, room: usize) {
    let (mut keys, mut messages) =
        (Zeroizing::new(Vec::<Key>::with_capacity(room)), Vec::with_capacity(count));
    for i in 0..count {
        keys.push([0; 32]);
        draw(run, i, &mut keys[i]);
        messages.push(black_box(vec![1u8; 600 + 16 * (run as usize % 50)]));
    }
    black_box(&keys);
}

#[test]
fn a_list_that_grows() {
    let (mut maps, mut first) = (String::with_capacity(1 << 16), 0);
    // The count of keys, the room that the list reserves, and the size of the blocks that later work fills and frees.
    let mut runs = |count, room, size| {
        first += 1000;
        let stays = |&run: &u64| {
            kept(run, count, room);
            (0..1000).for_each(|_| drop(black_box(vec![1u8; size])));
            found(run, count, false, &mut maps) > 0
        };
        (first..first + RUNS).filter(stays).count()
    };
    for (play, count, room, expected) in [
        ("the list grows, 4 keys", 4, 0, false),
        ("the list grows, 5 keys", 5, 0, true),
        ("the list grows, 9 keys", 9, 0, true),
        ("control, its room is reserved, 5 keys", 5, 5, false),
        ("control, its room is reserved, 9 keys", 9, 9, false),
    ] {
        let left = runs(count, room, 0);
        report(play, left > 0, expected, &format!("keys stay in {left} of {RUNS} runs"));
    }
    for size in [128, 2000] {
        println!(
            "5 keys, then 1,000 blocks of {size} bytes: keys stay in {} of {RUNS} runs",
            runs(5, 0, size)
        );
    }
}

#[inline(never)]
fn tag(key: Zeroizing<Key>) -> u8 {
    black_box(&key);
    key[0] & 1
}

/// A step draws a key into a holder that wipes itself, and hands the holder on by value.
#[inline(never)]
fn step(run: u64) -> u8 {
    let mut key = Zeroizing::new([0; 32]);
    draw(run, 0, &mut key);
    let mut held = [None, None];
    held[black_box(1)] = Some(key);
    held.into_iter().flatten().map(tag).sum()
}

/// The same with a holder that stays in its place.
#[inline(never)]
fn in_place(run: u64) -> u8 {
    let mut key = Zeroizing::new([0; 32]);
    draw(run, 0, &mut key);
    black_box(&key)[0] & 1
}

#[inline(never)]
fn covered(run: u64) -> u8 {
    ct::wiped!(4096, { step(run) })
}

#[test]
fn a_holder_that_moves() {
    let (mut maps, mut first) = (String::with_capacity(1 << 16), 0);
    for (play, call, expected) in [
        ("the holder moves", step as fn(u64) -> u8, true),
        ("control, the holder stays", in_place, false),
        ("control, the step overwrites its frames", covered, false),
    ] {
        // The step runs below a spacer, so that the frames of the search do not cover its own.
        #[inline(never)]
        fn below(call: fn(u64) -> u8, run: u64) -> u8 {
            black_box(&mut [0u8; 1 << 16]);
            call(run)
        }
        let mut stays = |run| black_box(below(call, run)) < 2 && found(run, 1, true, &mut maps) > 0;
        let runs = (first..first + RUNS).filter(|&run| stays(run)).count();
        first += RUNS;
        report(play, runs > 0, expected, &format!("the key stays on the stack in {runs} of {RUNS} runs"));
    }
}
