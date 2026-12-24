//! What the calls on secrets leave on the stack. After each call the test reads the stack of its own thread through
//! /proc/self/mem. The wipes have the most to clear under CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=false.
#![cfg(target_os = "linux")]
mod common;

use common::*;
use harness::seed::Seeds;
use quorum_lock::field::{eval, point};
use quorum_lock::{MAX_N, deal, hash, load};
use std::collections::HashSet;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that the test reads, more than any call uses.
const DEPTH: usize = 1 << 16;

/// An address just below the frame of the caller.
#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 1024];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Fills the stack below the caller with a byte other than zero.
#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// What f leaves on a filled stack, from the deepest byte that it wrote.
#[inline(never)]
fn left(f: &mut dyn FnMut()) -> Vec<u8> {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    fill();
    call(f);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    let unused = stack.iter().take_while(|&&b| b == 0xa5).count();
    stack.split_off(unused)
}

/// The number of bytes other than zero below the first frames.
fn deep(stack: &[u8]) -> usize {
    stack[..stack.len().saturating_sub(2048)].iter().filter(|&&b| b != 0).count()
}

/// Whether 12 bytes of the secrets, from a multiple of 12 on, lie on the stack.
fn holds(stack: &[u8], secrets: &[u8]) -> bool {
    let parts: HashSet<_> = secrets.as_chunks::<12>().0.iter().collect();
    stack.array_windows::<12>().any(|w| parts.contains(w))
}

#[test]
fn the_calls_on_secrets_overwrite_the_stack_below_them() {
    for n in [4, MAX_N] {
        let w = World::new(n, Seeds::Fixed("stack"), 0);
        let (p, dealer, seed) = (&w.p, Box::new(w.seeds.get("deal", 0, 0)), Box::new(w.seed(1)));
        let keys = w.open(b"m", &w.votes(b"m").into_iter().map(Some).collect::<Vec<_>>()).unwrap().keys;
        let (rows, columns) = w.stolen(1);
        let elements = [rows, columns, w.stolen(0).1, vec![eval(&keys, 0, 1, keys.len(), point(1))]].concat();
        let words: Vec<_> = elements.iter().flatten().flat_map(|x| x.to_ne_bytes()).collect();
        let secrets = [&words, &dealer[..24], &seed[..24], &w.payloads[1][..24], &w.stored[1]].concat();
        let mut torn = w.stored[1].to_vec();
        torn[0] ^= 1;
        let (mut one, mut two) = (Some(w.share(1)), Some(w.share(1)));
        let stacks = [
            left(&mut || drop(deal(p, &INSTANCE, &dealer))),
            left(&mut || drop(load(p, &INSTANCE, 1, &w.stored[1]))),
            left(&mut || drop(load(p, &INSTANCE, 1, &torn))),
            left(&mut || drop(one.take().unwrap().vote(b"m", &w.payloads[1], &seed))),
            left(&mut || drop(two.take().unwrap().lock(b"m", &w.payloads[1], &seed))),
        ];
        assert_eq!(stacks.each_ref().map(|s| holds(s, &secrets)), [false; 5]);
        // Below the first frames of each call lie zeros, and the few bytes of the wipes' own calls.
        let counts = stacks.each_ref().map(|s| deep(s));
        assert!(counts.iter().all(|&count| count <= 128), "{counts:?}");
        // With no optimization the calls reach under 14 KiB down, and a wipe of 8 KiB fails this bound in all builds.
        // For lock, the wipe of vote meets it.
        assert!(stacks.iter().all(|s| s.len() >= 1 << 14));
        // The controls: with no wipe a key stays, and one hash leaves more than these counts allow.
        let key = left(&mut || _ = black_box(eval(&keys, 0, 1, keys.len(), point(1))));
        let salt = left(&mut || call(&mut || _ = black_box(hash::salt(&seed, 2, &[0; 48], &w.payloads[1]))));
        assert!(holds(&key, &secrets) && deep(&salt) > 128);
    }
}
