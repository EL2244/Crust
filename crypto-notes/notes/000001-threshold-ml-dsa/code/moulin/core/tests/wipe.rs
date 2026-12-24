//! Looks on the stack for words of the last two rounds of the permutation, some of which give its input back.
#![allow(unsafe_code)]
use moulin_core::hash::{Four, Stream, shake};
use moulin_core::secret::clearing_near;
use std::hint::black_box;

const DEPTH: usize = 64 * 1024;

/// Whether one of the words occurs in the dead part of the stack below this call.
#[inline(never)]
fn left_behind(words: &[u64]) -> bool {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: the thread's stack is larger than DEPTH and was touched by leaves, so each read is of mapped memory.
    let dead: Vec<u8> =
        (1..DEPTH).rev().map(|i| unsafe { ((top - i) as *const u8).read_volatile() }).collect();
    let mut sorted = words.to_vec();
    sorted.sort_unstable();
    dead.windows(8).any(|w| sorted.binary_search(&u64::from_le_bytes(w.try_into().unwrap())).is_ok())
}

#[inline(never)]
fn clear() {
    black_box(&mut [0u8; DEPTH + 4096]);
}

/// Runs the call below a frame of 8 KiB, so that the search does not overwrite what the call leaves.
#[inline(never)]
fn deeper(call: &mut dyn FnMut()) {
    let pad = [0u8; 8192];
    black_box(&pad);
    call();
    black_box(&pad);
}

#[inline(never)]
fn leaves(words: &[u64], call: &mut dyn FnMut()) -> bool {
    clear();
    deeper(call);
    left_behind(words)
}

#[inline(never)]
fn leaves_a_copy(word: u64) {
    black_box(&mut [word; 8]);
}

/// One round of Keccak-f[1600], written apart from the crate. It gives the words that the round forms on its way.
fn round(s: &mut [u64; 25], constant: u64) -> Vec<u64> {
    const RHO: [u32; 25] =
        [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
    let c: Vec<u64> = (0..5).map(|x| s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]).collect();
    let d: Vec<u64> = (0..5).map(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)).collect();
    let mut words = [&s[..], &c, &d].concat();
    let mut b = [0u64; 25];
    for i in 0..25 {
        words.push(s[i] ^ d[i % 5]);
        b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = (s[i] ^ d[i % 5]).rotate_left(RHO[i]);
    }
    for i in 0..25 {
        s[i] = b[i] ^ (!b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    }
    s[0] ^= constant;
    words.extend(b);
    words
}

/// The words of the last two rounds on SHAKE256's state for one byte of input, and the first word of its output.
fn last_rounds(input: u8) -> (Vec<u64>, u64) {
    let (mut s, mut register, mut words) = ([0u64; 25], 1u8, Vec::new());
    s[0] = input as u64 | 0x1f << 8;
    s[16] = 0x80 << 56;
    for i in 0..24 {
        let mut constant = 0;
        for j in 0..7 {
            constant ^= ((register & 1) as u64) << ((1 << j) - 1);
            register = (register << 1) ^ if register >= 0x80 { 0x71 } else { 0 };
        }
        let formed = round(&mut s, constant);
        if i >= 22 {
            words.extend(formed);
        }
    }
    (words, s[0])
}

fn stream(input: u8) -> Stream {
    shake(136, &[&[input]])
}

fn on_a_large_stack(work: fn()) {
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

#[test]
fn one_permutation_leaves_no_word() {
    on_a_large_stack(|| {
        let (words, first) = last_rounds(1);
        let mut out = Box::new([0u8; 8]);
        assert!(!leaves(&words, &mut || stream(1).fill(&mut out[..])));
        assert_eq!(u64::from_le_bytes(*out), first);
        // The control: the search finds a word that a call leaves at that depth.
        assert!(leaves(&words, &mut || leaves_a_copy(words[100])));
    });
}

#[test]
fn four_permutations_leave_no_word() {
    on_a_large_stack(|| {
        let each: Vec<(Vec<u64>, u64)> = (1..5).map(last_rounds).collect();
        let words: Vec<u64> = each.iter().flat_map(|e| e.0.clone()).collect();
        let mut row = vec![0u64; 4];
        let mut four = || Four::new([stream(1), stream(2), stream(3), stream(4)]).words(&mut row);
        assert!(!leaves(&words, &mut four));
        assert_eq!(row, each.iter().map(|e| e.1).collect::<Vec<_>>());
    });
}

/// The word lies below the registers that the clearing call saves.
#[test]
fn a_cleared_call_leaves_no_word() {
    const WORD: u64 = 0x0123_4567_89ab_cdef;
    #[inline(never)]
    fn marks() {
        let pad = [0u8; 256];
        black_box(&pad);
        leaves_a_copy(!black_box(!WORD));
        black_box(&pad);
    }
    on_a_large_stack(|| {
        assert!(leaves(&[WORD], &mut marks));
        assert!(!leaves(&[WORD], &mut || clearing_near(marks)));
    });
}
