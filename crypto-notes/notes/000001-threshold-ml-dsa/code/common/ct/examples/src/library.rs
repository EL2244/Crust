//! A library for the control. The report tells a library from the program that runs it by the folder src.
use std::hint::black_box;

pub struct Key(#[allow(dead_code)] pub [u64; 2]);

pub struct Pad(#[allow(dead_code)] pub [u64; 6]);

pub struct Share(#[allow(dead_code)] pub [u64; 2]);

pub struct Mask(#[allow(dead_code)] pub [u64; 3]);

/// Small numbers in wide words, as in a vector modulo q.
#[inline(never)]
pub fn frees(x: u64) {
    drop(black_box(vec![x as u32 & 0xffff; 4]));
    black_box(());
}

#[inline(never)]
pub fn grows(x: u64) -> usize {
    let mut words = black_box(vec![x; 4]);
    words.push(0);
    words.fill(0);
    black_box(words).len()
}

/// The same size at the same depth, so that only the caller tells the two growths apart.
#[inline(never)]
pub fn twin(x: u64) -> usize {
    let mut words = black_box(vec![x; 4]);
    words.push(1);
    words.fill(0);
    black_box(words).len()
}

#[inline(never)]
pub fn hands(words: usize, x: u64) -> Vec<u64> {
    black_box(vec![x; words])
}

#[inline(never)]
pub fn key(x: u64) -> Box<Key> {
    black_box(Box::new(Key([x; 2])))
}

#[inline(never)]
pub fn pad(x: u64) -> Box<Pad> {
    black_box(Box::new(Pad([x; 6])))
}
