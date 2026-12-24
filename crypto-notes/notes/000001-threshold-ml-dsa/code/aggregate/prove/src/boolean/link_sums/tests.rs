//! The sums over a slot's words against their definitions.
use super::*;
use crate::boolean::tests::{drawn, words};

/// Witnesses of 2^10 slots and 64 words with no tail, a uniform tail, a zero tail and zeros inside a batch of slots.
fn witnesses() -> Vec<(Witness, Tail)> {
    let make = |from: usize, zero: bool| {
        let mut w = Witness::new(10, 6);
        w.data[..1 << 16].copy_from_slice(&words(7, 1 << 16));
        for column in w.data[..1 << 16].chunks_mut(1 << 10) {
            let last = if zero { 0 } else { column[1023] };
            column[from..].fill(last)
        }
        w.active = if zero { from } else { 1 << 10 };
        let tail = Tail::of(&w, &[(0, 64)]);
        (w, tail)
    };
    let all = vec![make(1023, false), make(300, false), make(640, true), make(1001, true), make(77, true)];
    let tails = Vec::from_iter(all.iter().map(|(_, t)| (t.tail(), t.zero_tail())));
    assert_eq!(tails, [(1024, false), (320, false), (640, true), (1024, false), (128, true)]);
    all
}
/// Compares a kernel, on one thread and on five, with a sum for each slot.
fn same(fast: impl Fn(&Witness, &Tail) -> Vec<E> + Sync, plain: impl Fn(&Witness, usize) -> E) {
    for (w, tail) in witnesses() {
        let due = Vec::from_iter((0..1 << 10).map(|i| plain(&w, i)));
        for threads in [1, 5] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            assert!(pool.install(|| fast(&w, &tail)) == due, "{tail:?} on {threads} threads");
        }
    }
}
/// The sum of the weights on the set bits of the words from base on.
fn bits(w: &Witness, slot: usize, base: usize, m: &[E]) -> E {
    (0..m.len()).filter(|k| w.get(base + k / 64, slot) >> (k % 64) & 1 == 1).map(|k| m[k]).sum()
}

#[test]
fn row_sums_add_the_weights_of_set_bits() {
    let mut m = drawn(1, 64 * 37);
    m[64 * 4..64 * 5].fill(E::ZERO);
    m[64 * 9..64 * 10 - 1].fill(E::ZERO);
    same(|w, t| row_sums(w, t, 27, &m), |w, i| bits(w, i, 27, &m));
}
#[test]
fn product_sums_take_a_weight_for_each_word_and_bit() {
    let (mut by, each) = (drawn(2, 41), drawn(3, 64));
    by[6] = E::ZERO;
    let m = Vec::from_iter((0..64 * 41).map(|k| by[k / 64] * each[k % 64]));
    same(|w, t| product_sums(w, t, 23, &by, &each), |w, i| bits(w, i, 23, &m));
}
#[test]
fn word_sums_read_the_words_of_the_ranges_in_k() {
    let (a, ranges) = (drawn(4, 64), [(1, 4), (9, 9), (12, 35), (63, 64)]);
    let plain = |w: &Witness, i| ranges.iter().flat_map(|r| r.0..r.1).map(|j| a[j] * K(w.get(j, i))).sum();
    same(|w, t| word_sums(w, t, &ranges, &a), plain);
}
