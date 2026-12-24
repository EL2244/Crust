//! No block that a call frees holds a secret. An allocator seeks chosen words in the blocks that go.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

use moulin_core::field::{F3, Fp, weigh};
use moulin_core::fips::{LEN_K, Matrix};
use moulin_core::hash::{Stream, draws_into, g};
use moulin_core::pack::{Vector, read_into, write_values};
use moulin_core::pick::{OffsetTable, scores};
use moulin_core::secret::Secret;
use moulin_core::shamir::{Fit, symbols};

thread_local! {
    /// The words that are sought, in rising order, and the size of the blocks that must hold zeros alone.
    static SOUGHT: Cell<Option<(&'static [u64], usize)>> = const { Cell::new(None) };
    /// The blocks that went with a sought word or with other bytes than zeros, and those of the size that went clean.
    static GONE: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
}

/// The allocator. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some((words, size))) = SOUGHT.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let word = |w: &[u8]| u64::from_le_bytes(w.try_into().unwrap());
            let sized = layout.size() == size;
            let stained = bytes.windows(8).any(|w| words.binary_search(&word(w)).is_ok())
                || sized && bytes.iter().any(|&byte| byte != 0);
            let [found, clean] = GONE.get();
            GONE.set([found + stained as usize, clean + (sized && !stained) as usize]);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn watched(mut words: Vec<u64>, size: usize, call: impl FnOnce()) -> [usize; 2] {
    words.sort_unstable();
    SOUGHT.set(Some((words.leak(), size)));
    GONE.set([0; 2]);
    call();
    SOUGHT.set(None);
    GONE.get()
}

/// The count of freed blocks that hold one of the words.
fn found(words: impl IntoIterator<Item = u64>, call: impl FnOnce()) -> usize {
    watched(words.into_iter().collect(), 0, call)[0]
}

fn stream(name: &str) -> Stream {
    g("core/test", &[name.as_bytes()])
}

fn values(name: &str, count: usize) -> Vec<Fp> {
    stream(name).values(count).to_vec()
}

fn words(values: &[Fp]) -> Vec<u64> {
    values.iter().map(|x| x.value()).collect()
}

#[test]
fn the_search_sees_a_plain_vector_that_goes_or_grows() {
    let plain = values("control", 4);
    assert_eq!(found(words(&plain), || drop(black_box(plain.clone()))), 1);
    let mut list = plain.clone();
    assert_eq!(found(words(&plain), || list.reserve(1)), 1);
    assert_eq!(watched(Vec::new(), 32, || drop(black_box(plain.clone()))), [1, 0]);
}

#[test]
fn columns_that_do_not_fit_are_wiped() {
    let parties = [1, 2, 3, 5];
    let mut rows = symbols(&values("columns", 30), &parties, 2);
    for fit in [Fit::at_zero(&parties, 2), Fit::coefficients(&parties, 2)] {
        let opened = words(&fit.open(&rows).unwrap());
        rows[35] = rows[35] + Fp::ONE;
        assert_eq!(found(opened, || assert!(fit.open(&rows).is_none())), 0);
        rows[35] = rows[35] - Fp::ONE;
    }
}

#[test]
fn a_full_list_is_wiped_when_a_call_appends() {
    let (held, more) = (stream("held").bytes::<64>(), values("more", 9));
    let sought = || held.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()));
    let appended = |call: &dyn Fn(&mut Vec<u8>)| {
        let mut list = Secret::new(held.to_vec());
        let count = found(sought(), || call(&mut list));
        assert!(list.len() > 64 && list[..64] == held);
        count
    };
    assert_eq!(appended(&|list| Vector::values(9).write_values(list, &more)), 0);
    assert_eq!(appended(&|list| Vector::values(9).write_words(list, &words(&more))), 0);
    assert_eq!(appended(&|list| Vector::integers(2, 100).write_wide(list, &[1, 2])), 0);
    let (mut list, bytes) = (Secret::new(values("list", 5)), write_values(&more));
    assert_eq!(found(words(&list), || read_into(&bytes, &mut list)), 0);
    assert!(list[..5] == values("list", 5) && list[5..] == more);
}

#[test]
fn the_powers_of_a_challenge_are_wiped() {
    let (r, vector) = (F3::at(&values("challenge", 3), 0), values("vector", 300));
    let powers = [r, r * r, r * r * r].map(|x| words(&x.0)).concat();
    assert_eq!(found(powers, || assert!(weigh(r, &vector, &vector) != r)), 0);
}

#[test]
fn the_phases_under_scores_are_wiped() {
    let (table, w) = (OffsetTable::new(&Matrix::expand(&[7; 32])), vec![77; LEN_K]);
    assert_eq!(watched(Vec::new(), 2 * LEN_K, || drop(scores(&table, 122, &w))), [0, 16]);
}

#[test]
fn draws_leave_no_value_and_no_word_of_a_stream() {
    let (names, mut into) = (["a", "b", "c"], vec![Fp::ZERO; 600]);
    let drawn = names.map(|name| words(&values(name, 400))).concat();
    let read = names.map(|name| stream(name).bytes::<2_400>()).concat();
    let read = read.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()));
    let streams = Vec::from(names.map(stream));
    let draw = || draws_into(streams, 200, &mut into, &[0, 200, 400], &[true; 3]);
    assert_eq!(found(read.chain(drawn), draw), 0);
    assert!(into[200..400] == values("b", 200));
}
