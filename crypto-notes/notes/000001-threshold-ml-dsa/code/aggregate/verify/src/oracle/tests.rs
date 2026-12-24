//! The known answers of the specification, and the quick calls against the plain ones.
extern crate std;
use super::*;
use alloc::vec::Vec;
use core::cell::RefCell;

std::thread_local! {
    /// The count of words drawn on this thread, and the words that take the place of those from a given draw on.
    static PLANT: RefCell<(usize, usize, Vec<u64>)> = const { RefCell::new((0, 0, Vec::new())) };
}
/// The word that a test put in the place of the next drawn word.
pub(crate) fn planted() -> Option<u64> {
    PLANT.with_borrow_mut(|(drawn, from, words)| {
        *drawn += 1;
        words.get((*drawn - 1).checked_sub(*from)?).copied()
    })
}
/// The result of a run whose draws from number "from" on give these words, and its count of draws.
pub(crate) fn planting<T>(from: usize, words: &[u64], run: impl FnOnce() -> T) -> (T, usize) {
    PLANT.set((0, from, words.to_vec()));
    let result = run();
    (result, PLANT.take().0)
}

#[test]
fn known_answers() {
    let words: Vec<u64> = (1..=18).collect();
    let key = statement_key(24, &words);
    let mut chain = Chain::keyed(&key, 24);
    let row = chain.placed((1, 0), 18, &[5], &words);
    chain.absorb_words(&words);
    let first = [key[0], row[0][0], chain.squeeze()].map(u64::swap_bytes);
    assert_eq!(first, [0xc16f_6d98_fc70_122c, 0xcdcc_c3c5_100f_e0b2, 0x23ae_6292_69ac_c7fa]);
}

#[test]
fn plain_calls_are_those_of_the_hash_crate() {
    use aggregate_hash::{One, Strings, frame};
    let words: Vec<u64> = (1..=120).collect();
    for n in [0, 5, 6, 7, 13, 14, 15, 120] {
        let w = &words[..n];
        assert_eq!(plain::list_id(w), aggregate_hash::list_id(&One, w));
        assert_eq!(plain::any_id(w), aggregate_hash::any_id(&One, w));
        assert_eq!(plain::list_salt(0x77, w), aggregate_hash::list_salt(&One, 0x77, w));
        let key = plain::statement_key(9, w);
        assert_eq!(key, aggregate_hash::statement_key(&One, Strings::Outer, 9, w));
        let mut a = plain::Chain::keyed(&key, 9);
        let mut b = aggregate_hash::Chain::keyed(One, Strings::Outer, &key, 9);
        let row = |k: usize| w[k];
        let place = frame::tree_tail(17, 2, 5);
        let long: [u64; 6] = aggregate_hash::tree_call_from(&One, b.tree_start(), n, row, place);
        assert_eq!(a.placed_level3((17, 2), n, &[5], w), [long]);
        for _ in 0..2 {
            a.absorb_words(w);
            b.absorb_words(w);
            assert!((0..20).all(|_| a.squeeze() == b.squeeze()))
        }
    }
    assert_eq!(plain::any_salt(), aggregate_hash::any_salt(&One));
    for (stream, start, body) in [
        (Stream::Matrix, frame::MATRIX_START, &words[7..8]),
        (Stream::RingPair, frame::RING_PAIR_START, &words[7..8]),
        (Stream::AnyPair([1, 2, 3, 4, 5, 6, 7]), frame::ANY_PAIR_START, &words[..8]),
    ] {
        let mut out = [[0; 8]; 16];
        plain::streams(stream, &[8; 8], 1, &mut out);
        let block = aggregate_hash::stream_block(&One, &start, 1, body);
        assert!((0..8).all(|i| out[8 + i][0] == block[i]))
    }
}

#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[test]
fn quick_calls_are_the_plain_ones() {
    let mut r = crate::field::tests::Draws(3);
    let words: Vec<u64> = (0..400).map(|_| r.next()).collect();
    crate::keccak::tests::at_each_path(|level| {
        assert!(forms_agree(), "path {level}");
        for n in [0, 1, 13, 14, 15, 16, 31, 120] {
            let w = &words[..n];
            assert_eq!([list_id(w), any_id(w)], [plain::list_id(w), plain::any_id(w)]);
            assert_eq!([list_salt(0x7d, w), any_salt()], [plain::list_salt(0x7d, w), plain::any_salt()]);
        }
        for stream in [Stream::Matrix, Stream::RingPair, Stream::AnyPair(r.words())] {
            let (at, mut a, mut b) = (r.words(), [[0; 8]; 24], [[0; 8]; 24]);
            streams(stream, &at, 7, &mut a);
            plain::streams(stream, &at, 7, &mut b);
            assert!(a.iter().zip(&b).all(|(x, y)| x[..7] == y[..7]), "path {level}");
        }
        let (key, index): (_, Vec<u64>) = (r.words(), (3..14).collect());
        let (mut a, mut b) = (Chain::keyed(&key, 9), plain::Chain::keyed(&key, 9));
        for width in [8, 12, 13, 14, 36] {
            assert_eq!(a.placed((17, 2), width, &index, &words), b.placed((17, 2), width, &index, &words));
            let long = a.placed_level3((1, 0), width, &index, &words);
            assert_eq!(long, b.placed_level3((1, 0), width, &index, &words));
            a.absorb(width as u64);
            b.absorb(width as u64);
            assert!((0..width).all(|_| a.squeeze() == b.squeeze()), "path {level}");
        }
    })
}
