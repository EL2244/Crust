//! The known answers of moraine-flat.md, section 11, and the quick calls against the plain ones.
use super::*;
#[cfg(feature = "vector")]
use alloc::vec::Vec;

#[test]
fn a_stream_begins_with_its_known_answer() {
    let stream = pair_stream(0x119c_7cbe_3b3b_489f_u64.swap_bytes());
    assert_eq!((stream.len(), stream[0].swap_bytes()), (5_474, 0x27f6_bfc4_cfd1_cce9))
}
#[cfg(feature = "vector")]
fn words(n: u64) -> Vec<u64> {
    (1..=n).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect()
}
#[cfg(feature = "vector")]
#[test]
fn quick_streams_are_the_plain_ones() {
    for address in words(3) {
        assert_eq!(pair_stream(address), plain::pair_stream(address))
    }
}
#[cfg(all(feature = "vector", not(feature = "gf192")))]
#[test]
fn quick_digests_of_keys_are_the_plain_ones() {
    let keys: Vec<_> = (0..5).map(|i| core::array::from_fn(|j| (7 * j + i) as u8)).collect();
    for n in 0..=keys.len() {
        let name = list_name(&words(8 * n as u64));
        assert_eq!(name, plain::list_name(&words(8 * n as u64)));
        assert_eq!(key_digest(&name, &keys[..n]), plain::key_digest(&name, &keys[..n]))
    }
    assert_ne!(key_digest(&[1; 8], &keys[..2]), key_digest(&[1; 8], &keys[1..3]));
    assert_ne!(key_digest(&[1; 8], &keys[..2]), key_digest(&[2; 8], &keys[..2]))
}
#[cfg(all(feature = "vector", not(feature = "gf128")))]
#[test]
fn quick_keyed_calls_are_the_plain_ones() {
    let w = words(400);
    for n in [0, 1, 13, 14, 15, 16, 31, 120] {
        let quick = [list_name(&w[..n]), flat_id(&w[..n]), statement_key(134, &w[..n])];
        assert_eq!(
            quick,
            [plain::list_name(&w[..n]), plain::flat_id(&w[..n]), plain::statement_key(134, &w[..n])]
        )
    }
    let (key, at): (_, Vec<u32>) = (flat_id(&w), (3..14).collect());
    let (mut a, mut b) = (Chain::keyed(&key, 9), plain::Chain::keyed(&key, 9));
    for width in 1..=36 {
        let starts = [(a.tree_start(), b.tree_start()), (list_start(&key), plain::list_start(&key))];
        for (quick, start) in starts {
            let want = plain::tree_calls(&start, 17, 2, &at, &w, width);
            assert_eq!(tree_calls(&quick, 17, 2, &at, &w, width), want)
        }
        a.absorb_words(&w[..width]);
        b.absorb_words(&w[..width]);
        assert!((0..width).all(|_| a.squeeze() == b.squeeze()))
    }
}
