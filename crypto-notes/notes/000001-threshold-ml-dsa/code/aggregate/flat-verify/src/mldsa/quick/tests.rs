//! Tests against the plain forms, and of the rejection that keeps only draws below q when a block of SHAKE words is cut into 3-byte draws.

use super::*;

#[test]
fn a_block_keeps_the_draws_below_q() {
    for (place, value) in (0..EACH).flat_map(|i| [(i, Q - 1), (i, Q), (i, Q | 1 << 23)]) {
        let draw = |i: usize| if i == place { value } else { i as u32 };
        let bytes: [[u8; 3]; EACH] = from_fn(|i| from_fn(|b| (draw(i) >> (8 * b)) as u8));
        let words = bytes.as_flattened().as_chunks().0;
        let block = from_fn(|i| u64::from_le_bytes(words[i]));
        for (draws, n) in [(EACH, 0), (EACH, N - 1), (16, 7)] {
            let want: Vec<u32> = (0..draws).map(draw).filter(|z| *z < Q).collect();
            let mut kept = [0; N + EACH];
            assert_eq!(keep_below_q(&block, draws, &mut kept, n), n + want.len());
            assert_eq!(kept[n..n + want.len()], want)
        }
    }
}
#[test]
fn the_forms_expand_keys_alike() {
    let keys: Vec<[u8; KEY_BYTES]> = (0..9u8).map(|i| Shake256::new(&[&[i]]).bytes()).collect();
    assert_eq!(key_hashes(&keys), super::super::plain::key_hashes(&keys));
    for pk in &keys {
        assert!(expand_key(pk) == super::super::plain::expand_key(pk))
    }
}
