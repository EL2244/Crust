//! The streams give the pairs that the verifier's crate draws.
use aggregate_verify::Serial;
use aggregate_verify::prover::table_pairs;
use table_from_keys::{BYTES, WORDS, eight_streams};

const P: u64 = 8_380_417 * 8_257_537;
const PAIR: usize = 8192;

/// The kept draws of eight positions: integers of 6 bytes, modulo 2^46, that lie below P.
fn kept(salt: &[u64; 7], first: u64) -> [Vec<u64>; 8] {
    let mut words = Box::new([[0; 8]; WORDS]);
    eight_streams(salt, first, &mut words);
    core::array::from_fn(|l| {
        let bytes: Vec<u8> = words.iter().flat_map(|w| w[l].to_le_bytes()).take(BYTES).collect();
        let draw = |d: &[u8; 6]| d.iter().rev().fold(0, |v, &b| v << 8 | u64::from(b)) % (1 << 46);
        bytes.as_chunks().0.iter().map(draw).filter(|&v| v < P).collect()
    })
}
fn pairs(salt: &[u64; 7], first: u64) -> Vec<u64> {
    kept(salt, first).iter().flat_map(|draws| draws.iter().copied().take(PAIR)).collect()
}

#[test]
fn streams_give_the_drawn_pairs() {
    let (salt, slots) = ([1, 2, 3, 4, 5, 6, 7], (16..24).collect::<Vec<u64>>());
    let drawn = table_pairs(&salt, &slots, &Serial).unwrap();
    assert_eq!(pairs(&salt, 16), drawn);
    assert_ne!(pairs(&salt, 17), drawn);
    assert_ne!(pairs(&[1, 2, 3, 4, 5, 6, 8], 16), drawn);
}

#[test]
fn a_pair_takes_nearly_all_of_its_stream() {
    for draws in kept(&[1; 7], 0) {
        assert!(PAIR <= draws.len() && draws.len() < PAIR + PAIR / 20)
    }
}
