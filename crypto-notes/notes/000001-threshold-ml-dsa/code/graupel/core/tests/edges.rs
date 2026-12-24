//! The sizes of a group, the rounding of w and the count of offsets that the pick tries, at their edges.
use graupel::fips::{LEN_K, PK_BYTES, PublicKey, Q};
use graupel::key::GroupKey;
use graupel::pick::{Offsets, pick, round_w};

#[test]
fn a_group_key_holds_sizes_in_range_alone() {
    let reads = |sizes: [u8; 2]| {
        let mut bytes = vec![0; GroupKey::BYTES];
        bytes[64..66].copy_from_slice(&sizes);
        GroupKey::decode(&bytes).is_ok()
    };
    assert!([[2, 2], [2, 128], [128, 128]].into_iter().all(reads));
    assert!(![[1, 3], [4, 3], [2, 129], [130, 129]].into_iter().any(reads));
}

#[test]
fn each_value_of_w_rounds_as_a_division_does() {
    assert!((0..Q).all(|w| round_w(w) as u64 == ((w << 15) + Q) / (2 * Q) % (1 << 14)));
}

#[test]
fn the_pick_tries_a_sixteenth_offset() {
    let (offsets, w) = (Offsets::new(&PublicKey::decode(&[1; PK_BYTES])), [0; LEN_K]);
    // On this value of mu, which a search found, the first admissible challenge comes at try 16. tests/spent.rs holds a
    // message with no pick.
    let mut mu = [0; 64];
    mu[..8].copy_from_slice(&131_753_282u64.to_le_bytes());
    assert!(pick(&offsets, &mu, &w).is_some());
}
