//! Key tags that a giver sends are read with one verdict on the whole set: a value of q at any place refuses the
//! set, beside a twin with q - 1 at that place, and the bytes of a true set read back.
use nunatak_stateless::keygen::key::read_key_tags;
use nunatak_stateless::params::Q;
use nunatak_stateless::tags::{LASTING, TAG_BYTES, encode};

/// A set of zeros with one value put at one place.
fn set_with(place: usize, value: u32) -> Vec<u8> {
    let mut bytes = vec![0u8; LASTING * TAG_BYTES];
    bytes[3 * place..3 * place + 3].copy_from_slice(&value.to_le_bytes()[..3]);
    bytes
}

#[test]
fn a_value_of_q_or_more_refuses_the_set() {
    let last = LASTING * TAG_BYTES / 3 - 1;
    for place in [0, 8, 9, last / 2, last] {
        for value in [Q, (1 << 24) - 1] {
            assert!(read_key_tags(&set_with(place, value)).is_none(), "value {value} at {place}");
        }
    }
}

#[test]
fn twin_a_set_of_values_below_q_reads_back() {
    let last = LASTING * TAG_BYTES / 3 - 1;
    for place in [0, 8, 9, last / 2, last] {
        let bytes = set_with(place, Q - 1);
        let set = read_key_tags(&bytes).expect("a set below q");
        let mut again = Vec::new();
        for t in &set {
            encode(t, &mut again);
        }
        assert!(again == bytes, "the set at {place} reads back");
    }
    assert!(read_key_tags(&set_with(0, 0)[1..]).is_none());
}
