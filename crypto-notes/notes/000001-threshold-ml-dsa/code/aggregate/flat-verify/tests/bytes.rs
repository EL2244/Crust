//! The whole flat forms share their outer labels with the forms of two layers and the tree, so no system byte repeats.
#![cfg(feature = "gf128")]
use aggregate_verify::prover;

#[test]
fn each_system_byte_names_one_set() {
    let layered = [
        prover::pins_module(),
        prover::pins_ring(),
        prover::any::pins(),
        prover::pins_tree(),
        prover::pins(),
    ];
    let mut bytes: Vec<u8> = layered.iter().flat_map(|pins| pins.iter().map(|p| p.class)).collect();
    bytes.extend(aggregate_flat_verify::pins::PINS.iter().map(|p| p.byte));
    assert_eq!(bytes.len(), 56 + 14);
    bytes.sort_unstable();
    bytes.dedup();
    assert_eq!(bytes.len(), 56 + 14)
}
