//! The bound on a stored table is met.

use chain_prepared::{
    board::max_stored,
    posts::store,
    service::{identity, setup},
};
use varve::{
    Plan,
    wire::{CAPSULE, VERIFYING},
};

#[test]
fn the_longest_stored_table_has_the_bytes_of_its_bound() {
    let listings: Vec<_> = (0..4).map(|i| identity(&[i; 32]).1).collect();
    let setup = setup(Plan::plain(8), &[1; 48], 1, &listings).unwrap();
    let joins = vec![0; 4 * (1 + CAPSULE + 2 * VERIFYING)];
    assert_eq!(store(&joins, &[0; 100]).len(), max_stored(&setup, 100));
}
