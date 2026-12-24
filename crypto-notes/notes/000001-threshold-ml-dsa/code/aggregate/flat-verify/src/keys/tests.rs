//! The two forms of the expansion give the same keys.

use super::*;
use crate::run::Serial;

#[test]
fn the_forms_hold_keys_alike() {
    let list: Vec<[u8; KEY_BYTES]> =
        (0..11u8).map(|i| crate::mldsa::Shake256::new(&[&[i]]).bytes()).collect();
    let parts = |keys: Vec<Box<Key>>| keys.into_iter().map(|k| (k.rows, k.matrix, k.tr)).collect::<Vec<_>>();
    assert!(parts(plain::expand(&list, &Serial).unwrap()) == parts(quick::expand(&list, &Serial).unwrap()))
}
