//! An index with no key, or with a short matrix, is absent: its rows are zero but for row 36.

use super::*;
use crate::keys::short::keys;

#[test]
fn absent_indices_hold_the_value_16() {
    let (whole, short) = (keys(2, false), keys(2, true));
    let values = |keys: &[Box<Key>], index: usize| {
        let nibbles = nibble_rows(keys, 6, &crate::Serial);
        let at = |x: usize| coefficient(keys, &nibbles, x / 64, index, x % 64);
        (0..64 * crate::registered::COLUMNS).map(at).collect::<Vec<_>>()
    };
    let mut row = core::array::from_fn(|u| if u < 128 { 16 } else { 0 });
    mldsa::ntt(&mut row);
    let mut absent = alloc::vec![0; 64 * crate::registered::COLUMNS];
    for i in 0..256 {
        absent[36 * 256 + i] = row[i].into()
    }
    assert!(values(&whole, 2) == absent && values(&short, 1) == absent);
    assert!(values(&whole, 1) != absent && values(&short, 0) == values(&whole, 0))
}
