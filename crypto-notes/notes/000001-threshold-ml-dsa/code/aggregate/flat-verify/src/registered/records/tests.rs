//! Tests the record's field layout against moraine-flat-registered.md, section 2.

use super::*;

/// Checks the bit offsets of `rm_t` and `qt_t`, each field's modulus, and that 893 bits fit the record's words.
#[test]
fn fields_meet_the_text() {
    assert_eq!((remainder(8).at + 23, remainder(9).at, remainder(13).at + 41), (207, 207, 412));
    assert_eq!((quotient(0).at, quotient(9).at, quotient(13).at + 26), (448, 763, 893));
    assert_eq!((modulus(8), modulus(9), 893usize.div_ceil(64) <= WORDS), (fq::Q as u64, fp::P, true))
}
