//! Keys with a short matrix, which no known key has.

use super::*;
use crate::run::Serial;

/// Some keys, of which the one at index 1 has a short matrix if short is set.
#[expect(clippy::vec_box, reason = "as expand gives them")]
pub(crate) fn keys(count: u8, short: bool) -> Vec<Box<Key>> {
    let list: Vec<[u8; KEY_BYTES]> = (0..count).map(|i| [i; KEY_BYTES]).collect();
    let mut keys = expand(&list, &Serial).unwrap();
    if short {
        keys[1].matrix.clear()
    }
    keys
}
#[cfg(not(feature = "gf192"))]
#[test]
fn a_short_matrix_is_refused_at_a_set_index() {
    let kind = crate::pins::PINS[0].kind();
    let verdict = |short: bool, bitmap: u8| {
        let held = Held { keys: keys(3, short), digest: [0; KEY_DIGEST] };
        let object = [bitmap, 0, 0, 0, 0, 0, 0, 0];
        crate::verify(kind, &held, crate::Messages::One(b"m"), &object, &Serial).unwrap_err()
    };
    let later = Refused::Proof(crate::Check::ObjectShort);
    assert_eq!([verdict(true, 3), verdict(true, 5), verdict(false, 3)], [Refused::Address, later, later])
}
