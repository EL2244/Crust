//! Arguments of the wrong shape are refused.

#[path = "support/shapes.rs"]
#[expect(dead_code)]
mod shapes;

use std::panic::catch_unwind;
use tf_core::BitMatrix;
use tf_mpc::{Shared, clear::Clear};

#[test]
fn the_box_in_the_clear_refuses_them() {
    shapes::assert_refused(|net| Clear::new(net, [0; 32]));
}

#[test]
fn planes_must_fit() {
    let plane = |rows| BitMatrix::zero(rows, 64);
    for rows in [1, 3] {
        assert!(catch_unwind(|| Shared::from_planes(vec![plane(2), plane(rows)])).is_err());
        assert!(catch_unwind(|| Shared::zero(2, 1, 64) ^ &Shared::zero(rows, 1, 64)).is_err());
        assert!(catch_unwind(|| Shared::zero(2, 1, 64).add_public(&vec![false; rows], &plane(1))).is_err());
    }
}
