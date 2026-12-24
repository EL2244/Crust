//! A plain product `z = x y`.

use crate::{Gate, Relation, Wire};

pub const X: Wire = Wire::first(4);
pub const Y: Wire = X.then(4);
pub const Z: Wire = Y.then(4);

/// A scalar times four rows of a vector, read as one element of GF(16) whatever their field.
pub static GATE: Gate =
    Gate { operands: &[X, Y], relations: &[Relation { result: Z, products: &[(1, X, Y)] }] };

/// Between the basis `1, w, w^2, w^3` of `tf_mpc::Field::Gf16` and that of the tower.
pub const TO_TOWER: [usize; 4] = [0b0001, 0b0100, 0b0110, 0b1110];
pub const FROM_TOWER: [usize; 4] = [0b0001, 0b0110, 0b0010, 0b1100];
