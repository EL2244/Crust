//! The five ANDs of neighbours among the bits `x0, ..., x4` in Keccak's chi step.

use crate::tower::{G, W, product};
use crate::{Gate, Relation, Wire};

pub const X0: Wire = Wire::first(2);
pub const X1: Wire = X0.then(2);
pub const X2: Wire = X1.then(2);
pub const X3: Wire = X2.then(2);
pub const X4: Wire = X3.then(2);
/// The first four ANDs, as the coordinates of one element.
pub const FOUR: Wire = X4.then(4);
pub const FIFTH: Wire = FOUR.then(2);

pub static GATE: Gate = Gate {
    operands: &[X0, X1, X2, X3, X4],
    relations: &[
        Relation {
            result: FOUR,
            products: &[(1, X1, X0), (G, X1, X2), (W, X3, X2), (product(G, W), X3, X4)],
        },
        Relation { result: FIFTH, products: &[(1, X4, X0)] },
    ],
};
