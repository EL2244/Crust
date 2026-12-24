//! Arguments of the wrong shape are a fault of the caller. Tests include this file by its path.

use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_core::BitMatrix;
use tf_mpc::{Abb, Field, Input, Product};
use tf_net::{Net, memory};

type Call = fn(&mut dyn Abb, [usize; 2], [usize; 2]) -> bool;

/// Panics unless each call panics at some party of a box and succeeds at none.
pub fn assert_refused<B: Abb>(start: impl Fn(Net) -> B + Sync) {
    let product: Call = |abb, [a, b], [c, d]| {
        let (scalar, vector) = (abb.random(a, b).unwrap(), abb.random(c, d).unwrap());
        abb.mul(&[Product { field: Field::Gf4, scalar: &scalar, vector: &vector }]).is_ok()
    };
    let large: Call = |abb, [a, b], [c, d]| {
        let (x, y) = (abb.random(a, b).unwrap(), abb.random(c, d).unwrap());
        abb.gf128_mul(&x, &y).is_ok()
    };
    let chi: Call = |abb, [rows, lanes], _| {
        let x = abb.random(rows, lanes).unwrap();
        abb.chi(&x).is_ok()
    };
    let inverse: Call = |abb, [rows, lanes], _| {
        let x = abb.random(rows, lanes).unwrap();
        abb.gf256_inverse(&x).is_ok()
    };
    let public: Call = |abb, [a, b], [c, d]| {
        let mut x = abb.random(a, b).unwrap();
        abb.add_public(&mut x, &BitMatrix::zero(c, d));
        true
    };
    let calls = [
        (product, [[1, 64], [2, 64]]),
        (product, [[3, 64], [2, 64]]),
        (product, [[2, 64], [3, 64]]),
        (product, [[2, 63], [2, 64]]),
        (product, [[2, 64], [2, 63]]),
        (large, [[2, 127], [2, 128]]),
        (large, [[2, 129], [2, 128]]),
        (large, [[2, 128], [2, 127]]),
        (large, [[2, 128], [2, 129]]),
        (large, [[1, 128], [2, 128]]),
        (large, [[2, 128], [1, 128]]),
        (chi, [[6, 64]; 2]),
        (inverse, [[9, 64]; 2]),
        (public, [[2, 64], [1, 128]]),
        (public, [[1, 64], [1, 63]]),
    ];
    for (index, (call, [first, second])) in calls.into_iter().enumerate() {
        let outcomes = memory::run(3, |net| {
            let mut abb = start(net);
            catch_unwind(AssertUnwindSafe(|| call(&mut abb, first, second))).ok()
        });
        assert!(outcomes.contains(&None) && !outcomes.contains(&Some(true)), "call {index}");
    }
}

/// The same for an input whose owner is unknown, gives no value or is not alone in giving one.
pub fn assert_inputs_refused<B: Abb>(start: impl Fn(Net) -> B + Sync) {
    let value = BitMatrix::zero(1, 64);
    for (owner, given, refusing) in
        [(3, false, [true; 3]), (0, false, [true, false, false]), (0, true, [false, true, true])]
    {
        let refused = |net| {
            let (mut abb, input) =
                (start(net), Input { owner, shape: (1, 64), value: given.then_some(&value) });
            catch_unwind(AssertUnwindSafe(|| _ = abb.input(&[input]))).is_err()
        };
        assert_eq!(memory::run(3, refused), refusing);
    }
}
