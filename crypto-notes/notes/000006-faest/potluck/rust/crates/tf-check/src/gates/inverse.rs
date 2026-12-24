//! Inversion in the AES field.
//!
//! Write the conjugate of the input over GF(16) as `a + b Y`, with `Y^2 = Y + NU`. The inverse is
//! `t a + t b Y`, where `t` inverts the norm `a^2 + a b + NU b^2`. In the same way, if `c + d w` is the
//! conjugate of that norm over GF(4), then `t = s c + s d w`, where `s` inverts `c^2 + c d + g d^2`.
//! Inversion in GF(4) is squaring, which is linear.

use crate::tower::{G, W, product};
use crate::{Gate, Relation, Wire};

pub const A: Wire = Wire::first(4);
pub const B: Wire = A.then(4);
pub const C: Wire = B.then(2);
pub const D: Wire = C.then(2);
pub const S: Wire = D.then(2);
pub const T: Wire = S.then(4);
pub const AB: Wire = T.then(4);
pub const CD: Wire = AB.then(2);
pub const TA: Wire = CD.then(4);
pub const TB: Wire = TA.then(4);

pub static GATE: Gate = Gate {
    operands: &[A, B, C, D, S, T],
    relations: &[
        Relation { result: AB, products: &[(1, A, B)] },
        Relation { result: CD, products: &[(1, C, D)] },
        Relation { result: T, products: &[(1, S, C), (W, S, D)] },
        Relation { result: TA, products: &[(1, T, A)] },
        Relation { result: TB, products: &[(1, T, B)] },
    ],
};

pub const NU: usize = product(G, W);

/// The images of the basis vectors `$x` under a linear map.
macro_rules! images {
    ($count:literal, |$x:ident| $image:expr) => {{
        let (mut images, mut i) = ([0; $count], 0);
        while i < $count {
            let $x: usize = 1 << i;
            images[i] = $image;
            i += 1;
        }
        images
    }};
}

/// `1, g, w, g w`, and the same times `Y`, as bytes of the AES field.
pub const TO_BYTE: [usize; 8] = [0x01, 0xbd, 0xe0, 0xed, 0x43, 0x48, 0x05, 0x7f];
/// From a byte to `a` and `b`.
pub const CONJUGATE_BYTE: [usize; 8] = [0x01, 0x7a, 0x45, 0x48, 0x60, 0xf4, 0x6a, 0x9a];
/// From the norm to `c` and `d`.
pub const CONJUGATE_NORM: [usize; 4] = images!(4, |x| x ^ (x >> 2));
/// `a^2 + NU b^2`.
pub const OUTER_SQUARES: [usize; 8] = images!(8, |x| square(x % 16) ^ product(NU, square(x / 16)));
/// `c^2 + g d^2`.
pub const INNER_SQUARES: [usize; 4] = images!(4, |x| square(x % 4) ^ product(G, square(x / 4)));
pub const INVERT: [usize; 2] = images!(2, |x| square(x));

const fn square(x: usize) -> usize {
    product(x, x)
}
