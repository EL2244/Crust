//! The rule of the repair as types: a value that mixes a received word with a secret has no comparison and no lift.
//!
//! The repaired step compiles:
//!
//! ```
//! use reshare_leak::{Q, typed::{Point, Received, Secret}};
//! fn receive(x: Received, pads: Secret) -> Option<Point> {
//!     if x.public() >= 2 * Q {
//!         return None;
//!     }
//!     Some(x.minus(pads).modulo_q())
//! }
//! ```
//!
//! Three forms must not compile. Each has a twin that differs from it in the forbidden line alone and compiles, so
//! the form fails at that line and not at a name or an import. Rustdoc checks the error code after `compile_fail`
//! only on nightly, so on the pinned stable toolchain these tests show that each form fails, and the twins show where.
//!
//! A refusal after the pads are removed does not compile, since a mixed value has no public reading:
//!
//! ```compile_fail,E0599
//! use reshare_leak::{Q, typed::{Point, Received, Secret}};
//! fn receive(x: Received, pads: Secret) -> Option<Point> {
//!     let word = x.public();
//!     let mixed = x.minus(pads);
//!     if mixed.public() >= 2 * Q {
//!         return None;
//!     }
//!     Some(mixed.modulo_q())
//! }
//! ```
//!
//! Its twin tests the word, read before the pads are removed, and compiles:
//!
//! ```
//! use reshare_leak::{Q, typed::{Point, Received, Secret}};
//! fn receive(x: Received, pads: Secret) -> Option<Point> {
//!     let word = x.public();
//!     let mixed = x.minus(pads);
//!     if word >= 2 * Q {
//!         return None;
//!     }
//!     Some(mixed.modulo_q())
//! }
//! ```
//!
//! The centred lift does not compile, since its branch compares a mixed value:
//!
//! ```compile_fail,E0369
//! use reshare_leak::{P, typed::{Received, Secret}};
//! fn wraps(x: Received, pads: Secret) -> bool {
//!     x.minus(pads) > Received::new(P / 2).minus(Secret::new(0))
//! }
//! ```
//!
//! Its twin compares the points that the two values give the check, and compiles:
//!
//! ```
//! use reshare_leak::{P, typed::{Received, Secret}};
//! fn wraps(x: Received, pads: Secret) -> bool {
//!     x.minus(pads).modulo_q().release_to_check() > Received::new(P / 2).minus(Secret::new(0)).modulo_q().release_to_check()
//! }
//! ```
//!
//! Nor does a lift that reads the exact integer, since the field of a mixed value is out of reach:
//!
//! ```compile_fail,E0616
//! use reshare_leak::{P, typed::{Received, Secret}};
//! fn wraps(x: Received, pads: Secret) -> bool {
//!     x.minus(pads).0 > (P / 2) as i128
//! }
//! ```
//!
//! Its twin reads the point that the check is given, and compiles:
//!
//! ```
//! use reshare_leak::{P, typed::{Received, Secret}};
//! fn wraps(x: Received, pads: Secret) -> bool {
//!     x.minus(pads).modulo_q().release_to_check() > P / 2
//! }
//! ```
use crate::Q;

/// A word from the wire. Its sender chose it, so any function of it alone is public.
pub struct Received(u64);

/// A secret of this party. It has no reading and no comparison.
pub struct Secret(u64);

/// A received word combined with a secret, as an exact integer.
pub struct Mixed(i128);

/// A mixed value modulo q.
pub struct Point(u64);

impl Received {
    /// Marks a word as received.
    pub fn new(x: u64) -> Received {
        Received(x)
    }

    /// The word itself.
    pub fn public(&self) -> u64 {
        self.0
    }

    /// Removes a secret.
    pub fn minus(self, secret: Secret) -> Mixed {
        Mixed(self.0 as i128 - secret.0 as i128)
    }
}

impl Secret {
    /// Marks a value as secret.
    pub fn new(value: u64) -> Secret {
        Secret(value)
    }
}

impl Mixed {
    /// The one change of modulus on offer, from the integers to residues, which respects addition.
    pub fn modulo_q(self) -> Point {
        Point(self.0.rem_euclid(Q as i128) as u64)
    }
}

impl Point {
    /// Hands the point to the check. Each such exit needs its own line in the simulator: here, the point is off the
    /// line by the delivered word less the honest sum, which the adversary knows.
    pub fn release_to_check(self) -> u64 {
        self.0
    }
}

/// The repaired step over these types.
pub fn receive_typed(x: Received, pads: Secret, dealers: u16) -> Option<Point> {
    if x.public() >= dealers as u64 * Q {
        return None;
    }
    Some(x.minus(pads).modulo_q())
}
