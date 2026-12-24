//! Mixing of packed units: the Sylvester-Hadamard matrix on the first 256 places of each unit (`mix_units`).
//! This serves the mixing masks of Algorithm 2 and the mixed products of section 3 of the packed form.
//!
//! A unit is c polynomials, where c is the least number with c k >= 256 for k slots. Place p of a unit is
//! slot p / c of its polynomial p % c, and the places from 256 on are spare. Values at slots lie as in
//! layout.rs: value k j + s is slot s of polynomial j. The map works on one-word integers, as those of
//! hadamard.rs do, and branches on no value, since a dealer's targets and a party's shares are secret.
use crate::field::{Fp, P};
use crate::hadamard::{self, SYLVESTER};
use crate::secret::Secret;

use super::layout::unit_place;

/// The number c of polynomials in a unit when each polynomial has k slots.
fn unit_width(k: usize) -> usize {
    SYLVESTER.div_ceil(k)
}

/// A multiple of P that exceeds the size of every sum in this file, so that each sum plus it is positive. A
/// sum of 256 centred values lies within 128 P of 0, and 384 P stays below 2^53.
const LIFT: i64 = (P << 8) as i64;

/// 1/256 modulo P, the factor of a dealer's mixing targets. Since 256 divides P - 1, 256 (P - (P - 1)/256) =
/// 255 P + 1.
pub const OVER_256: Fp = Fp::residue(P - (P - 1) / SYLVESTER as u64);

/// Replaces the first 256 places of each unit of `x` by `factor` times their Sylvester-Hadamard transform, in
/// place. The spare places keep their values. The coordinator uses factor 1 to return the values of a mixed
/// product, and a dealer uses `OVER_256` to form its mixing targets.
pub fn mix_units(k: usize, x: &mut [Fp], factor: Fp) {
    let c = unit_width(k);
    assert!(k >= 2 && x.len() % (c * k) == 0, "the values fill whole units");
    let mut row = Secret::new(vec![0i64; SYLVESTER]);
    for u in 0..x.len() / (c * k) {
        for p in 0..SYLVESTER {
            row[p] = x[unit_place(k, c * k * u + p)].centred();
        }
        hadamard::sylvester(&mut row);
        for p in 0..SYLVESTER {
            x[unit_place(k, c * k * u + p)] = Fp::reduce(row[p].wrapping_add(LIFT) as u64) * factor;
        }
    }
}
