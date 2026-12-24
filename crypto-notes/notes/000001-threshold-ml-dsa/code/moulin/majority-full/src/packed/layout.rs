//! How packed values lie in slots and units, as in section 1 of the packed form. A revealed vector lists the
//! k slots of each packed value together: slot s of value j is at place k j + s. A unit of 256 coefficients
//! fills c = ceil(256 / k) packed values, where slot s of value i holds coefficient c s + i. The places of a
//! unit from 256 on are spare.
use crate::field::Scalar;
use crate::hadamard::SYLVESTER;

/// Maps place `y` in coefficient order to its place in slot order. Units of c k places follow one another,
/// and within a unit, coefficient p lies in packed value p % c at slot p / c.
pub fn unit_place(k: usize, y: usize) -> usize {
    let c = SYLVESTER.div_ceil(k);
    let p = y % (c * k);
    y - p + k * (p % c) + p / c
}

/// Reads a vector in slot order back in coefficient order: the first 256 coefficients of each unit, unit
/// after unit, with the spare places dropped.
pub fn by_coefficient<F: Scalar>(k: usize, x: &[F]) -> Vec<F> {
    let size = SYLVESTER.div_ceil(k) * k;
    assert_eq!(x.len() % size, 0, "a reveal holds whole units");
    let mut out = Vec::with_capacity(x.len() / size * SYLVESTER);
    for u in 0..x.len() / size {
        for p in 0..SYLVESTER {
            out.push(x[unit_place(k, size * u + p)]);
        }
    }
    out
}

/// Returns `count` values that hold the entries of `x` at the matching `places` and zero at all other places.
pub fn filled<F: Scalar>(count: usize, places: &[usize], x: &[F]) -> Vec<F> {
    assert_eq!(places.len(), x.len(), "each value has a place");
    let mut out = vec![F::ZERO; count];
    for i in 0..places.len() {
        out[places[i]] = x[i];
    }
    out
}
