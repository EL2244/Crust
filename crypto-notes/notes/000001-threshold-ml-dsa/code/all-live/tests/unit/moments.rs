//! The moments of the acceptance ratio that a table gives, a clipped rule as the control, and a toy row whose nonces
//! are so narrow that samples show the moments of accepted responses.
use crate::accept::entry;
use crate::params::{Pieces, Row};

/// The mean of f over the cell from a to a + width under the normal density, times the cell's mass.
pub(super) fn mass(a: f64, width: f64, f: impl Fn(f64) -> f64) -> f64 {
    let nodes = [0.0, 0.538469310105683, 0.906179845938664];
    let weights = [0.568888888888889, 0.478628670499366, 0.236926885056189];
    let at = |x: f64| f(x) * (-x * x / 2.0).exp() / (2.0 * std::f64::consts::PI).sqrt();
    let (middle, half) = (a + width / 2.0, width / 2.0);
    let side = |k: usize| weights[k] * (at(middle - half * nodes[k]) + at(middle + half * nodes[k]));
    half * (weights[0] * at(middle) + side(1) + side(2))
}

/// The pass rate and the Hermite coefficients 1 to 3 of the acceptance ratio, from what entry gives in each cell.
pub(super) fn coefficients(row: &Row) -> [f64; 4] {
    let (z, b, m) = (32.0 * row.variance as f64, row.bound as f64 / 1e4, row.cells as f64);
    let mut sums = [0.0; 4];
    for j in 0..80 * row.cells {
        let a = j as f64 / (4.0 * m) - 10.0;
        let chance = entry(row, ((a + 0.1 / m) * b * z) as i64, 1, 0) as f64 / 2f64.powi(63);
        for order in 0..4 {
            sums[order] += chance * mass(a, 0.25 / m, |x| hermite(x + b)[order]);
        }
    }
    [sums[0], sums[1] / sums[0], sums[2] / sums[0], sums[3] / sums[0]]
}

pub(super) fn hermite(u: f64) -> [f64; 4] {
    [1.0, u, (u * u - 1.0) / 2f64.sqrt(), (u * u * u - 3.0 * u) / 6f64.sqrt()]
}

/// The chance of the clipped rule at a score: the exact tilt, cut at 1.
pub(super) fn tilt(b: f64, scale: f64, x: f64) -> f64 {
    (scale * (-b * x - b * b / 2.0).exp()).min(1.0)
}

/// The mean of f under the normal density, from -10 to 10.
pub(super) fn mean(f: impl Fn(f64) -> f64) -> f64 {
    (0..2000).map(|j| mass(j as f64 / 100.0 - 10.0, 0.01, &f)).sum()
}

/// The scale at which the clipped rule has the pass rate of the row's table.
pub(super) fn scale(row: &Row) -> f64 {
    let (b, rate, mut low, mut high) = (row.bound as f64 / 1e4, coefficients(row)[0], 0.0, 1.0);
    for _ in 0..50 {
        let middle = (low + high) / 2.0;
        if mean(|x| tilt(b, middle, x)) < rate { low = middle } else { high = middle }
    }
    low
}

/// The clipped rule with the pass rate of the row's table, on 20 cells a unit.
pub(super) fn clipped(row: &Row) -> Row {
    let (mut out, b, scale) = (row.clone(), row.bound as f64 / 1e4, scale(row));
    let chance = |j: u64| (tilt(b, scale, (j as f64 - 0.5) / 20.0 - 10.0) * 2f64.powi(63)) as u64;
    (out.cells, out.table) = (20, (0..402).map(chance).collect());
    out
}

/// A table for a shift of half a deviation at slope 1.25, four cells a unit, with two moments matched.
#[rustfmt::skip]
pub(super) const WIDE: [u64; 82] = [
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000,
    0x8000000000000000, 0x7eecf3d55516c2f7, 0x613e6ff021b68e64, 0x4b563857fcb0bfbf, 0x3b7dd3dce6d8a441,
    0x30531e5fa0046fa6, 0x28b9806ee08f0dbd, 0x23cd9484c18412db, 0x20dad8829eb16ba2, 0x1f5318c1a91a85c8,
    0x1ec74e9c7e3f466a, 0x1ee1b70a02800f8d, 0x1f60eeffcffe558a, 0x2013eb1578fba506, 0x20d6a67c0301ce02,
    0x218f6af9936e3b25, 0x222c985d51781014, 0x22a2d5eac48319a8, 0x21d87d4d1f8b1c87, 0x1de32b9076775467,
    0x1a645611ef102705, 0x174e228421e459f9, 0x149455378b287864, 0x122c209f6ea81f90, 0x100bfa82507a0f1b,
    0x0e2b762c2c9d3a3a, 0x0c83230c78d45496, 0x0b0c6f3b89467729, 0x09c18d726f73129a, 0x089d5e0e198a93c0,
    0x079b5ac28ca745c8, 0x06b784adbebda5e3, 0x05ee5482ffd1ab7b, 0x053cac9032803dd5, 0x049fcc656b46b57a,
    0x041545ee0953dcf2, 0x039af3d014d91ce7, 0x032ef0ebbc8560bc, 0x02cf90d94221b0ab, 0x027b594796eb3cbf,
    0x0230fc2162e5cb09, 0x01ef526144cd0e50, 0x01b55780ceb5f5eb, 0x01822570289f6c95, 0x0154f1065fa63da2,
    0x012d06dc46aeee99, 0x0000000000000000,
];

/// A row whose nonces are so narrow that samples show the moments of accepted responses.
pub(super) fn wide_row() -> Row {
    let mut row = Row::find(Pieces::Narrow, 5, 9).unwrap();
    (row.variance, row.bound, row.cells, row.table) = (262_000, 5_000, 4, WIDE.to_vec());
    row
}

/// The share of draws that a rule accepts, and the means of the Hermite polynomials 1 to 3 at the projection of
/// accepted responses on their shifts, alone and in sums of five.
pub(super) struct Seen {
    pub(super) rate: f64,
    pub(super) alone: [f64; 4],
    pub(super) five: [f64; 4],
}

pub(super) fn means(x: &[f64]) -> [f64; 4] {
    std::array::from_fn(|order| x.iter().map(|&u| hermite(u)[order]).sum::<f64>() / x.len() as f64)
}

pub(super) fn seen(draws: usize, accepted: &[f64]) -> Seen {
    let sums: Vec<f64> =
        accepted.as_chunks::<5>().0.iter().map(|c| c.iter().sum::<f64>() / 5f64.sqrt()).collect();
    Seen { rate: accepted.len() as f64 / draws as f64, alone: means(accepted), five: means(&sums) }
}
