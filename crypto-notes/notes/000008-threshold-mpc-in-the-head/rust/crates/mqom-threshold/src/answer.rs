//! The arithmetic of a signer in the two rounds, in the plain loops that Aeneas translates (`lean/ties`).

use crate::record::{A, MAC_KEY};
use tf_core::Gf128;

/// The non-zero point at which `party` holds each sharing polynomial.
pub(crate) fn point(party: u8) -> Gf128 {
    Gf128::new(u128::from(party) + 1)
}

/// The value at `at` of the polynomial whose roots are the `points` other than `point`.
fn vanishing(points: &[Gf128], point: Gf128, at: Gf128) -> Gf128 {
    let mut product = Gf128::ONE;
    for i in 0..points.len() {
        if points[i] != point {
            product = product * (at ^ points[i]);
        }
    }
    product
}

/// The value at `target` of the polynomial that is 1 at `point` and 0 at the other `points`.
pub(crate) fn lagrange(points: &[Gf128], point: Gf128, target: Gf128) -> Gf128 {
    vanishing(points, point, target) * vanishing(points, point, point).inverse()
}

/// The Lagrange coefficient of `member` when exactly `quorum` recovers a secret.
pub(crate) fn weight(quorum: &[u8], member: u8) -> Gf128 {
    let mut points = Vec::with_capacity(quorum.len());
    for i in 0..quorum.len() {
        points.push(point(quorum[i]));
    }
    lagrange(&points, point(member), Gf128::ZERO)
}

/// The value at `digest` of anything that is laid out like the coefficients of a ticket.
pub(crate) fn evaluate(coefficients: &[Gf128], digest: &[Gf128; 2]) -> Vec<Gf128> {
    // Growing the vector would leave a copy behind.
    let mut values = Vec::with_capacity(coefficients.len());
    values.extend_from_slice(&coefficients[..A]);
    for i in 0..(coefficients.len() - A) / 3 {
        let at = A + 3 * i;
        values.push(coefficients[at] ^ Gf128::dot(&[coefficients[at + 1], coefficients[at + 2]], digest));
    }
    values
}

/// The answer of `me` in round 1. `masks` holds one mask as long as the answer for each other member of the quorum.
pub(crate) fn first(
    pads: &[Gf128],
    digest: &[Gf128; 2],
    quorum: &[u8],
    me: u8,
    masks: &[Gf128],
) -> Vec<Gf128> {
    let (mut values, weight) = (evaluate(pads, digest), weight(quorum, me));
    for i in 0..values.len() {
        values[i] = weight * values[i];
    }
    for i in 0..masks.len() {
        let at = i % values.len();
        values[at] ^= masks[i];
    }
    values
}

/// Whether `mac` is the MAC of the hidden value `a` and `digest`.
pub(crate) fn authentic(key: &[Gf128; MAC_KEY], a: &[Gf128; A], digest: &[Gf128; 2], mac: Gf128) -> bool {
    let hidden = Gf128::dot(&[key[0], key[1], key[2], key[3]], a);
    mac == key[6] ^ hidden ^ Gf128::dot(&[key[4], key[5]], digest)
}
