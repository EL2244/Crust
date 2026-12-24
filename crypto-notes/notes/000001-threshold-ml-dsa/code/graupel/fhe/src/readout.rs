//! Read-outs: public linear maps that turn the phase of an output into the wanted values as fractions of Q.
//!
//! At the bottom level a ciphertext has the phase v / pi^4 modulo Q, for a short element v that equals the
//! plaintext times the ciphertext's recorded factor modulo pi^4. Divided by Q, the phase is t / pi^4 plus the
//! noise v / (Q pi^4), where t is -v / Q modulo pi^4. An element of the main ring has 240 rows, each a
//! polynomial in X. A read-out sums these rows with integer weights that evaluate the odd part of the ring at
//! one or more slot rows and cancel the factors. The result is a polynomial in X whose coefficients are the
//! wanted values over p^4, plus noise. Each group of four weights along zeta_5 counts only modulo a lattice
//! of index p^8, so the weights are reduced to short ones, which keeps that noise low.
use crate::bgv::{Ciphertext, PRIMES};
use crate::circuit::{BOTTOM, ONE_HOT_FACTOR};
use crate::generator::*;
use crate::kernel::invm;
use crate::noise::{self, Complex, NoiseBound};
use crate::parallel::*;
use crate::plaintext::{FULL, P, ROWS};
use crate::weights::{
    NONCE_FACTOR, Weights, dual_values, inverse, inverse_matrices, nonce_weights, roots, weights,
};
use std::array::from_fn;

/// E + r of attempt k, at X^0. It sums the places that hold its terms.
pub(crate) fn exponential_weights(roots: &[[u64; 2]], k: usize) -> Weights {
    let smoothing = (0..SMOOTHING_TERMS).map(|i| smoothing_slot(k, i).0);
    let mut places: Vec<_> = smoothing.chain([mask_place(k), SQUARE_PLACES[k]]).collect();
    places.sort();
    places.dedup();
    weights(roots, 0, &places, 0, 1, inverse(PRIMES[BOTTOM]))
}

/// The one-hot vector of attempt k, which reads as X^cell / p.
pub(crate) fn one_hot_weights(roots: &[[u64; 2]], k: usize) -> Weights {
    weights(roots, k / 3, &[mask_place(k)], 1, invm(ONE_HOT_FACTOR, P), NONCE_FACTOR)
}

/// A read-out, held as the ring element dual to its weights: the trace over the 240 automorphisms that fix X
/// of this element times y is the weighted sum of the rows of y.
pub struct Readout {
    /// The value of the dual element on each row of slots, for each prime of Q.
    pub slots: Vec<u64>,
    /// Its values at the complex embeddings, with their error bounds.
    embedded: Vec<(Complex, f64)>,
}

impl Readout {
    pub(crate) fn new(matrices: &[[Vec<u64>; 3]], weights: &Weights) -> Self {
        let slots = matrices.iter().zip(PRIMES).flat_map(|(m, p)| dual_values(m, weights, p)).collect();
        Self { slots, embedded: noise::dual(weights, FULL) }
    }

    /// Bounds on the noise of this read-out of a ciphertext, as fractions of Q: on its Euclidean norm, and on
    /// its coefficient of X^0. They are infinite if the ciphertext has no bound. The added 1 pays for the
    /// rounding of a public constant that joins the value later.
    pub fn noise(&self, ct: &Ciphertext) -> [f64; 2] {
        let q: f64 = PRIMES[..BOTTOM].iter().map(|&p| p as f64).product();
        let over =
            |bound: &NoiseBound| bound.readout(&self.embedded).map(|x| (x + 1.0) / q * (1.0 + noise::ETA));
        ct.bound.as_deref().map_or([f64::INFINITY; 2], over)
    }
}

/// All read-outs that a block needs.
pub struct Readouts {
    /// Gamma lies on row 0, already scaled by round(Q / p^4).
    pub gamma: Readout,
    /// The conjugate key carries the factors of the product u, so all rows have the weight 1.
    pub product: Readout,
    pub exponential: Vec<Readout>,
    pub one_hot: Vec<Readout>,
    /// Eleven polynomials for each attempt in turn.
    pub nonce: Vec<Readout>,
}

impl Readouts {
    pub fn new() -> Self {
        let (roots, matrices) =
            (roots(), Vec::from_iter(PRIMES[..BOTTOM].iter().map(|&p| inverse_matrices(p))));
        let all = |count: usize, weights: &(dyn Fn(usize) -> Weights + Sync)| {
            (0..count).into_par_iter().map(|at| Readout::new(&matrices, &weights(at))).collect()
        };
        Self {
            gamma: Readout::new(&matrices, &from_fn(|r| (r == 0) as i64)),
            product: Readout::new(&matrices, &[1; ROWS]),
            exponential: all(ATTEMPTS, &|k| exponential_weights(&roots, k)),
            one_hot: all(ATTEMPTS, &|k| one_hot_weights(&roots, k)),
            nonce: all(ATTEMPTS * POLYS, &|at| nonce_weights(&roots, at / POLYS, at % POLYS)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::circuit::nonce_factor;
    use crate::plaintext::{PiPower, Slots, mul_p4};
    use crate::weights::*;

    #[test]
    fn the_constants_follow_from_the_circuit_and_the_weights_are_short() {
        let (slots, power, roots) = (Slots::new(), PiPower::new(FULL), roots());
        assert_eq!([power.value, power.cofactor], [PI_4, COFACTOR_4]);
        assert_eq!([slots.delta_theta, slots.value(power.cofactor)], [DELTA_OVER_THETA, COFACTOR_VALUE]);
        assert_eq!(mul_p4(NONCE_FACTOR, PRIMES[BOTTOM]), nonce_factor());
        let short = |w: Weights| w.iter().all(|x| x.abs() < 1 << 20) && w.iter().any(|x| x.abs() > 1 << 18);
        assert!((0..ATTEMPTS * POLYS).all(|at| short(nonce_weights(&roots, at / POLYS, at % POLYS))));
        assert!(
            (0..ATTEMPTS).all(|k| short(exponential_weights(&roots, k)) && short(one_hot_weights(&roots, k)))
        );
    }

    #[test]
    fn a_missing_bound_reads_as_infinite() {
        let read = Readout { slots: vec![], embedded: noise::dual(&[1; ROWS], FULL) };
        let ct = |bound| Ciphertext { c: crate::bgv::zeros(0), level: BOTTOM, factor: 1, e: FULL, bound };
        assert_eq!(read.noise(&ct(None)), [f64::INFINITY; 2]);
        let some = read.noise(&ct(Some(std::sync::Arc::new(NoiseBound::opaque(1.0)))));
        assert!(some.iter().all(|x| x.is_finite() && *x > 0.0));
    }
}
