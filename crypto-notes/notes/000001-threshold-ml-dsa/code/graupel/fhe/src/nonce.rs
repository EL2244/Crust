//! A party's share of the nonces: the one step of the base form in which a share of the opening key meets
//! ciphertexts of the main ring.
//!
//! The calls here handle a secret. They run on the portable kernel in every build, start no thread, do not branch
//! on the share, and wipe their buffers and the stack below them.
use crate::generator::{ATTEMPTS, POLYS, nonce_place};
use crate::kernel::{ROW, invm};
use crate::opening::public::{PublicLimb, PublicRing};
use crate::opening::{LIMBS, PRIMES, Words, scatter, zeros};
use crate::plaintext::{DEGREE, PART, ROWS};
use crate::weights::{Weights, dual_values, inverse_matrices, nonce_weights, roots};

/// The polynomials of all nonces of a block.
const COUNT: usize = ATTEMPTS * POLYS;

/// The read-outs of the nonces.
pub struct NonceReader {
    pub(crate) limbs: Vec<PublicLimb>,
    /// The value of each read-out's dual element on each row of slots, by prime, polynomial and row.
    weights: Vec<u64>,
}

/// The share of the phase of one ciphertext modulo prime i, in slots. halves holds the six limbs of c0 and
/// then those of c1.
pub(crate) fn phase_share(
    limb: &PublicLimb,
    i: usize,
    halves: &[u32],
    share: &[u32],
    first: bool,
    out: &mut [u32],
) {
    // The opening key lies in the small ring, so its slots repeat on the four parts of a limb.
    for part in 0..4 {
        let at = (LIMBS + i) * DEGREE + part * PART;
        limb.row.mul(&mut out[part * PART..(part + 1) * PART], &halves[at..at + PART], share);
    }
    if first {
        limb.row.add(out, &halves[i * DEGREE..(i + 1) * DEGREE]);
    }
}

/// One read-out of a phase. In slots it sums the 240 rows, each times the value of the dual element on that
/// row.
pub(crate) fn read_out(limb: &PublicLimb, phase: &[u32], weights: &[u64], out: &mut [u32]) {
    let mut sum = zeros(ROW);
    limb.row.lincomb_strided(&mut sum, phase, ROW, weights);
    scatter(out, &sum, &limb.row_order);
    limb.row.intt(out, invm(limb.row.r(), limb.row.p()));
}

/// Appends the dual values modulo p of all read-outs.
pub(crate) fn append_duals(out: &mut Vec<u64>, all: &[Weights], p: u64) {
    let matrices = inverse_matrices(p);
    for at in 0..all.len() {
        out.extend_from_slice(&dual_values(&matrices, &all[at], p));
    }
}

impl NonceReader {
    /// Forms the weights, which are public constants, and the tables of the portable kernel.
    pub fn new() -> Self {
        let (roots, mut all, mut weights) = (roots(), Vec::with_capacity(COUNT), Vec::new());
        for at in 0..COUNT {
            all.push(nonce_weights(&roots, at / POLYS, at % POLYS));
        }
        for i in 0..LIMBS {
            append_duals(&mut weights, &all, PRIMES[i]);
        }
        Self { limbs: PublicRing::on(true).0, weights }
    }

    /// The weights of polynomial number at modulo prime i.
    pub(crate) fn weights(&self, i: usize, at: usize) -> &[u64] {
        &self.weights[(i * COUNT + at) * ROWS..(i * COUNT + at + 1) * ROWS]
    }

    /// The shares modulo prime i.
    fn limb(&self, i: usize, ciphertexts: &[u32], share: &[u32], first: bool, out: &mut [u32]) {
        let (limb, mut phases, size) = (&self.limbs[i], zeros(2 * DEGREE), 2 * LIMBS * DEGREE);
        for c in 0..2 {
            let halves = &ciphertexts[c * size..(c + 1) * size];
            phase_share(limb, i, halves, share, first, &mut phases[c * DEGREE..(c + 1) * DEGREE]);
        }
        for at in 0..COUNT {
            let c = nonce_place(at / POLYS, at % POLYS).ciphertext;
            read_out(
                limb,
                &phases[c * DEGREE..(c + 1) * DEGREE],
                self.weights(i, at),
                &mut out[at * ROW..(at + 1) * ROW],
            );
        }
    }

    /// The shares of all nonces as residues, limb after limb. ciphertexts holds the limbs of the two nonce
    /// ciphertexts in slots, by ciphertext, half and prime.
    pub fn shares(&self, ciphertexts: &[u32], share: &[u32], first: bool) -> Words {
        ct::wiped!(crate::opening::STACK, {
            let mut out = zeros(LIMBS * COUNT * ROW);
            for i in 0..LIMBS {
                let own = &share[i * PART..(i + 1) * PART];
                self.limb(i, ciphertexts, own, first, &mut out[i * COUNT * ROW..(i + 1) * COUNT * ROW]);
            }
            out
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Kernel;

    #[test]
    fn the_reader_runs_on_the_portable_kernel_in_every_build() {
        // A share meets ciphertexts here, so each limb must use the portable kernel whatever the processor offers.
        let reader = NonceReader::new();
        assert!(reader.limbs.iter().all(|limb| matches!(limb.row, Kernel::Portable(_))));
        // The control: the fastest kernel, on a processor and build that have one, is another.
        #[cfg(all(feature = "simd", target_arch = "x86_64"))]
        if crate::kernel_name() != "portable" {
            let fast = PublicRing::on(false).0;
            assert!(!matches!(fast[0].row, Kernel::Portable(_)), "control: the fast kernel differs");
        }
    }
}
