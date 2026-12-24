//! Coefficient extraction: from a read-out in the main ring to ciphertexts in the small ring that admit inner
//! products with public vectors.
//!
//! The rejection test needs <c, u> for a challenge c that is known only later, as a constant that the lock
//! can multiply. A full trace to the constant coefficient would cost many key switches at that time. So a
//! block does most of the trace in advance. It splits the polynomial u into 16 *strands* u_j(X^16), which
//! hold the coefficients j, j + 16 and so on. The inner product is then the sum of c_j(X^-16) u_j(X^16),
//! whose constant coefficient is <c, u>. It needs no key switch. The price is that the other powers of X^16
//! hold unwanted sums, which no party may open.
//!
//! A trace sums the images under all automorphisms of a group. The product with the dual element of a
//! read-out, traced over the 240 maps that fix X, gives the read-out times the unit of the ring. The four
//! maps of zeta_5 fix the opening key, so their part of the trace is free after the switch, and it lands in
//! the small ring. The steps multiply the read-out by an integer *gain*, 2 for each halving of the powers of
//! X, which is divided out in advance.
use crate::bgv::{Ciphertext, Halves, PRIMES};
use crate::circuit::BOTTOM;
use crate::evaluator::{Evaluator, MASK_CELLS};
use crate::kernel::{ROW, invm, mulm};
use crate::keys::*;
use crate::opening::{self, LIMBS, STRIDE};
use crate::parallel::*;
use crate::plaintext::{Cyclotomic5, FULL, PART, ROWS};
use crate::readout::Readout;
use std::array::from_fn;
use std::ops::Range;
use zeroize::Zeroizing;

/// The 16 strands of a polynomial. Strand j encrypts the sum over i of a(j + 16 i) X^(16 i), times the unit.
pub type Strands = Vec<opening::Ciphertext>;

/// X^e, for e modulo 512.
pub fn power_of_x(e: usize) -> [i64; ROW] {
    from_fn(|i| if i == e % ROW { 1 - 2 * (e / ROW % 2) as i64 } else { 0 })
}

/// The terms of the inner product of sign X^shift v with a polynomial in strands: the strands of the public
/// vector, each beside the ciphertext that it meets.
pub fn inner_product_terms<'a>(
    sign: i64,
    shift: usize,
    v: &[i64],
    strands: &'a [opening::Ciphertext],
) -> Vec<([i64; ROW], &'a opening::Ciphertext)> {
    let at = |i: usize| if shift <= i && i < shift + v.len() { sign * v[i - shift] } else { 0 };
    let strand = |j: usize| from_fn(|i| if i % STRIDE == 0 { at(i + j) } else { 0 });
    strands.iter().enumerate().map(|(j, ct)| (strand(j), ct)).collect()
}

/// The rotation key ROTATE + 6 - i negates X^(2^i) and fixes X^(2^(i + 1)), for i from 0 to 3.
const fn negating(i: usize) -> usize {
    ROTATE + 6 - i
}

impl Evaluator {
    /// The ciphertext times the dual element of a read-out, over the gain that the trace will bring. The
    /// product is not short, so it carries no bound. The trace makes its phase the read-out again, exactly,
    /// plus the noise of its own key switches.
    fn times_dual(&self, c: &Halves, read: &Readout, gain: u64) -> Ciphertext {
        let (mut c, over): (_, [u64; BOTTOM]) = (c.clone(), from_fn(|i| invm(gain, PRIMES[i])));
        for (i, limb) in c.iter_mut().flat_map(|half| half.iter_mut().enumerate()) {
            for (row, &value) in limb.chunks_mut(ROW).zip(&read.slots[i * ROWS..]) {
                self.circuit.cx.kernels[i].smul(row, mulm(value, over[i], PRIMES[i]));
            }
        }
        Ciphertext { c, level: BOTTOM, factor: 1, e: FULL, bound: None }
    }

    /// The ciphertext times X^e.
    fn times_power(&self, mut ct: Ciphertext, e: usize) -> Ciphertext {
        let values = self.public.on_row(&power_of_x(e));
        let all = Vec::from_iter(ct.c.iter_mut().flat_map(|half| half.iter_mut().enumerate()));
        all.into_par_iter().for_each(|(i, limb)| {
            for row in limb.as_chunks_mut::<ROW>().0 {
                let copy = *row;
                self.circuit.cx.kernels[i].mul(row, &copy, &values[i * ROW..]);
            }
        });
        ct
    }

    /// The ciphertext plus its images under the maps of these keys.
    fn plus_images(&self, mut ct: Ciphertext, keys: Range<usize>) -> Ciphertext {
        let images = match keys.len() {
            1 => vec![self.circuit.apply(&ct, keys.start)],
            _ => self.circuit.apply_all(&ct, keys),
        };
        for image in &images {
            self.circuit.cx.add_assign(&mut ct, image, false);
        }
        ct
    }

    /// The sum over the ten maps of zeta_11 and the three maps of zeta_7 by even steps.
    fn trace_cosets(&self, ct: Ciphertext) -> Ciphertext {
        let ct = self.plus_images(ct, SHIFT_ZETA11..SHIFT_ZETA11 + 4);
        let ct = self.plus_images(ct, SHIFT_ZETA11 + 4..SHIFT_ZETA11 + 5);
        self.plus_images(ct, NEXT_COSET..NEXT_COSET + 2)
    }

    /// The ciphertext plus its image under a key's map, and the ciphertext less that image.
    fn plus_and_minus(&self, mut ct: Ciphertext, key: usize) -> [Ciphertext; 2] {
        let (cx, image) = (&self.circuit.cx, self.circuit.apply(&ct, key));
        let minus = cx.add(&ct, &image, true);
        cx.add_assign(&mut ct, &image, false);
        [ct, minus]
    }

    /// The trace over the four maps of zeta_5 of m times a ciphertext under the opening key.
    fn trace_zeta5(&self, ct: &Ciphertext, m: Cyclotomic5) -> opening::Ciphertext {
        let cx = &self.circuit.cx;
        let [c0, c1] = ct.c.each_ref().map(|half| {
            let mut sum = Zeroizing::new(vec![0; LIMBS * opening::DEGREE]);
            for (i, (sum, limb)) in sum.chunks_mut(opening::DEGREE).zip(half.iter()).enumerate() {
                cx.kernels[i].lincomb(sum, &Vec::from_iter(limb.chunks(PART)), &cx.parts(m, i));
            }
            sum
        });
        opening::Ciphertext { c0, c1 }
    }

    /// The 16 strands of the trace of ct. The gain is 80: 2^4 from the halvings and 5 from the last step.
    fn split(&self, ct: Ciphertext) -> Strands {
        let (circuit, cx) = (&self.circuit, &self.circuit.cx);
        let sum = self.trace_cosets(self.plus_images(ct, INVERT_ZETA5..INVERT_ZETA5 + 1));
        // On such a sum the Frobenius map acts as s t, where s negates X and t is the map of zeta_7 that is
        // still missing. So (1 + s)(1 + s t) = (1 + s)(1 + t) and (1 - s)(1 - s t) = (1 - s)(1 + t) finish
        // that trace and split even from odd powers.
        let [plus, minus] = self.plus_and_minus(sum, FROBENIUS);
        let even = circuit.add_image(&plus, &plus, negating(0));
        let odd = cx.add(&minus, &circuit.apply(&minus, negating(0)), true);
        let mut parts = vec![even, self.times_power(odd, 2 * ROW - 1)];
        for i in 1..STRIDE.ilog2() as usize {
            let halve = |part: Ciphertext| {
                let [low, high] = self.plus_and_minus(part, negating(i));
                (low, self.times_power(high, 2 * ROW - (1 << i)))
            };
            let (low, high): (Vec<_>, Vec<_>) = parts.into_par_iter().map(halve).unzip();
            parts = low.into_iter().chain(high).collect();
        }
        // The parts are fixed by zeta -> 1/zeta, so one switch to the opening key can carry two of them, as
        // zeta a + b / zeta. Take m = 1 - zeta^2 - 2 zeta^3 + 2 zeta^4. The sum of m zeta and its image under
        // zeta -> 1/zeta is 5, and that of m / zeta is 0. So the trace with m keeps a, and the image of m
        // keeps b.
        let switch = |two: &mut [Ciphertext]| {
            for (part, zeta) in two.iter_mut().zip([[1, 0, 0, 0], [0, 0, 1, 0]]) {
                for (i, limb) in part.c.iter_mut().flat_map(|half| half.iter_mut().enumerate()) {
                    cx.scale_parts(limb, i, cx.parts(zeta, i));
                }
            }
            let both = circuit.apply(&cx.add(&two[0], &two[1], false), TO_OPENING);
            [[-1, -2, 1, -3], [1, -3, -1, -2]].map(|m| self.trace_zeta5(&both, m))
        };
        parts.par_chunks_mut(2).flat_map_iter(switch).collect()
    }

    /// The strands of one read-out.
    pub(crate) fn extract(&self, c: &Halves, read: &Readout) -> Strands {
        self.split(self.times_dual(c, read, 80))
    }

    /// The strands of the sum over k of X^(32 k) times read-out k of one ciphertext. Each read-out must
    /// vanish above X^31.
    pub(crate) fn extract_spaced(&self, c: &Halves, reads: &[Readout]) -> Strands {
        let mut sum = self.times_dual(c, &reads[0], 80);
        for (k, read) in reads.iter().enumerate().skip(1) {
            let term = self.times_power(self.times_dual(c, read, 80), MASK_CELLS * k);
            self.circuit.cx.add_assign(&mut sum, &term, false);
        }
        self.split(sum)
    }

    /// One ciphertext with the constant coefficient of read-out k at X^(32 k), for four to eight ciphertexts.
    /// Each merge puts b at X^s beside a, by a map that negates X^s and fixes X^(2 s). The trace then clears
    /// all powers but those of X^16. The gain is 2^3 from the merges and 2^4 from the trace.
    pub(crate) fn pack_constants(&self, cts: &[Ciphertext], reads: &[Readout]) -> opening::Ciphertext {
        let (circuit, cx) = (&self.circuit, &self.circuit.cx);
        let mut cts =
            Vec::from_iter(cts.iter().zip(reads).map(|(ct, read)| self.times_dual(&ct.c, read, 128)));
        for (half, key) in [(4, INVERT_X), (2, ROTATE), (1, ROTATE + 1)] {
            let high = Vec::from_iter(cts.drain(half..).map(|b| self.times_power(b, MASK_CELLS * half)));
            let merge = |(k, a): (usize, &Ciphertext)| match high.get(k) {
                Some(b) => circuit.add_image(&cx.add(a, b, false), &cx.add(a, b, true), key),
                None => circuit.add_image(a, a, key),
            };
            cts = cts.par_iter().enumerate().map(merge).collect();
        }
        let mut sum = self.trace_cosets(cts.remove(0));
        for key in [FROBENIUS, negating(0), negating(1), negating(2), negating(3)] {
            sum = self.plus_images(sum, key..key + 1);
        }
        // The unit of Z[zeta_5] is minus the sum of its basis.
        self.trace_zeta5(&circuit.apply(&sum, TO_OPENING), [-1; 4])
    }
}
