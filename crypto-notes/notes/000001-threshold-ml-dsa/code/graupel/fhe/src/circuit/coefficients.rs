//! The linear map from slots to coefficients: the value at index a of a row becomes the coefficient of X^a.
//!
//! The value of the new row at X = psi^e is the sum over a of psi^(e a) times the old value at index a. The
//! 256 maps X -> X^k reach all indices, so the map is a sum of 256 products of a diagonal with an image of
//! the input.
use super::*;
use crate::bgv::{bounds, halves, pairs};
use crate::kernel::exponent;
use crate::plaintext::row;
use std::array::from_fn;

/// Diagonal 16 g + b meets the baby step X -> X^(5^b), and giant step g < 16 follows the product. The giant
/// steps are X -> X^(5^(16 g)) for g < 8, and then the same maps joined with X -> X^-1. A diagonal has equal
/// values on all slot rows, so four rows of values describe it.
pub(super) fn diagonals(cx: &Context, slots: &Slots) -> Vec<Plaintext<Vec<u32>>> {
    let mut index = [0; 512];
    for a in 0..ROW {
        index[exponent(slot_of(a))] = a;
    }
    let diagonal = |k: usize| {
        let giant = five(16 * (k / 16 % 8)) * if k >= 128 { 511 } else { 1 } % 512;
        let (inverse, baby) = (powm(giant as u64, 127, 512) as usize, five(k % 16));
        let value = |e: usize| slots.psi[e * inverse % 512 * index[e * baby % 512] % 512];
        let values = slots.encode_equal(from_fn(|i| value(exponent(i))), cx.power(FULL));
        let Plaintext { slots, embedded } = cx.plain(&values, TO_COEFFICIENTS);
        let at = |class: usize| row(class / 2, class % 2, 0) * ROW..(row(class / 2, class % 2, 0) + 1) * ROW;
        Plaintext {
            slots: slots.iter().flat_map(|limb| (0..4).flat_map(move |c| &limb[at(c)])).copied().collect(),
            embedded: ((0..4).flat_map(|c| &embedded.0[at(c)]).copied().collect(), embedded.1),
        }
    };
    (0..256).into_par_iter().map(diagonal).collect()
}

impl Circuit {
    /// 16 baby steps by doubling, and 16 giant steps by Horner's rule.
    pub(super) fn to_coefficients(&self, z: Ciphertext) -> Ciphertext {
        let (cx, level, factor, e) = (&self.cx, z.level, z.factor, z.e);
        let mut babies = vec![z];
        for k in 0..4 {
            let more: Vec<Ciphertext> = babies.par_iter().map(|c| self.apply(c, ROTATE + k)).collect();
            babies.extend(more);
        }
        let giant = |diagonals: &[Plaintext<Vec<u32>>]| {
            let mut c = halves(level);
            pairs(&mut c).into_par_iter().enumerate().for_each(|(i, [low, high])| {
                for (r, (o0, o1)) in low.chunks_mut(ROW).zip(high.chunks_mut(ROW)).enumerate() {
                    let at = (i * 4 + class_of(r)) * ROW;
                    let d: [&[u32]; 16] = from_fn(|b| &diagonals[b].slots[at..at + ROW]);
                    let [c0, c1]: [[&[u32]; 16]; 2] =
                        from_fn(|s| from_fn(|b| &babies[b].c[s][i][r * ROW..][..ROW]));
                    cx.kernels[i].dot2(o0, o1, &d, &c0, &c1);
                }
            });
            let embedded = Vec::from_iter(diagonals.iter().map(|d| &d.embedded));
            let bound = |v: Vec<&NoiseBound>| Arc::new(NoiseBound::ptdot(&v, &embedded, class_of).seal());
            Ciphertext { c, level, factor, e, bound: bounds(&Vec::from_iter(&babies)).map(bound) }
        };
        let parts: Vec<Ciphertext> = self.diagonals.par_chunks(16).map(giant).collect();
        let horner = |parts: &[Ciphertext]| {
            let mut sum = parts[7].clone();
            for part in parts[..7].iter().rev() {
                sum = self.apply(&sum, ROTATE + 4);
                cx.add_assign(&mut sum, part, false);
            }
            sum
        };
        let (a, b) = join(|| horner(&parts[..8]), || self.apply(&horner(&parts[8..]), INVERT_X));
        self.add(&a, &b)
    }
}
