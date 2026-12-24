//! The table of the records of unregistered keys. A word lies in K, so it meets its weight in four products,
//! and eight words run side by side.
use super::simd::*;
use super::simd_mem::*;
use super::*;
use crate::forms::any_keys::records::KEY;
use crate::forms::any_keys::records::RowOf;
use crate::forms::any_keys::records::Weights;
use crate::forms::any_keys::records::Words;

/// The whole groups of eight among a key's words.
const WHOLE: usize = KEY / 8;

/// The sum over the records, or none where the processor lacks the instructions.
pub(crate) fn sum(w: &Weights, rows: &[RowOf<impl Words>], of_row: &[E<4>]) -> Option<E<4>> {
    // SAFETY: usable() is true only where the processor executes each instruction that run enables.
    usable().then(|| unsafe { run(w, rows, of_row) })
}
enabled!(
    /// # Safety
    /// The processor executes the instructions that this function enables.
    unsafe fn run(w: &Weights, rows: &[RowOf<impl Words>], of_row: &[E<4>]) -> E<4> {
        // SAFETY: the callees run the instructions that this function enables, and each load reads an array
        // of eight words.
        unsafe {
            let mut weight = [e_zero::<4>(); WHOLE + 2];
            for (x, eight) in weight.iter_mut().zip(w.words.as_chunks::<8>().0).take(WHOLE) {
                *x = from_slice(eight)
            }
            // The group that ends the key repeats words of the group before it, which weigh zero here.
            weight[WHOLE] = from_slice(&core::array::from_fn(|i| {
                if KEY - 8 + i < 8 * WHOLE { E::ZERO } else { w.words[KEY - 8 + i] }
            }));
            weight[WHOLE + 1] = from_slice(&core::array::from_fn(|i| w.words[KEY + i]));
            let mut total = w_zero::<4>();
            for (row, &own) in rows.iter().zip(of_row) {
                let mut sums = [zz(); 4];
                let mut add = |x: &E8<4>, eight: &[u64; 8]| {
                    let words = _mm512_loadu_si512(eight.as_ptr().cast());
                    for (s, &limb) in sums.iter_mut().zip(&x.0) {
                        let [even, odd] = kmw(limb, words);
                        *s = x3(*s, even, odd)
                    }
                };
                for (x, eight) in weight.iter().zip(row.key.get().as_chunks::<8>().0) {
                    add(x, eight)
                }
                if let Some(last) = row.key.get().last_chunk() {
                    add(&weight[WHOLE], last)
                }
                add(&weight[WHOLE + 1], &row.mu);
                total = w_add(total, mulw(reduce(W8(sums.map(|s| [s, zz()]))), splat(own)))
            }

            hsum(reduce(total))
        }
    }
);
