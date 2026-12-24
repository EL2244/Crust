//! Prover side of the slot's mask definitions, for the slot circuit of specs/aggregate-inner-proof.md,
//! section 2. It re-exports the circuit crate's items for these definitions, so paths into this module reach
//! both. It also writes the words that the definitions fix in every slot of the witness.
pub use circuits::boolean::slot::masks::*;

use super::*;

/// Evaluates the layout's mask definitions in every active slot, in order.
pub fn fill_masks(l: &Layout, w: &mut Witness) {
    let b = &l.masks;
    fill_defs(&b.defs, w)
}
/// Writes `(a AND b) XOR r`, masked and rotated, into the `field` bits of each definition's word.
/// It does this for each slot below `w.active`, in blocks of eight slots.
/// The other slots of the last block get zero in those bits, and later slots are not touched.
/// The definitions run in order, so a later one may read an earlier one.
/// Panics unless `w` fits its shape and every word that the definitions read or write lies in the
/// witness.
pub(crate) fn fill_defs(defs: &[Def], w: &mut Witness) {
    crate::boolean::shape::assert_fits(w);
    let words = 1usize << w.log_words;
    assert!(
        defs.iter().all(|d| {
            d.word < words
                && [&d.a, &d.b, &d.r].into_iter().all(|e| crate::boolean::shape::expr_fits(e, words))
        }),
        "a definition names a word outside the witness's 2^{} words",
        w.log_words
    );
    let (n, p, act) = (w.n, SyncPtr(w.data.as_mut_ptr()), w.active.min(1 << w.n));
    // SAFETY: `assert_fits` holds `w.data` to `2^(log_words + n)` words, with word `k` of slot `j` at
    // `(k << n) + j` and `n` at least 3. `act` is at most `2^n`, a multiple of eight, so slots
    // `8 blk..8 blk + 8` lie in each word's run even in the last block. The assert above keeps every word
    // that `eval8` reads and every `d.word` below `2^log_words`, so each load and store stays in `w.data`.
    // `load` and `store` need no alignment. Task `blk` reads and writes only its own eight slots of each
    // word, so the tasks do not race.
    (0..act.div_ceil(8)).into_par_iter().with_min_len(4).for_each(|blk| unsafe {
        use crate::boolean::witness::eval8;
        use crate::boolean::witness::sel8;
        let (base, i) = (p.get(), 8 * blk);
        // `km` selects the slots below `act`; in the last block the others get zero in the field bits.
        let km = sel8(act, i);
        for d in defs {
            let m = d.field.rotate_right(d.rot);
            let v = aggregate_simd::isa::_mm512_xor_si512(
                aggregate_simd::isa::_mm512_and_si512(
                    eval8(&d.a, base, n, i, km),
                    eval8(&d.b, base, n, i, km),
                ),
                eval8(&d.r, base, n, i, km),
            );
            let v = aggregate_simd::isa::_mm512_rolv_epi64(
                aggregate_simd::isa::_mm512_and_si512(v, splat(m)),
                splat(d.rot as u64),
            );
            let at = base.add((d.word << n) + i);
            let old = load(at);
            store(
                at,
                aggregate_simd::isa::_mm512_or_si512(
                    aggregate_simd::isa::_mm512_andnot_si512(splat(d.field), old),
                    aggregate_simd::isa::_mm512_and_si512(v, km),
                ),
            );
        }
    });
}
