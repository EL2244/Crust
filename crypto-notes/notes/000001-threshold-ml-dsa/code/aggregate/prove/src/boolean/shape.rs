//! Shape checks for the kernels of the Boolean half, the slot circuit of specs/aggregate-inner-proof.md,
//! section 2. A kernel that reads or writes a `Witness` through raw pointers stays in bounds only if the
//! shapes agree. `Witness` and `Circuit` have public fields, so nothing makes these facts hold by
//! construction. Each safe entry point checks them once, in time linear in the circuit's description.
use crate::boolean::circuit::Circuit;
use crate::boolean::circuit::Term;
use crate::boolean::circuit::Witness;
use crate::boolean::circuit::WordExpr;
use rayon::prelude::*;

/// Returns true if the data of `w` holds exactly 2^(n + log_words) words, with `n` at least 6.
///
/// Each column of `w.by_slot` must also hold 2^n words, one for each slot.
pub fn fits(w: &Witness) -> bool {
    w.n >= 6
        && w.n
            .checked_add(w.log_words)
            .is_some_and(|b| b < usize::BITS as usize && w.data.len() == 1usize << b)
        && w.by_slot.columns().iter().all(|x| x.len() == 1 << w.n)
}

/// Returns true if every term of `e` reads a word below `words`, and every `Spread` term a bit below 64.
pub fn expr_fits(e: &WordExpr, words: usize) -> bool {
    e.terms.iter().all(|t| match *t {
        Term::Rot { word, .. } => (word as usize) < words,
        Term::Spread { word, bit, .. } => (word as usize) < words && bit < 64,
    })
}

/// Returns true if every word, round and row that `c` names fits the shape that `c.tl` sets.
///
/// Unit inputs, generic rows and used ranges must name words below 2^(tl + 5).
/// Each unit's rounds must end by step 2^tl, and no two units may share a step.
/// There may be at most 16 times 2^tl generic rows.
pub fn names_fit(c: &Circuit) -> bool {
    // Bound `tl` first, so that the shifts by it below cannot overflow.
    let Some(lw) = c.tl.checked_add(5).filter(|&lw| lw < usize::BITS as usize) else {
        return false;
    };
    let words = 1usize << lw;
    let expr = |e: &WordExpr| expr_fits(e, words);
    let mut slots: Vec<(usize, usize)> = c
        .units
        .iter()
        .filter(|u| !u.rc.is_empty())
        .map(|u| (u.t0, u.t0.saturating_add(u.rc.len())))
        .collect();
    // After sorting, no unit's steps may run into those of the next.
    slots.sort_unstable();
    slots.windows(2).all(|p| p[0].1 <= p[1].0)
        && c.units
            .iter()
            .all(|u| u.t0.checked_add(u.rc.len()).is_some_and(|e| e <= 1 << c.tl) && u.input.iter().all(expr))
        && c.gen_rows.len() <= 16 << c.tl
        && c.gen_rows
            .par_iter()
            .with_min_len(1 << 11)
            .all(|g| [&g.a1, &g.b1, &g.c1, &g.a2, &g.b2, &g.c2].into_iter().all(expr))
        && c.used.iter().all(|&(a, b)| a <= b && b <= words)
}

/// Panics unless `w` fits its own shape, as `fits` checks.
#[track_caller]
pub fn assert_fits(w: &Witness) {
    assert!(
        fits(w),
        "the witness does not fit its shape: n {} (at least 6), log_words {}, {} words (2^(n + log_words) needed)",
        w.n,
        w.log_words,
        w.data.len()
    );
}

/// Panics unless `w` is a witness of `c` in shape.
///
/// The witness must fit, `c` must pass `names_fit`, and `w` must have at least as many words as `c`.
#[track_caller]
pub fn assert_witness_of(c: &Circuit, w: &Witness) {
    assert_fits(w);
    // Check `names_fit` first: it bounds `c.tl`, so `c.log_words()` below cannot overflow.
    assert!(names_fit(c), "the circuit names a word, round or row outside its own shape");
    assert!(
        w.log_words >= c.log_words(),
        "the witness has 2^{} words, fewer than the circuit's 2^{}",
        w.log_words,
        c.log_words()
    );
}
