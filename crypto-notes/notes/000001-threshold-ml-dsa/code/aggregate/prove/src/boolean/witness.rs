//! Fills the round states of the Keccak units of the slot circuit, eight slots at a time.
//! The slot circuit is defined in specs/aggregate-inner-proof.md, section 2.
//! Each unit's input lanes come from its input expressions and from the public words of each slot.
//! The witness holds word `j` of slot `i` at offset `(j << n) + i`.
use crate::boolean::circuit::*;
use crate::boolean::keccak;
use crate::boolean::simd::*;
use rayon::prelude::*;

/// Returns the mask of slots `i` to `i + 7` that carry constants.
/// A lane is all ones for a slot below `active` and zero for a slot from `active` on.
#[inline(always)]
pub fn sel8(active: usize, i: usize) -> V {
    // SAFETY: the one load reads the eight words of the local array `t`.
    unsafe {
        if i + 8 <= active {
            splat(!0)
        } else if i >= active {
            zero()
        } else {
            let t: [u64; 8] = core::array::from_fn(|k| if i + k < active { !0 } else { 0 });
            load(t.as_ptr())
        }
    }
}
/// Evaluates the expression `e` on slots `i` to `i + 7`.
/// `base` points at word 0 of slot 0, and `n` is the log of the count of slots.
/// The constant counts only on the lanes that `km` sets, as `sel8` makes them.
///
/// # Safety
/// For every word `j` that a term of `e` reads, the eight words from `base + (j << n) + i` must be readable,
/// and nothing may write them during the call.
#[inline(always)]
pub unsafe fn eval8(e: &WordExpr, base: *const u64, n: usize, i: usize, km: V) -> V {
    // SAFETY: the function's contract covers every load; each reads the eight words at `(word << n) + i`.
    unsafe {
        let mut a = _mm512_and_si512(splat(e.konst), km);
        for t in &e.terms {
            match *t {
                Term::Rot { word, mask, rot } => {
                    let mut x = load(base.add(((word as usize) << n) + i));
                    if mask != !0 {
                        x = _mm512_and_si512(x, splat(mask));
                    }
                    if rot != 0 {
                        x = _mm512_rolv_epi64(x, splat(rot as u64));
                    }
                    a = xor(a, x);
                }
                Term::Spread { word, bit, mask } => {
                    let x = load(base.add(((word as usize) << n) + i));
                    let k = _mm512_test_epi64_mask(x, splat(1 << bit));
                    a = _mm512_mask_xor_epi64(a, k, a, splat(mask));
                }
            }
        }
        a
    }
}
/// Returns input lane `l` of unit `unit` on slots `i` to `i + 7`.
/// This is `eval8` of the input's expression, XORed with the public words of `by` there under `km`.
///
/// # Safety
/// The caller must meet the contract of `eval8` for the input's expression.
/// Each column of `by` must also hold at least `i + 8` words.
#[inline(always)]
pub unsafe fn input8(
    c: &Circuit,
    by: &BySlot,
    [unit, l]: [usize; 2],
    base: *const u64,
    n: usize,
    i: usize,
    km: V,
) -> V {
    // SAFETY: the function's contract covers both loads; the column load reads words `i` to `i + 7`.
    unsafe {
        let a = eval8(&c.units[unit].input[l], base, n, i, km);
        by.column((unit, l)).map_or(a, |x| xor(a, _mm512_and_si512(load(x.as_ptr().add(i)), km)))
    }
}
/// Number of slots in one task's block, a multiple of 8.
const BLOCK: usize = 64;
/// Fills the round states of the given units, in order, for every slot below the span.
/// Panics unless `w` fits `c` in shape and the units lie in `c`.
pub(crate) fn fill_units(c: &Circuit, units: core::ops::Range<usize>, w: &mut Witness) {
    crate::boolean::shape::assert_witness_of(c, w);
    assert!(
        units.start <= units.end && units.end <= c.units.len(),
        "units {units:?} outside the circuit's {}",
        c.units.len()
    );
    let (n, act, span) = (w.n, w.active, w.span());
    let (p, by) = (SyncPtr(w.data.as_mut_ptr()), &w.by_slot);
    // SAFETY: `w` fits `c` in shape (checked above), so its data holds every word that `c` names for each
    // slot below `span`, and `span` is at most `1 << n`. Each column of `by` holds a word for each slot.
    // A task reads and writes only the slots of its own block, all below `span`, so tasks are disjoint.
    // The streaming stores need 64-byte alignment. `w.data` is a `Buf`, aligned to 4,096 bytes.
    // A task runs only when `span >= BLOCK`, so `n >= 6`. Each offset is then a multiple of 8 words,
    // since `BLOCK` is a multiple of 8 too.
    (0..span / BLOCK).into_par_iter().for_each(|blk| unsafe {
        let base = p.get();
        let mut st = [[zero(); 25]; BLOCK / 8];
        let km: [V; BLOCK / 8] = core::array::from_fn(|g| sel8(act, blk * BLOCK + 8 * g));
        for k in units.clone() {
            let u = &c.units[k];
            for g in 0..BLOCK / 8 {
                for l in 0..25 {
                    st[g][l] = input8(c, by, [k, l], base, n, blk * BLOCK + 8 * g, km[g]);
                }
            }
            for (r, rc) in u.rc.iter().enumerate() {
                for g in 0..BLOCK / 8 {
                    let o = keccak::round8m(&st[g], *rc, km[g]);
                    st[g] = o;
                    for l in 0..25 {
                        _mm512_stream_si512(
                            base.add((c.word(l, u.t0 + r) << n) + blk * BLOCK + 8 * g) as *mut V,
                            o[l],
                        );
                    }
                }
            }
            // The fence orders the streaming stores before the next unit reads these states.
            _mm_sfence();
        }
    });
}
