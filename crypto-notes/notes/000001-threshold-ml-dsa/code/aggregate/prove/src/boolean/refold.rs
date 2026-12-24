//! Folds the words of the slot oracle O1 into a table of `2^a` rows for the opening of group 0.
//! The opening is that of specs/aggregate-inner-proof.md, section 9.
//! The Keccak states inside units are recomputed round by round rather than read from memory.
use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::keccak;
use crate::boolean::simd::*;
use crate::boolean::witness::input8;
use crate::boolean::witness::sel8;
use rayon::prelude::*;

/// Number of groups of eight slots that one task handles together.
const G: usize = 4;
/// Adds `wp * x + wq * y` to the unreduced accumulator `a`, for words `x` and `y` of eight slots.
#[inline(always)]
fn mac2(a: &mut [V; 2 * ED], wp: &E, x: V, wq: &E, y: V) {
    for l in 0..ED {
        let (p, q) = (splat(wp.0[l]), splat(wq.0[l]));
        a[2 * l] = xor3(a[2 * l], _mm512_clmulepi64_epi128::<0>(p, x), _mm512_clmulepi64_epi128::<0>(q, y));
        a[2 * l + 1] = xor3(
            a[2 * l + 1],
            _mm512_clmulepi64_epi128::<0x11>(p, x),
            _mm512_clmulepi64_epi128::<0x11>(q, y),
        );
    }
}
/// Adds `w * x` to the unreduced accumulator `a`, for a word `x` of eight slots.
#[inline(always)]
fn mac1(a: &mut [V; 2 * ED], w: &E, x: V) {
    let mut t = Acc3(*a);
    t.add_prod_k(E8::splat(*w), x);
    *a = t.0;
}
/// Runs one Keccak round on the states of eight slots and adds each lane, weighted by `w`, to `acc`.
#[inline(never)]
fn step(st: &mut [V; 25], rc: u64, km: V, w: &[E; 25], acc: &mut [V; 2 * ED]) {
    *st = keccak::round8m(st, rc, km);
    let mut a = *acc;
    for l in (0..24).step_by(2) {
        mac2(&mut a, &w[l], st[l], &w[l + 1], st[l + 1]);
    }
    mac1(&mut a, &w[24], st[24]);
    *acc = a;
}
/// Folds the words of `w` with weights `eqc` over the word coordinates above the low `a`.
/// Entry `i + 2^n * r` is the sum over `c` of `eqc[c]` times word `c * 2^a + r` of slot `i`.
/// Words outside the circuit's used ranges add nothing, and unit states are recomputed from unit inputs.
/// `t` must be a tail of `w`. Panics unless `w` fits `c` and `t` in shape, or if `a` exceeds `c.tl`.
pub(crate) fn fold_witness(
    c: &Circuit,
    w: &Witness,
    t: &crate::boolean::tail::Tail,
    a: usize,
    eqc: &[E],
) -> Buf<E8> {
    crate::boolean::shape::assert_witness_of(c, w);
    t.assert_of(w);
    assert!(a <= c.tl);
    let n = w.n;
    let rows = 1usize << a;
    let mut in_unit = vec![false; 1 << c.tl];
    for u in &c.units {
        for r in 0..u.rc.len() {
            in_unit[u.t0 + r] = true;
        }
    }
    let mut used = vec![false; 1 << c.log_words()];
    c.used.iter().filter(|r| r.0 < r.1).for_each(|r| used[r.0..r.1].fill(true));
    let free = |j: &usize| used[*j] && (j >> c.tl >= 25 || !in_unit[j & ((1 << c.tl) - 1)]);
    // The rows fall into pieces that no unit crosses, if such exist, and a task takes one piece.
    let within = |p: usize| c.units.iter().all(|u| u.t0 / p == (u.t0 + u.rc.len() - 1) / p);
    let piece = (7..a).map(|b| 1usize << b).find(|p| within(*p)).unwrap_or(rows);
    let of = |j: usize| (j & (rows - 1)) / piece;
    let part = |p: usize| -> (Vec<usize>, Vec<usize>) {
        let words = (0..used.len()).step_by(rows).flat_map(|at| at + p * piece..at + (p + 1) * piece);
        ((0..c.units.len()).filter(|k| of(c.units[*k].t0) == p).collect(), words.filter(free).collect())
    };
    let parts: Vec<_> = (0..rows / piece).into_par_iter().map(part).collect();
    let lanes: Vec<[E; 25]> = (0..1usize << (c.tl - a))
        .map(|h| crate::boolean::arr::from_fn(|l| eqc[(l << (c.tl - a)) + h]))
        .collect();
    let mut out = Buf::<E8>::pooled(rows << (n - 3));
    let dst = SyncPtr(out.as_mut_ptr());
    let base = w.data.as_ptr() as usize;
    // With a uniform tail, the blocks before it and the last block are computed, and the last value fills the
    // tail. With a zero tail, the blocks from the first one past `zero_from` are zero and are not computed.
    let (nn, act, zt) = (1usize << n, w.active, t.zero_tail());
    let tail = if zt { t.zero_from().next_multiple_of(8 * G) } else { t.tail() };
    let last = nn / (8 * G) - 1;
    let tasks = nn / (8 * G) * parts.len();
    (0..tasks)
        .into_par_iter()
        .with_max_len((tasks / (4 * rayon::current_num_threads())).max(1))
        .map(|x| (x % (last + 1), x / (last + 1)))
        .filter(|(b, _)| b * 8 * G < tail || (!zt && *b == last))
        .for_each_init(
            || Buf::<[[V; 2 * ED]; G]>::pooled(piece),
            // SAFETY: `assert_witness_of` holds, so each word that a term, a used range or `input8` names
            // lies in `w.data`. Since `blk <= last`, `i0 + 8 * G <= 2^n`, so each prefetch, load and input
            // stays in a word's row. The indices `t & (piece - 1)` and `j & (piece - 1)` fit `acc`, which has
            // `piece` entries. `out` has `rows << (n - 3)` entries and row `part * piece + r` is below
            // `rows`. Entry `blk * G + g` is below `2^(n - 3)`, so each store is in bounds. `out` comes from
            // a pooled `Buf`, so each `V` that a streaming store writes is 64-byte aligned. Task (blk, part)
            // alone writes entries `blk * G..(blk + 1) * G` of each row of its piece of `out`. It fences its
            // streaming stores before it returns, and nothing writes `w` while it is borrowed.
            |acc, (blk, part)| unsafe {
                let (units, free) = &parts[part];
                let base = base as *const u64;
                let i0 = blk * 8 * G;
                acc.fill([[zero(); 2 * ED]; G]);
                let km: [V; G] = core::array::from_fn(|g| sel8(act, i0 + 8 * g));
                let fetch = |u: &Unit| {
                    for e in &u.input {
                        for t in &e.terms {
                            let (Term::Rot { word, .. } | Term::Spread { word, .. }) = *t;
                            for g in 0..G {
                                _mm_prefetch::<_MM_HINT_T1>(
                                    base.add(((word as usize) << n) + i0 + 8 * g) as *const i8
                                );
                            }
                        }
                    }
                };
                if let Some(k) = units.first() {
                    fetch(&c.units[*k]);
                }
                let per =
                    free.len().div_ceil(units.iter().map(|k| c.units[*k].rc.len()).sum::<usize>().max(1));
                let mut at = 0;
                for (x, &k) in units.iter().enumerate() {
                    let u = &c.units[k];
                    if let Some(v) = units.get(x + 1) {
                        fetch(&c.units[*v]);
                    }
                    let mut st: [[V; 25]; G] = crate::boolean::arr::from_fn(|g| {
                        crate::boolean::arr::from_fn(|l| {
                            input8(c, &w.by_slot, [k, l], base, n, i0 + 8 * g, km[g])
                        })
                    });
                    for (r, rc) in u.rc.iter().enumerate() {
                        let t = u.t0 + r;
                        let (wl, ac) = (&lanes[t >> a], acc.get_unchecked_mut(t & (piece - 1)));
                        // Request a share of the free words now, so that they arrive in cache while the
                        // rounds run.
                        for j in &free[at.min(free.len())..(at + per).min(free.len())] {
                            for g in 0..G {
                                _mm_prefetch::<_MM_HINT_T1>(base.add((j << n) + i0 + 8 * g) as *const i8);
                            }
                        }
                        at += per;
                        for g in 0..G {
                            step(&mut st[g], *rc, km[g], wl, &mut ac[g]);
                        }
                    }
                }
                for j in free {
                    let (e, ac) = (&eqc[j >> a], acc.get_unchecked_mut(j & (piece - 1)));
                    for g in 0..G {
                        mac1(&mut ac[g], e, load(base.add((j << n) + i0 + 8 * g)));
                    }
                }
                for r in 0..piece {
                    for g in 0..G {
                        let v = Acc3(acc[r][g]).reduce();
                        let p = dst.get().add(((part * piece + r) << (n - 3)) + blk * G + g) as *mut V;
                        for l in 0..ED {
                            _mm512_stream_si512(p.add(l), v.0[l]);
                        }
                    }
                }
                _mm_sfence();
            },
        );
    if tail < nn {
        let o = &mut out[..];
        for r in 0..rows {
            let v = if zt { E8::zero() } else { o[(r << (n - 3)) + nn / 8 - 1] };
            o[(r << (n - 3)) + tail / 8..(r << (n - 3)) + nn / 8 - if zt { 0 } else { G }].fill(v);
        }
    }
    out
}
#[cfg(test)]
mod tests;
