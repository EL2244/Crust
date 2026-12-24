//! Builds the table `zhat` of the Boolean half of specs/aggregate-inner-proof.md, section 8.
//! Entry `64 j + s` sums, over slots `i`, `eq(point, i)` times bit `s` of word `j` of slot `i`.
//! A task of `zhat` runs a span of rounds again, from the unit's input or from the stored state before it.
//! `zhat_blocks` reads the used words, states too, and also gives the sums that the linear check starts from.
use super::*;
use crate::boolean::arr::from_fn;
use crate::boolean::linear_check::Word;
use crate::boolean::linear_check::word_soa;
use crate::boolean::simd::*;
use crate::boolean::witness::input8;
use crate::boolean::witness::sel8;

/// The number of bytes of an element of `E`, and so of byte planes in an accumulator.
const Q: usize = E::BYTES;
/// The number of rounds of a unit that one task of `zhat` runs.
const SPAN: usize = 6;
/// The working space of one task of `zhat`.
#[repr(C, align(64))]
struct Scratch {
    /// Eight groups of 25 lanes, each vector holding the lane of eight slots.
    st: [[V; 25]; 8],
    /// Byte planes for each round of a span and each lane.
    acc: [[[V; Q]; 25]; SPAN],
}
/// Adds the weighted bits of one lane of 64 slots into the byte planes `acc`, or sets them with `FIRST`.
///
/// # Safety
///
/// `st` must be valid for reads of `V` at offsets `0, 25, 50, ..., 175`, one lane in each of eight
/// groups. `st` must be aligned to 64 bytes, as reads through a `*V` need.
#[inline(never)]
unsafe fn word<const FIRST: bool>(st: *const V, m: &Matrices, acc: &mut [V; Q]) {
    // SAFETY: the function's contract covers the reads, and `25 * g` stays at or below 175 as `g` is below 8.
    unsafe {
        let d: [V; 8] =
            crate::boolean::arr::from_fn(|g| transpose_bits_rev(transpose_bytes(*st.add(25 * g))));
        for q in 0..Q {
            let f = |g: usize| affine(d[g], m[q][g]);
            let a = if FIRST { xor(f(0), f(1)) } else { xor3(acc[q], f(0), f(1)) };
            acc[q] = xor3(xor3(xor3(a, f(2), f(3)), f(4), f(5)), f(6), f(7));
        }
    }
}
/// Does the work of `word` for two words of 64 slots, which share each load of a matrix.
/// With `DOT` it also returns the sum of `weights` times the words of `words[AT]`.
#[inline(never)]
fn two<const FIRST: bool, const DOT: bool, const AT: usize>(
    words: [&[u64; 64]; 2],
    m: &Matrices,
    acc: &mut [[V; Q]],
    weights: &[E8; 8],
) -> Acc3 {
    // SAFETY: `g % 8` is below 8, so the eight words read lie within the 64 of `words[x]`.
    let at = |x: usize, g: usize| unsafe { load(words[x].as_ptr().add(8 * (g % 8))) };
    let d: [[V; 8]; 2] = from_fn(|x| from_fn(|g| transpose_bits_rev(transpose_bytes(at(x, g)))));
    let ([a, b, ..], mut sum) = (acc, Acc3::zero()) else { panic!("two sets of planes") };
    for l in 0..ED {
        let mut dot = zero();
        for (g, q) in (8 * l..8 * l + 8).enumerate() {
            let mut x = if FIRST { [zero(); 2] } else { [a[q], b[q]] };
            for i in [0, 2, 4, 6] {
                x = from_fn(|y| xor3(x[y], affine(d[y][i], m[q][i]), affine(d[y][i + 1], m[q][i + 1])))
            }
            [a[q], b[q]] = x;
            if DOT {
                dot = xor3(dot, cl0(weights[g].0[l], at(AT, g)), cl1(weights[g].0[l], at(AT, g)))
            }
        }
        sum.0[2 * l] = dot
    }
    sum
}
/// Prefetches the 64 words of a later call of `two`.
#[inline(always)]
fn fetch(words: &[u64; 64]) {
    words.as_chunks::<8>().0.iter().for_each(|x| _mm_prefetch::<_MM_HINT_T0>(x.as_ptr().cast()))
}
/// Runs one Keccak round with constant `rc` on the states of eight slots, under the slot mask `km`.
#[inline(never)]
fn round(s: &mut [V; 25], rc: u64, km: V) {
    *s = keccak::round8m(s, rc, km);
}
/// Bit matrices for `affine`, indexed by byte `q` of a weight and by group `g` of eight slots.
type Matrices = [[u64; 8]; Q];
/// Lists the batches of 64 slots that a table sums, each with the weights `eq(point, i)` of its slots.
fn batches(t: &Tail, point: &[E]) -> Vec<(usize, [E8; 8])> {
    let (lo, hi) = (word_soa(&eq_table(&point[..6])), eq_table(&point[6..]));
    let one = |b: usize, h: E| (b, lo.map(|x| x.mul(E8::splat(h))));
    let head = t.pad().map_or(hi.len(), |x| x.0);
    // Batches in the uniform tail have equal states, so one of them carries the weight of all.
    // A zero tail has zero states and needs no batch.
    let last = t.pad().filter(|_| !t.zero_tail()).map(|x| one(x.1, hi[head..].iter().copied().sum()));
    (0..head).map(|b| one(b, hi[b])).chain(last).collect()
}
/// Builds, for each factor in `by` and each batch, the matrices of the batch's weights times that factor.
/// After the reversed bit transpose, bit `k` of a byte belongs to slot `7 - k`, as `matrices_rev` takes it.
fn matrices(batches: &[(usize, [E8; 8])], by: &[E]) -> Vec<Matrices> {
    let one = |x: usize| {
        let (by, weights) = (E8::splat(by[x / batches.len()]), &batches[x % batches.len()].1);
        let m: [_; 8] = from_fn(|g| matrices_rev(weights[g].mul(by)).to_array());
        from_fn(|q| from_fn(|g| m[g][q % 8].0[q / 8]))
    };
    (0..by.len() * batches.len()).into_par_iter().map(one).collect()
}
/// Computes `zhat` at the slot point `point` over all words of `c`; words outside the used ranges get zero.
/// `t` must be a tail of `w`. Panics unless `w` fits `c` and `t` in shape and `point` has `w.n` coordinates.
pub(crate) fn zhat(c: &Circuit, w: &Witness, t: &Tail, point: &[E]) -> Buf<E> {
    crate::boolean::shape::assert_witness_of(c, w);
    t.assert_of(w);
    assert_eq!(point.len(), w.n, "a point of {} coordinates for 2^{} instances", point.len(), w.n);
    let n = w.n;
    let bl = batches(t, point);
    let (mats, batches) = (matrices(&bl, &[E::ONE]), bl.len());
    let spans: Vec<(usize, usize)> = c
        .units
        .iter()
        .enumerate()
        .flat_map(|(i, u)| (0..u.rc.len()).step_by(SPAN).map(move |r| (i, r)))
        .collect();
    let per = batches
        / (3 * rayon::current_num_threads()).div_ceil(spans.len().max(1)).next_power_of_two().min(batches);
    let parts = batches.div_ceil(per);
    let mut state = vec![false; 1 << c.log_words()];
    for u in &c.units {
        for r in 0..u.rc.len() {
            for l in 0..25 {
                state[c.word(l, u.t0 + r)] = true;
            }
        }
    }
    let mut rest = vec![];
    for &(a, b) in &c.used {
        let mut j = a;
        while j < b {
            if state[j] {
                j += 1;
                continue;
            }
            let s = j;
            while j < b && !state[j] {
                j += 1;
            }
            rest.push((s, j));
        }
    }
    // With one part a span, each state word is written once and needs no zeros first.
    let once = parts == 1;
    let mut out = Buf::<E>::pooled(64 << c.log_words());
    out.par_chunks_mut(64)
        .zip(&state)
        .with_min_len(128)
        .filter(|x| !(once && *x.1))
        .for_each(|x| x.0.fill(E::ZERO));
    crate::boolean::partial::partial_eval_ranges_into_head(w, &rest, point, t.tail(), &mut out);
    let op = SyncPtr(out.ptr());
    let locks: Vec<std::sync::Mutex<()>> = spans.iter().map(|_| Default::default()).collect();
    (0..spans.len() * parts).into_par_iter().for_each_init(
        || Buf::<u8>::pooled(size_of::<Scratch>()),
        // SAFETY: `buf` has the size of a `Scratch`, which is plain data, so any content is valid.
        // A pooled buffer is aligned to 4,096 bytes, which covers the 64 that `Scratch` needs.
        // `word` reads lane `l` of the eight groups of `s.st`, at offsets below 200. Each read is aligned,
        // since `s.st` starts the aligned `Scratch` and a `V` takes 64 bytes.
        // Reads by `load` and `input8` lie in the witness, whose shape was checked at entry.
        // Each word `c.word(l, t)` is below `2^log_words`, so the 64 entries written at it lie in `out`.
        // Spans write different words of `out`, and a span's lock orders its parts.
        |buf, it| unsafe {
            let s = &mut *(buf.as_mut_ptr() as *mut Scratch);
            let (sp, part) = (it % spans.len(), it / spans.len());
            let (unit, r0) = spans[sp];
            let u = &c.units[unit];
            let nr = SPAN.min(u.rc.len() - r0);
            let base = w.data.as_ptr();
            let first = part * per;
            for k in first..batches.min(first + per) {
                let b = bl[k].0;
                for l in 0..25 {
                    for g in 0..8 {
                        let i = b * 64 + 8 * g;
                        s.st[g][l] = if r0 == 0 {
                            input8(c, &w.by_slot, [unit, l], base, n, i, sel8(w.active, i))
                        } else {
                            let p = base.add((c.word(l, u.t0 + r0 - 1) << n) + i);
                            _mm_prefetch::<_MM_HINT_T1>(p.wrapping_add(64) as *const i8);
                            load(p)
                        };
                    }
                }
                for r in 0..nr {
                    for g in 0..8 {
                        if b * 64 + 8 * g >= t.zero_from() {
                            continue;
                        }
                        round(&mut s.st[g], u.rc[r0 + r], sel8(w.active, b * 64 + 8 * g));
                    }
                    for l in 0..25 {
                        // `word` reads lane `l` of `s.st[g]` for every `g`, so the pointer starts from the
                        // whole array.
                        let p = core::ptr::addr_of!(s.st).cast::<V>().add(l);
                        if k == first {
                            word::<true>(p, &mats[k], &mut s.acc[r][l])
                        } else {
                            word::<false>(p, &mats[k], &mut s.acc[r][l])
                        }
                    }
                }
            }
            let _g = locks[sp].lock().unwrap();
            for r in 0..nr {
                for l in 0..25 {
                    let e = planes_to_e8(&s.acc[r][l]);
                    let o = op.get().add(c.word(l, u.t0 + r0 + r) * 64);
                    for g in 0..8 {
                        for (k, v) in e[g].to_array().into_iter().enumerate() {
                            *o.add(8 * g + k) = if once { v } else { *o.add(8 * g + k) + v };
                        }
                    }
                }
            }
        },
    );

    out
}
/// The table `zhat` of a slot whose steps come in 32 blocks, with the sums that its linear check starts from.
/// Word `2^tl l + 2^bl b + t'` is step `t'` of block `b` in lane `l`.
pub(crate) struct Blocks<'a> {
    /// `zhat` at the used words, apart from those that `bound` serves; other entries are not written.
    pub z: Buf<E>,
    /// Whether the words of block `b` in lane `l` are used, at `32 l + b`.
    pub used: Vec<bool>,
    /// Entry `64 (2^bl l + t') + s` of `sums[k]` sums `by[k][b]` times `zhat` at bit `s` of block `b`'s word.
    pub sums: [Buf<E>; 2],
    /// Entry `32 (2^bl l + t') + b` sums `X^s` times `zhat` at bit `s` of block `b`'s word.
    pub in_k: Buf<E>,
    /// Lanes below `bare.0` keep no table in `z` for their blocks below `bare.1`.
    bare: (usize, usize),
    /// The batches of slots and their weights, as `batches` gives them.
    batches: Vec<(usize, [E8; 8])>,
    w: &'a Witness,
}
/// The number of blocks that share one pass over a set of matrices.
const RUN: usize = 4;
/// With at most this many batches, blocks weighed by `by` take their sums from the bits and keep no table.
const FEW: usize = 3;
/// Builds a `Blocks` in one pass over the committed words; `by` weighs the first blocks of each lane.
/// With few batches, lanes below `read` keep no table in those blocks, and `bound` serves them.
/// Panics unless `w` holds the circuit's words, the point fits, and the used ranges are whole blocks.
pub(crate) fn zhat_blocks<'a>(
    c: &Circuit,
    w: &'a Witness,
    t: &Tail,
    point: &[E],
    by: [&[E]; 2],
    read: usize,
) -> Blocks<'a> {
    crate::boolean::shape::assert_fits(w);
    t.assert_of(w);
    assert!(
        w.log_words >= 11 && (6..=w.log_words - 5).contains(&c.tl),
        "a witness with fewer words than the circuit"
    );
    assert!(point.len() == w.n && by[0].len() == by[1].len() && by[0].len() <= 32);
    let (tl, bl) = (c.tl, c.tl - 5);
    let mut used = vec![false; 32 * 32];
    for u in &c.used {
        assert!((u.0 | u.1) % (1 << bl) == 0, "a used range that cuts a block");
        used[u.0 >> bl..u.1 >> bl].fill(true)
    }
    let batches = batches(t, point);
    assert!(!batches.is_empty());
    let bare = (if batches.len() <= FEW { read } else { 0 }, by[0].len());
    let (mats, twice) =
        (matrices(&batches, &[E::ONE]), by.map(|x| matrices(&batches, if bare.0 > 0 { x } else { &[] })));
    let first = |x: V| _mm_cvtsi128_si64(_mm256_castsi256_si128(_mm512_castsi512_si256(x))) as u64;
    let by = by.map(|x| -> Vec<[u64; KARA]> { x.iter().map(|e| kara(E8::splat(*e)).map(first)).collect() });
    let powers = word_soa(&(0..64).map(|s| E::from(K(1 << s))).collect::<Vec<_>>());
    let z = Buf::<E>::pooled(64 << c.log_words());
    let (mut sums, mut in_k) =
        ([0, 1].map(|_| Buf::<E>::pooled(64 << (5 + bl))), Buf::<E>::pooled(32 << (5 + bl)));
    let (to, [s0, s1]) = (SyncPtr(z.ptr()), &mut sums);
    let steps = RUN.min(1 << bl);
    let tasks =
        s0.par_chunks_mut(64 * steps).zip(s1.par_chunks_mut(64 * steps)).zip(in_k.par_chunks_mut(32 * steps));
    tasks.enumerate().with_min_len(2).for_each(|(x, ((s0, s1), in_k))| {
        let (l, from) = ((x * steps) >> bl, (x * steps) & ((1 << bl) - 1));
        let col = |b: usize, step: usize| w.col((l << tl) + (b << bl) + from + step).as_chunks::<64>().0;
        let (mut both, none) = ([[[zero(); Q]; RUN]; 2], if l < bare.0 { bare.1 } else { 0 });
        in_k.fill(E::ZERO);
        let live: Vec<usize> = (0..32).filter(|b| used[32 * l + b]).collect();
        let (bits, live) = live.split_at(live.partition_point(|b| *b < none));
        for (x, b) in bits.iter().enumerate() {
            for step in (0..steps).step_by(2) {
                for (k, (i, weights)) in batches.iter().enumerate() {
                    let (words, at) = ([&col(*b, step)[*i], &col(*b, step + 1)[*i]], b * batches.len() + k);
                    (step..step + 2).for_each(|step| fetch(&col(*bits.get(x + 1).unwrap_or(b), step)[*i]));
                    in_k[32 * step + b] +=
                        two::<false, true, 0>(words, &twice[0][at], &mut both[0][step..], weights).total();
                    in_k[32 * step + 32 + b] +=
                        two::<false, true, 1>(words, &twice[1][at], &mut both[1][step..], weights).total()
                }
            }
        }
        let (mut planes, mut e, mut out) = ([[zero(); Q]; RUN], [[E8::zero(); 8]; RUN], E8::zero());
        let mut acc = [[Acc8::new(); 8]; 2];
        for step in 0..steps {
            for (run, at) in live.chunks(RUN).zip((0..).step_by(RUN)) {
                for (k, ((i, weights), m)) in batches.iter().zip(&mats).enumerate() {
                    for (x, b) in run.iter().enumerate() {
                        match (batches.get(k + 1), live.get(at + RUN + x)) {
                            (Some(next), _) => fetch(&col(*b, step)[next.0]),
                            (_, Some(next)) => fetch(&col(*next, step)[batches[0].0]),
                            _ => fetch(&col(live[x], (step + 1) % steps)[batches[0].0]),
                        }
                    }
                    for (b, planes) in run.chunks(2).zip(planes.chunks_mut(2)) {
                        let words = [&col(b[0], step)[*i], &col(b[b.len() - 1], step)[*i]];
                        let f = if k == 0 { two::<true, false, 0> } else { two::<false, false, 0> };
                        f(words, m, planes, weights);
                    }
                }
                for ((b, e), planes) in run.iter().zip(&mut e).zip(&planes) {
                    *e = planes_to_e8(planes);
                    let mut sum = Acc3::zero();
                    e.iter().zip(&powers).for_each(|(y, x)| sum.add_prod_k(*y, x.0[0]));
                    in_k[32 * step + b] = sum.total()
                }
                // The stores to `z` go out in small parts, so that they drain while the products run.
                for g in 0..8 {
                    for (b, e) in run.iter().zip(&e) {
                        let j = (l << tl) + (b << bl) + from + step;
                        // SAFETY: `out` has room for eight values of `E`. `l` is below 32 and `tl` is at most
                        // `log_words - 5`, so `j` is below `2^log_words`. So the entries of word `j` lie in
                        // `z`. `z` is a pooled buffer aligned to 4,096 bytes, and each store starts a
                        // multiple of 64 bytes into it. So each address is aligned, as a stream store needs.
                        // Only this task writes these words, and it fences before it returns.
                        unsafe {
                            e[g].store_aos((&raw mut out).cast());
                            (0..ED).for_each(|q| {
                                _mm512_stream_si512(to.get().add(64 * j + 8 * g).cast::<V>().add(q), out.0[q])
                            })
                        }
                    }
                    for (acc, by) in acc.iter_mut().zip(&by).filter(|_| run[0] < bare.1) {
                        let mut a = acc[g].0;
                        for (by, e) in run.iter().map_while(|b| by.get(*b)).zip(&e) {
                            let y = kara(e[g]);
                            for i in 0..KARA {
                                let x = splat(by[i]);
                                a[2 * i] = xor(a[2 * i], cl0(y[i], x));
                                a[2 * i + 1] = xor(a[2 * i + 1], cl1(y[i], x));
                            }
                        }
                        acc[g].0 = a
                    }
                }
            }
            for (k, to) in [&mut *s0, &mut *s1].into_iter().enumerate() {
                let sum = if l < bare.0 {
                    planes_to_e8(&both[k][step])
                } else {
                    from_fn(|g| core::mem::take(&mut acc[k][g]).reduce())
                };
                let to = to[64 * step..].as_chunks_mut::<8>().0;
                // SAFETY: each chunk has room for eight values of `E`.
                to.iter_mut().zip(sum).for_each(|(to, a)| unsafe { a.store_aos(to.as_mut_ptr()) })
            }
        }
        _mm_sfence();
    });
    Blocks { z, used, sums, in_k, bare, batches, w }
}
impl Blocks<'_> {
    /// At `32 l + b`, for each used block with no table, sums `eq(r, t')` times `zhat` at step `t'` of the
    /// block. Other places hold `None`, and the list ends after the last lane of such blocks.
    pub fn bound(&self, r: &[E]) -> Vec<Option<Word>> {
        let mats = matrices(&self.batches, &if self.bare.0 > 0 { eq_table(r) } else { vec![] });
        let bare = |x: &usize| x % 32 < self.bare.1 && self.used[*x];
        const RUN: usize = 8;
        let some = |x: usize| {
            let (live, mut planes): (Vec<usize>, _) =
                ((x..x + RUN).filter(bare).collect(), [[zero(); Q]; RUN]);
            for (step, mats) in mats.chunks(self.batches.len()).enumerate() {
                for ((i, weights), m) in self.batches.iter().zip(mats) {
                    let words =
                        |x: usize, step: usize| &self.w.col((x << r.len()) + step).as_chunks::<64>().0[*i];
                    live.iter().for_each(|x| fetch(words(*x, (step + 1) % (1 << r.len()))));
                    for (x, planes) in live.chunks(2).zip(planes.chunks_mut(2)) {
                        two::<false, false, 0>(
                            [words(x[0], step), words(x[x.len() - 1], step)],
                            m,
                            planes,
                            weights,
                        );
                    }
                }
            }
            (x..x + RUN).map(move |x| Some(planes_to_e8(&planes[live.iter().position(|y| *y == x)?])))
        };
        (0..32 * self.bare.0).into_par_iter().step_by(RUN).flat_map_iter(some).collect()
    }
}
