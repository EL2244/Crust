//! Prover kernels of the opening of specs/aggregate-inner-proof.md, section 9. Large tables of field elements
//! are kept in blocks of eight elements (`E8`), stored limb by limb. The kernels build weight tables, fold
//! columns and tables, and compute the round messages of the closing rounds.
use crate::boolean::field::*;
use crate::boolean::simd::*;
use rayon::prelude::*;

/// `add_tensor`, `round_eval`, `fold_top` and `fold_and_eval` use the thread pool above this many blocks.
/// `eval_tensor` does so above twice as many, and `add_query_rows` only if its estimated work is above that.
const SERIAL: usize = 512;
/// Two sums taken together, such as the two values of a round message.
type Pair = (E, E);
/// Returns the sum of `f(i)` over `i` below `n`, computed in parallel if `par` is set.
fn sum_pairs(n: usize, par: bool, f: impl Fn(usize) -> Pair + Sync + Send) -> Pair {
    let add = |a: Pair, b: Pair| (a.0 + b.0, a.1 + b.1);
    if par {
        (0..n).into_par_iter().map(f).reduce(|| (E::ZERO, E::ZERO), add)
    } else {
        (0..n).map(f).fold((E::ZERO, E::ZERO), add)
    }
}
/// Runs `f(i)` for each `i` below `n`, in parallel if `par` is set.
fn each(n: usize, par: bool, f: impl Fn(usize) + Sync + Send) {
    if par { (0..n).into_par_iter().for_each(f) } else { (0..n).for_each(f) }
}
/// Returns the images of the `E::BITS` basis bits under the map that takes `e` to the sum of `coef[i]` times
/// `e^(2^i)`. The image of bit `k` is at index `k`.
pub fn linearised_images(coef: &[E]) -> Vec<E> {
    (0..E::BITS / 8)
        .flat_map(|g| {
            let b: Vec<E> = (0..8)
                .map(|i| {
                    let mut e = E::ZERO;
                    e.0[g >> 3] = 1 << (8 * (g & 7) + i);
                    e
                })
                .collect();
            let (mut x, mut a) = (E8::from_slice(&b), Acc8::new());
            for c in coef {
                a.add_prod(x, E8::splat(*c));
                x = sqr8(x);
            }
            a.reduce().to_array()
        })
        .collect()
}
/// Returns the table of `2^|x|` entries whose entry `k` is `s` times the product of `x[b]` over the set bits
/// `b` of `k`.
fn tensor(x: &[E], s: E) -> Vec<E> {
    let mut t = Vec::with_capacity(1 << x.len());
    t.push(s);
    for v in x {
        for i in 0..t.len() {
            let e = t[i] * *v;
            t.push(e);
        }
    }
    t
}
/// Returns the table of `tensor(x, 1)` in blocks of eight; `x` has at least 3 coordinates.
fn tensor8(x: &[E]) -> Vec<E8> {
    let mut t = Vec::with_capacity(1 << (x.len() - 3));
    t.push(E8::from_slice(&tensor(&x[..3], E::ONE)));
    for v in &x[3..] {
        let v = E8::splat(*v);
        for i in 0..t.len() {
            let e = t[i].mul(v);
            t.push(e);
        }
    }
    t
}
/// Squares each element of a block.
#[inline(always)]
fn sqr8(a: E8) -> E8 {
    a.sqr()
}
/// Returns, for each `i` below 64, the sum over `s` below 64 of `X^s` times `t[s]` squared `i` times.
/// These are the sums of the ring switch; `t` holds at least 64 elements.
pub fn twisted_sums(t: &[E]) -> [E; 64] {
    let mut v: [E8; 8] = crate::boolean::arr::from_fn(|g| E8::from_slice(&t[8 * g..]));
    let beta: [V; 8] = crate::boolean::arr::from_fn(|g| {
        let b: [u64; 8] = crate::boolean::arr::from_fn(|i| 1 << (8 * g + i));
        // SAFETY: `load` reads eight words, and `b` holds eight.
        unsafe { load(b.as_ptr()) }
    });
    crate::boolean::arr::from_fn(|i| {
        if i > 0 {
            for g in 0..8 {
                v[g] = sqr8(v[g]);
            }
        }
        let mut a = Acc3::zero();
        for g in 0..8 {
            a.add_prod_k(v[g], beta[g]);
        }
        a.reduce().hsum()
    })
}
/// Returns the table whose entry `k` is the sum over `c` of `w[c]` times word `k` of column `c`, read in K.
/// Panics unless there is a weight for each column and the columns share one length `n`.
/// That length must be a multiple of 8 that is at most `FOLD_TILE` or a multiple of it.
pub(crate) fn fold_columns(cols: &[&[u64]], w: &[E]) -> Buf<E8> {
    assert!(!cols.is_empty() && w.len() >= cols.len(), "{} columns and {} weights", cols.len(), w.len());
    let n = cols[0].len();
    assert!(
        n >= 8
            && n.is_multiple_of(8)
            && (n <= FOLD_TILE || n.is_multiple_of(FOLD_TILE))
            && cols.iter().all(|c| c.len() == n),
        "columns must share one length n, a multiple of 8 that is at most {FOLD_TILE} or a multiple of it"
    );
    let mut out = Buf::<E8>::pooled(n / 8);
    let ws: Vec<E8> = w.iter().map(|x| E8::splat(*x)).collect();
    let tile = n.min(FOLD_TILE);
    // SAFETY: every column has `n` words and `tile` divides `n`, so `at + tile` is at most `n` for each
    // chunk. Each load reads eight words from `8 * g` with `g` below `tile / 8`, which also bounds the index
    // into `acc`. Prefetches use `wrapping_add` and read no memory.
    out.par_chunks_mut(tile / 8).enumerate().for_each(|(b, o)| unsafe {
        let mut acc = [[zero(); 2 * ED]; FOLD_TILE / 8];
        let at = tile * b;
        let mut ci = 0;
        let ahead = |c: usize| {
            if c < cols.len() {
                cols[c].as_ptr().add(at)
            } else {
                cols[(c - cols.len()).min(cols.len() - 1)].as_ptr().wrapping_add(at + tile)
            }
        };
        while ci + 2 <= cols.len() {
            let (p, q, wp, wq) =
                (cols[ci].as_ptr().add(at), cols[ci + 1].as_ptr().add(at), ws[ci].0, ws[ci + 1].0);
            let (n0, n1) = (ahead(ci + 4), ahead(ci + 5));
            for g in 0..tile / 8 {
                _mm_prefetch::<_MM_HINT_T1>(n0.wrapping_add(8 * g) as *const i8);
                _mm_prefetch::<_MM_HINT_T1>(n1.wrapping_add(8 * g) as *const i8);
                let (x, y, a) = (load(p.add(8 * g)), load(q.add(8 * g)), acc.get_unchecked_mut(g));
                for l in 0..ED {
                    a[2 * l] = xor3(
                        a[2 * l],
                        _mm512_clmulepi64_epi128::<0>(wp[l], x),
                        _mm512_clmulepi64_epi128::<0>(wq[l], y),
                    );
                    a[2 * l + 1] = xor3(
                        a[2 * l + 1],
                        _mm512_clmulepi64_epi128::<0x11>(wp[l], x),
                        _mm512_clmulepi64_epi128::<0x11>(wq[l], y),
                    );
                }
            }
            ci += 2;
        }
        if ci < cols.len() {
            let p = cols[ci].as_ptr().add(at);
            for g in 0..tile / 8 {
                let mut a = Acc3(acc[g]);
                a.add_prod_k(ws[ci], load(p.add(8 * g)));
                acc[g] = a.0;
            }
        }
        for (o, a) in o.iter_mut().zip(&acc) {
            *o = Acc3(*a).reduce();
        }
    });
    out
}
/// The count of words of each column that one task of `fold_columns` takes.
const FOLD_TILE: usize = 512;
/// Turns the images of the basis bits of a linear map on E over GF(2) into byte matrices.
/// Array `s` is for input byte `s`, and its entry `q` maps that byte to output byte `q`.
pub fn linear_map_matrices(img: &[E]) -> Vec<[u64; E::BYTES]> {
    img.chunks(8).map(|c| gfni_matrices_e(c.try_into().unwrap())).collect()
}
/// Applies the map of `linear_map_matrices` to each of the 64 elements in `x`.
///
/// # Safety
///
/// `m` must hold at least `E::BYTES` arrays.
#[inline(always)]
unsafe fn apply_map(m: &[[u64; E::BYTES]], x: &[E8; 8]) -> [E8; 8] {
    // SAFETY: the function's contract gives `m` at least `E::BYTES` arrays, and `s + 1` stays below
    // `E::BYTES`.
    unsafe {
        let p = e8_to_planes(x);
        let mut acc = [zero(); E::BYTES];
        for s in (0..E::BYTES).step_by(2) {
            let (a, b) = (p[s], p[s + 1]);
            let (ma, mb) = (m.get_unchecked(s), m.get_unchecked(s + 1));
            for q in 0..E::BYTES {
                acc[q] = xor3(acc[q], affine(a, ma[q]), affine(b, mb[q]));
            }
        }
        planes_to_e8(&acc)
    }
}
/// Returns the table whose entry `k` is the map of `img` applied to the sum of `mu[g]` times
/// `eq(points[g], k)`. Panics unless `img` holds all `E::BITS` images and there is one weight for each of at
/// least one point. The points must share one length `m`, with `m` at least 6 and below `usize::BITS`.
pub(crate) fn folded_weights(points: &[&[E]], mu: &[E], img: &[E]) -> Buf<E8> {
    assert_eq!(img.len(), E::BITS, "the map needs the images of all {} basis bits", E::BITS);
    assert!(
        !points.is_empty() && mu.len() == points.len(),
        "folded_weights needs one weight for each of at least one point"
    );
    let m = points[0].len();
    assert!(
        (3..usize::BITS as usize).contains(&m) && points.iter().all(|p| p.len() == m),
        "folded_weights needs points of one length m, 3 <= m < usize::BITS"
    );
    let mut out = Buf::<E8>::pooled((1usize << m).div_ceil(8));
    assert!(m >= 6, "a table of fewer than 64 rows");
    let mats = linear_map_matrices(img);
    let lo = m.min(9);
    let los: Vec<Vec<E8>> =
        points.iter().map(|p| eq_table(&p[..lo]).chunks(8).map(E8::from_slice).collect()).collect();
    let his: Vec<Vec<E>> = points.iter().zip(mu).map(|(p, u)| eq_table_scaled(&p[lo..], *u)).collect();
    // SAFETY: `mats` holds `E::BITS / 8 = E::BYTES` arrays, since `img` holds `E::BITS` images (asserted at
    // entry).
    out.par_chunks_mut(1 << (lo - 3)).enumerate().for_each(|(h, o)| unsafe {
        let hs: Vec<E8> = his.iter().map(|t| E8::splat(t[h])).collect();
        for (b, oo) in o.chunks_mut(8).enumerate() {
            let x: [E8; 8] = crate::boolean::arr::from_fn(|g| {
                let mut a = Acc8::new();
                for (l, hh) in los.iter().zip(&hs) {
                    a.add_prod(l[8 * b + g], *hh);
                }
                a.reduce()
            });
            oo.copy_from_slice(&apply_map(&mats, &x));
        }
    });
    out
}
/// Returns `scale` times `eq(p, .)` in blocks of eight; `p` has at least 3 coordinates.
pub fn eq_table8(p: &[E], scale: E) -> Buf<E8> {
    let mut t = Buf::<E8>::pooled(1 << (p.len() - 3));
    t[0] = E8::from_slice(&eq_table_scaled(&p[..3], scale));
    for (b, x) in p[3..].iter().enumerate() {
        let (x, (lo, hi)) = (E8::splat(*x), t.split_at_mut(1 << b));
        for (l, h) in lo.iter_mut().zip(hi) {
            *h = l.mul(x);
            *l = l.add(*h);
        }
    }
    t
}
/// Returns the table of `2^m` entries whose entry `k` is a sum over pairs `(column, a)`.
/// Each pair adds `a` times the sum over `s` of `wb[s]` times bit `s` of word `k` of the column.
/// Panics unless `m` is at least 6; each column needs `2^m` words and `wb` holds 64 weights.
pub fn weighted_bits(cols: &[(&[u64], E)], wb: &[E], m: usize) -> Buf<E8> {
    const P: usize = E::BYTES;
    let mut out = Buf::<E8>::pooled(1 << (m - 3));
    assert!(m >= 6, "a table of fewer than 64 rows");
    let w8: Vec<E8> = wb.chunks(8).map(E8::from_slice).collect();
    let mats: Vec<[[u64; P]; 8]> = cols
        .iter()
        .map(|(_, a)| crate::boolean::arr::from_fn(|b| gfni_matrices_e(&w8[b].mul(E8::splat(*a)).to_array())))
        .collect();
    out.par_chunks_mut(8).with_min_len(8).enumerate().for_each(|(b, o)| {
        let mut r = [zero(); P];
        for ((c, _), mt) in cols.iter().zip(&mats) {
            let c = &c[64 * b..64 * b + 64];
            // SAFETY: `c` has 64 words and `g` is below 8, so each load of eight words stays inside it.
            let pl =
                words_to_planes(crate::boolean::arr::from_fn(|g| unsafe { load(c.as_ptr().add(8 * g)) }));
            for s in (0..8).step_by(2) {
                for q in 0..P {
                    r[q] = xor3(r[q], affine(pl[s], mt[s][q]), affine(pl[s + 1], mt[s + 1][q]));
                }
            }
        }
        o.copy_from_slice(&planes_to_e8(&r));
    });
    out
}
/// Adds to entry `k` of `w` the value `scale` times the product of `x[b]` over the set bits `b` of `k`.
/// Panics unless `x` has at least 3 coordinates and `w` at least `2^(|x| - 3)` blocks.
pub(crate) fn add_tensor(w: &mut [E8], x: &[E], scale: E) {
    assert!(
        x.len() >= 3 && x.len() - 3 < usize::BITS as usize && w.len() >= 1 << (x.len() - 3),
        "a tensor of {} coordinates for {} blocks",
        x.len(),
        w.len()
    );
    let lo = x.len().min(9);
    let (l, h) = (tensor8(&x[..lo]), tensor(&x[lo..], scale));
    let p = SyncPtr(w.as_mut_ptr());
    // SAFETY: `c * l.len() + i` is below `h.len() * l.len() = 2^(|x| - 3)`, which is at most `w.len()`.
    // Each `c` writes its own run of blocks, so parallel calls do not overlap.
    each(h.len(), w.len() > SERIAL, |c| unsafe {
        let s = E8::splat(h[c]);
        for (i, b) in l.iter().enumerate() {
            let o = p.get().add(c * l.len() + i);
            *o = (*o).add(b.mul(s));
        }
    });
}
/// One query's index and coefficient, with its rows of the tables in K and in E.
type Query<'a> = ((&'a usize, &'a E), (&'a mut [K], &'a mut [E]));
/// What `add_query_rows` does beside its queries: an optional point and scale whose tensor it adds, and a
/// table `f`.
pub(crate) type Beside<'a> = (Option<(&'a [E], E)>, &'a [E8]);
/// Adds to entry `k` of `w` the sum over `j` of `coef[j]` times the product of `cm(idx[j] >> b)` over set
/// bits `b` of `k`. Here `w` has `2^m` entries and each index lies below `2^(m + r)`. The work is sparse
/// tensors on the low bits of each index, then butterflies on the rest. With `also`, it also adds the point's
/// tensor as `add_tensor` does, and it returns `round_eval(w, f)` if it can. Panics unless `m` is at least 3,
/// `m + r` is below `usize::BITS`, `w` has `2^(m - 3)` blocks and `f` its length.
pub(crate) fn add_query_rows(
    w: &mut [E8],
    m: usize,
    r: usize,
    idx: &[usize],
    coef: &[E],
    also: Option<Beside>,
) -> Option<Pair> {
    assert!(
        m >= 3 && m.checked_add(r).is_some_and(|x| x < usize::BITS as usize) && w.len() == 1 << (m - 3),
        "a table of {} blocks for m {m} and r {r}",
        w.len()
    );
    if let Some((_, f)) = also {
        assert_eq!(f.len(), w.len(), "a table f of {} blocks beside w of {}", f.len(), w.len());
    }
    // Slice `s` is a run of 2^sl consecutive entries of `w` at `(h << b0) + (s << sl)`, one for each `h`.
    let sl = m.min(5);
    let logt = idx.len().next_power_of_two().ilog2() as usize;
    // The low b0 bits of an index go to the sparse tensors, and the bits from b0 on to the butterflies over
    // nb blocks.
    let b0 = (m + r).saturating_sub(logt).clamp(sl, m);
    let nb = 1usize << (m + r - b0);
    let nv = 1usize << (sl - 3);
    // The slice index has b0 - sl bits, and its tensor factor is one entry of `ks` times one entry of `es`.
    let mb = (b0 + sl) / 2;
    let (n0, n1, n2) = (1usize << sl, 1usize << (mb - sl), 1usize << (b0 - mb));
    let tot = n0 + n1;
    let mut ks = vec![K::ZERO; idx.len() * tot];
    let mut es = vec![E::ZERO; idx.len() * n2];
    let cantor = &BASES.cantor;
    let prep = |((j, c), (kt, et)): Query| {
        let mut x = [K::ZERO; 40];
        for b in 0..b0 {
            let mut v = *j >> b;
            while v != 0 {
                x[b] += cantor[v.trailing_zeros() as usize];
                v &= v - 1;
            }
        }
        let (t0, t1) = kt.split_at_mut(n0);
        t0[0] = K::ONE;
        t1[0] = K::ONE;
        et[0] = *c;
        for b in 0..sl {
            for i in 0..1 << b {
                t0[i + (1 << b)] = t0[i] * x[b];
            }
        }
        for b in 0..mb - sl {
            for i in 0..1 << b {
                t1[i + (1 << b)] = t1[i] * x[sl + b];
            }
        }
        for b in 0..b0 - mb {
            for i in 0..1 << b {
                et[i + (1 << b)] = et[i] * x[mb + b];
            }
        }
    };
    idx.iter().zip(coef).zip(ks.chunks_mut(tot).zip(es.chunks_mut(n2))).for_each(prep);
    // `fill` marks the first query that writes each block; `sched` lists the butterflies as (i0, i1, twiddle,
    // kind).
    let mut live = vec![false; nb];
    let fill: Vec<(usize, bool)> = idx
        .iter()
        .map(|j| {
            let b = j >> b0;
            let f = !live[b];
            live[b] = true;
            (b, f)
        })
        .collect();
    let mut om = vec![0u64; nb];
    for i in 1..nb {
        om[i] = om[i & (i - 1)] ^ cantor[i.trailing_zeros() as usize].0;
    }
    let mut sched: Vec<(u32, u32, u64, u8)> = vec![];
    for b in b0..m {
        let d = 1usize << (b - b0);
        for i0 in (0..nb).filter(|i| i & d == 0) {
            let i1 = i0 + d;
            let kind = live[i0] as u8 | (live[i1] as u8) << 1;
            if kind != 0 {
                sched.push((i0 as u32, i1 as u32, om[(i0 >> (b - b0 + 1)) << 1], kind));
                live[i0] = true;
                live[i1] = true;
            }
        }
    }
    let per = 1usize << (m - b0);
    let dst = SyncPtr(w.as_mut_ptr());
    let slices = 1usize << (b0 - sl);
    let ood = also
        .and_then(|a| a.0)
        .map(|(x, s)| (tensor8(&x[..sl]), tensor(&x[sl..b0], s), tensor(&x[b0..], E::ONE)));
    let f = also.map(|a| a.1).filter(|_| per >= 2);
    // SAFETY: `buf` has `nb * nv` blocks; each block index is below `nb` and each `v` below `nv`. A row of
    // `ks` has `n0 + n1` entries and `8 * nv = n0`, so each load of eight entries stays in its row. The index
    // `at` is below `w.len()`, since `h`, `s` and `v` take disjoint bits of an index under `2^(m - 3)`.
    // Slices differ in `s`, so parallel calls write disjoint entries of `w`; `f` has the length of `w`.
    let work = |buf: &mut Buf<E8>, s: usize| unsafe {
        let p = buf.as_mut_ptr();
        let (s1, s2) = (s & (n1 - 1), s >> (mb - sl));
        for (j, (b, first)) in fill.iter().enumerate() {
            let kt = ks.as_ptr().add(j * tot);
            let c = E8::splat(es[j * n2 + s2] * *kt.add(n0 + s1));
            for v in 0..nv {
                let t = c.mul_k(load(kt.add(8 * v) as *const u64));
                let q = p.add(b * nv + v);
                *q = if *first { t } else { (*q).add(t) };
            }
        }
        for &(i0, i1, tw, kind) in &sched {
            let (a, b) = (p.add(i0 as usize * nv), p.add(i1 as usize * nv));
            match kind {
                1 => {
                    let t = splat(tw);
                    for v in 0..nv {
                        *b.add(v) = (*a.add(v)).mul_k(t);
                    }
                }
                2 => {
                    let t = splat(tw ^ 1);
                    for v in 0..nv {
                        let u = *b.add(v);
                        *a.add(v) = u;
                        *b.add(v) = u.mul_k(t);
                    }
                }
                _ => {
                    let t = splat(tw);
                    for v in 0..nv {
                        let u = *b.add(v);
                        let x = (*a.add(v)).add(u);
                        *a.add(v) = x;
                        *b.add(v) = if tw == 0 { u } else { x.mul_k(t).add(u) };
                    }
                }
            }
        }
        let mut lo = [E8::zero(); 4];
        if let Some(o) = &ood {
            let c = E8::splat(o.1[s]);
            for v in 0..nv {
                lo[v] = o.0[v].mul(c);
            }
        }
        let done = |h: usize, v: usize| {
            let at = (((h << b0) + (s << sl)) >> 3) + v;
            let o = dst.get().add(at);
            let mut x = *o;
            for k in 0..1usize << r {
                let i = (k << (m - b0)) + h;
                if live[i] {
                    x = x.add(*p.add(i * nv + v));
                }
            }
            if let Some(t) = &ood {
                x = x.add(lo[v].mul(E8::splat(t.2[h])));
            }
            *o = x;
            (x, at)
        };
        let Some(f) = f else {
            for h in 0..per {
                for v in 0..nv {
                    done(h, v);
                }
            }
            return (E::ZERO, E::ZERO);
        };
        let mut a = (Acc8::new(), Acc8::new());
        let half = per / 2;
        for h in 0..half {
            let nx = (((h + 2) << b0) + (s << sl)) >> 3;
            for q in [dst.get() as *const E8, f.as_ptr()] {
                for o in [nx, nx + f.len() / 2] {
                    for c in 0..3 * nv {
                        _mm_prefetch::<_MM_HINT_T0>((q.wrapping_add(o) as *const i8).wrapping_add(64 * c));
                    }
                }
            }
            for v in 0..nv {
                let ((w0, i0), (w1, i1)) = (done(h, v), done(h + half, v));
                acc_pair(&mut a, w0, w1, *f.get_unchecked(i0), *f.get_unchecked(i1));
            }
        }
        (a.0.reduce().hsum(), a.1.reduce().hsum())
    };
    let cost = slices * (sched.len() + fill.len() + 4 * per) * nv;
    let add = |a: Pair, b: Pair| (a.0 + b.0, a.1 + b.1);
    let out = if cost > 2 * SERIAL && slices > 1 {
        (0..slices)
            .into_par_iter()
            .map_init(|| Buf::<E8>::pooled(nb * nv), work)
            .reduce(|| (E::ZERO, E::ZERO), add)
    } else {
        let mut buf = Buf::<E8>::pooled(nb * nv);
        (0..slices).map(|s| work(&mut buf, s)).fold((E::ZERO, E::ZERO), add)
    };
    f.map(|_| out)
}
/// Adds `w0 f0` to the first sum and `(w0 + w1)(f0 + f1)` to the second, the two parts of a round message.
#[inline(always)]
fn acc_pair(a: &mut (Acc8, Acc8), w0: E8, w1: E8, f0: E8, f1: E8) {
    a.0.add_prod(w0, f0);
    a.1.add_prod(w0.add(w1), f0.add(f1));
}
/// Returns the round message for the top variable of `w` and `f`: the sum over the low half, and the leading
/// term. The tables share one length, a power of two of at least 2 blocks.
pub fn round_eval(w: &[E8], f: &[E8]) -> Pair {
    let h = w.len() / 2;
    let ch = h.min(128);
    sum_pairs(h / ch, w.len() > SERIAL, |c| {
        let mut a = (Acc8::new(), Acc8::new());
        for i in c * ch..(c + 1) * ch {
            acc_pair(&mut a, w[i], w[i + h], f[i], f[i + h]);
        }
        (a.0.reduce().hsum(), a.1.reduce().hsum())
    })
}
/// Returns `a + r (a + b)`, the table value at `r` between `a` and `b`.
#[inline(always)]
fn lerp(a: E8, b: E8, r: E8) -> E8 {
    a.add(a.add(b).mul(r))
}
/// Binds the top variable of both tables to `r` in place, with the result in the first half.
/// Panics unless the tables share one length of at least 2 blocks.
pub(crate) fn fold_top(w: &mut [E8], f: &mut [E8], r: E) {
    assert!(w.len() >= 2 && f.len() == w.len(), "tables of {} and {} blocks", w.len(), f.len());
    let h = w.len() / 2;
    let ch = h.min(128);
    let r = E8::splat(r);
    let ps = [SyncPtr(w.as_mut_ptr()), SyncPtr(f.as_mut_ptr())];
    // SAFETY: `i + h` is below `2 h`, which is at most the length of both tables; chunks write disjoint
    // entries.
    each(h / ch, w.len() > SERIAL, |c| unsafe {
        for p in ps {
            let p = p.get();
            for i in c * ch..(c + 1) * ch {
                *p.add(i) = lerp(*p.add(i), *p.add(i + h), r);
            }
        }
    });
}
/// Binds the top variable of both tables to `r` in place and returns the round message for the next variable.
/// Panics unless the tables share one length of at least 4 blocks.
pub(crate) fn fold_and_eval(w: &mut [E8], f: &mut [E8], r: E) -> Pair {
    assert!(w.len() >= 4 && f.len() == w.len(), "tables of {} and {} blocks", w.len(), f.len());
    let q = w.len() / 4;
    let ch = q.min(64);
    let r = E8::splat(r);
    let (pw, pf) = (SyncPtr(w.as_mut_ptr()), SyncPtr(f.as_mut_ptr()));
    // SAFETY: `i + 3 q` is below `4 q`, which is at most the length of both tables; chunks write disjoint
    // entries.
    sum_pairs(q / ch, w.len() > SERIAL, |c| unsafe {
        let (w, f) = (pw.get(), pf.get());
        let mut a = (Acc8::new(), Acc8::new());
        for i in c * ch..(c + 1) * ch {
            let (w0, w1) = (lerp(*w.add(i), *w.add(i + 2 * q), r), lerp(*w.add(i + q), *w.add(i + 3 * q), r));
            let (f0, f1) = (lerp(*f.add(i), *f.add(i + 2 * q), r), lerp(*f.add(i + q), *f.add(i + 3 * q), r));
            *w.add(i) = w0;
            *w.add(i + q) = w1;
            *f.add(i) = f0;
            *f.add(i + q) = f1;
            acc_pair(&mut a, w0, w1, f0, f1);
        }
        (a.0.reduce().hsum(), a.1.reduce().hsum())
    })
}
/// Returns the sum over `k` of `f[k]` times the product of `x[b]` over the set bits `b` of `k`.
pub fn eval_tensor(f: &[E8], x: &[E]) -> E {
    let lo = x.len().min(9);
    let (l, h) = (tensor8(&x[..lo]), tensor(&x[lo..], E::ONE));
    sum_pairs(h.len(), f.len() > 2 * SERIAL, |c| {
        let mut a = Acc8::new();
        for (u, v) in f[c * l.len()..].iter().zip(&l) {
            a.add_prod(*u, *v);
        }
        (a.reduce().hsum() * h[c], E::ZERO)
    })
    .0
}
/// Unpacks blocks into their elements, in order.
pub fn to_scalars(x: &[E8]) -> Vec<E> {
    x.iter().flat_map(|v| v.to_array()).collect()
}
#[cfg(test)]
pub(in crate::boolean) mod tests;
