//! The layers of products of the cells' tree, and the rounds over them.
use super::*;
use crate::outer::exponent_sums::W4;
use crate::outer::exponent_sums::add4;
use crate::outer::exponent_sums::mulx;
use crate::outer::exponent_sums::ones;
use crate::outer::exponent_sums::points;
use crate::outer::exponent_sums::scale_into;

/// The columns of one layer, place by place: w values a place, column c at offset `at[c]`. A column without an
/// offset is all ones, and so are the blocks that are not busy.
pub(super) struct Layer {
    pub(super) w: usize,
    pub(super) at: Vec<Option<usize>>,
    pub(super) d: Buf<E8>,
}
impl Layer {
    /// A layer with the live columns, in the order in which the rounds read them.
    pub(super) fn new(places: usize, live: Vec<bool>) -> Layer {
        // The columns of a slot lie together, in the order in which the rounds read them.
        let mut cols: Vec<usize> = live.iter().enumerate().filter(|x| *x.1).map(|x| x.0).collect();
        cols.sort_by_key(|c| c % SO);
        let at = (0..live.len()).map(|c| cols.iter().position(|x| *x == c)).collect();
        Layer { w: cols.len(), at, d: Buf::pooled(cols.len() * places) }
    }
}
/// The layers above the leaves, lowest first; the first has arity four.
pub(super) fn tree(l: &Terms, arity: &[usize]) -> Vec<Layer> {
    let (n, ns) = (l.busy, l.slots.len());
    let mut v = vec![Layer::new(n, (0..8 * SO).map(|c| l.slots.contains(&(c % SO))).collect())];
    let mut kids: Vec<Vec<(usize, Vec<usize>)>> = vec![];
    for &a in arity {
        let at = &v.last().unwrap().at;
        let h = at.len() / a;
        let k: Vec<Vec<usize>> =
            (0..h).map(|c| at[c..].iter().step_by(h).flatten().copied().collect()).collect();
        let up = Layer::new(n, k.iter().map(|x| !x.is_empty()).collect());
        kids.push(up.at.iter().zip(k).filter_map(|(o, k)| Some(((*o)?, k))).collect());
        v.push(up)
    }
    let w: Vec<usize> = v.iter().map(|y| y.w).collect();
    let mut parts: Vec<Vec<&mut [E8]>> = (0..l.busy_runs).map(|_| vec![]).collect();
    for y in &mut v {
        parts.iter_mut().zip(l.by_run(&mut y.d, y.w)).for_each(|(p, x)| p.push(x))
    }
    parts.par_iter_mut().enumerate().for_each(|(q, p)| {
        for r in 0..ns {
            // The terms of column j + 1 are the squares of those of column j.
            let u = ladder(l.u[q * ns + r]);
            let (mut ab, mut ac, mut bc) = (u[0] * u[8], u[0] * u[16], u[8] * u[16]);
            let mut abc = ab * u[16];
            for j in 0..8 {
                let (a, b, c) = (u[j], u[j + 8], u[j + 16]);
                if j > 0 {
                    (ab, ac, bc, abc) = (ab.sq(), ac.sq(), bc.sq(), abc.sq())
                }
                for (i, o) in l.runs[q].clone().zip(p[0].chunks_exact_mut(w[0])) {
                    let e = l.ex[i * ns + r];
                    let (x, y, z) = (mask(e, j), mask(e, j + 8), mask(e, j + 16));
                    let low = add_if(add_if(add_if(ones(), x, a), y, b), x & y, ab);
                    let high = add_if(add_if(add_if(c, x, ac), y, bc), x & y, abc);
                    ahead(o, 8 * (r + 1) + j);
                    o[8 * r + j] = add_if(low, z, high)
                }
            }
        }
        for y in 0..kids.len() {
            let (from, to) = p.split_at_mut(y + 1);
            for (f, t) in from[y].chunks_exact(w[y]).zip(to[0].chunks_exact_mut(w[y + 1])) {
                for (o, k) in &kids[y] {
                    let mut x = load(&f[k[0]]);
                    for c in &k[1..] {
                        x = x * load(&f[*c])
                    }
                    t[*o] = x
                }
            }
        }
    });
    drop(parts);
    v
}
/// A fold of two columns x and y by a challenge r: x + r (x + y), or, short, that value over 1 + r, which is
/// x + by y for by = r / (1 + r) and takes no product where y is a column of ones.
#[derive(Clone, Copy)]
pub(super) struct Fold {
    pub(super) by: E8,
    pub(super) short: bool,
}
/// The value of a column at one place. With a fold it comes from the two columns of src and takes the offset
/// of the first live one. dead holds the value of a column of ones before the fold, its product with by, and
/// its value after.
#[inline(always)]
pub(super) fn folded(b: &mut [E8], src: [Option<usize>; 2], dead: &[E8; 3], fold: Option<Fold>) -> E8 {
    // The same columns of the next place, which follows b.
    src.into_iter().flatten().for_each(|x| ahead(b, b.len() + x));
    let Some(to) = src[0].or(src[1]) else { return load(&dead[2]) };
    let x = load(if let Some(x) = src[0] { &b[x] } else { &dead[0] });
    let Some(Fold { by, short }) = fold else { return x };
    let y = if short && src[1].is_none() {
        x + load(&dead[1])
    } else {
        let y = load(if let Some(y) = src[1] { &b[y] } else { &dead[0] });
        lerp(x, add_if(y, if short { !0 } else { 0 }, x), by)
    };
    b[to] = y;
    y
}
/// One factor on a pair of columns: for each of the two, the columns that the last challenge folds into it.
pub(super) type Factor = [[Option<usize>; 2]; 2];
/// Adds the values of the product of L factors at one place; `dead[0]` is the first factor's, which holds eq.
/// Without a fold the first factor takes eq now. With ALONE, the second column of each factor is dead and has
/// its true value.
#[inline(always)]
pub(super) fn pair<const A: usize, const L: usize, const ALONE: bool>(
    x: &mut W4,
    b: &mut [E8],
    f: &[Factor],
    dead: [&[E8; 3]; 2],
    fold: Option<Fold>,
) {
    let mut v = [[ones(); 2]; A];
    for j in 0..if ALONE { 1 } else { 2 } {
        if let (None, Some(o)) = (fold, f[0][j][0]) {
            b[o] = load(&b[o]) * load(&dead[0][0])
        }
        for a in 0..L.min(A) {
            v[a][j] = folded(b, f[a][j], dead[a.min(1)], fold)
        }
    }
    if !ALONE {
        return eval::<A>(x, &v, L);
    }
    let (e, low) = (load(&dead[0][2]), v[0][0] * v[1][0]);
    let p = points(low, e, low + v[0][0] + e * v[1][0] + e);
    let (c, d) = (v[2 % A][0], v[3 % A][0]);
    let low = if L == 4 { c * d } else { c };
    let q = points(low, ones(), low + c + d + ones());
    for i in 0..4 {
        if i != 1 || L == 4 {
            x[i].add(p[i], q[i])
        }
    }
}
/// The rounds of one product layer. The first factor carries eq from the first round on, until the rounds
/// over the columns end. The stored values are the true ones over scale.
pub(super) fn layer_rounds<const A: usize>(
    tr: &mut impl Tr,
    claim: &mut E,
    pr: &mut Vec<E>,
    pc: &mut Vec<E>,
    l: &Terms,
    mut ly: Layer,
    todo: usize,
    (eq, pad): (&[E8], E),
) {
    assert_eq!(ly.at.len(), A << todo);
    let (pinv, w) = (inv_all(&pc[..todo]), ly.w);
    let mut at: Vec<Vec<Option<usize>>> = ly.at.chunks(1 << todo).map(|c| c.to_vec()).collect();
    let (mut last, mut scale, mut one) = (None::<E>, E::ONE, E::ONE);
    for i in (0..todo).rev() {
        let (h, wc) = (1 << i, eq_table(&pc[..i]));
        let src = |a: usize, c: usize| [at[a][c], last.and_then(|_| at[a][c + 2 * h])];
        // The factors of each pair of columns that are not all ones, the first factor among them.
        let factors = |c: usize| -> Vec<Factor> {
            let f = (0..A).map(|a| [src(a, c), src(a, c + h)]).enumerate();
            f.filter(|(a, f)| *a == 0 || *f != [[None; 2]; 2]).map(|x| x.1).collect()
        };
        let cols: Vec<(Vec<Factor>, E)> =
            (0..h).map(factors).zip(wc).filter(|x| x.0 != [[[None; 2]; 2]]).collect();
        let rest = pad + (E::ONE + pad) * (E::ONE + cols.iter().map(|x| x.1).sum::<E>());
        let lone =
            cols.iter().flat_map(|x| x.0.as_flattened()).filter(|s| s[0].is_some() && s[1].is_none()).count();
        let short = last.is_some_and(|r| r != E::ONE && lone > 2);
        let by = last.map_or(E::ZERO, |r| if short { r * (E::ONE + r).inv() } else { r });
        let after = if short { one + one * by } else { one };
        let (dead, fold) =
            ([one, one * by, after].map(E8::splat), last.map(|_| Fold { by: E8::splat(by), short }));
        if let (true, Some(r)) = (short, last) {
            scale *= E::ONE + r
        }
        let ch = (64 >> i).max(8);
        let t =
            ly.d.par_chunks_mut(w * ch)
                .zip(eq.par_chunks(ch))
                .map(|(d, eq)| {
                    let (mut acc, mut sums) = ([Sum::zero(); 4], vec![[Sum::zero(); 4]; cols.len()]);
                    for (b, e) in d.chunks_exact_mut(w).zip(eq) {
                        let e = if one == E::ONE { load(e) } else { load(e) * dead[0] };
                        let more = if short { e * E8::splat(by) } else { E8::zero() };
                        let dead = [&[e, more, e + more], &dead];
                        for ((f, _), x) in cols.iter().zip(&mut sums) {
                            let alone = A == 4 && after == E::ONE && f.iter().all(|f| f[1] == [None; 2]);
                            match (f.len(), alone) {
                                (1, _) => pair::<A, 1, false>(x, b, f, dead, fold),
                                (2, _) => pair::<A, 2, false>(x, b, f, dead, fold),
                                (3, false) => pair::<A, 3, false>(x, b, f, dead, fold),
                                (3, true) => pair::<A, 3, true>(x, b, f, dead, fold),
                                (_, false) => pair::<A, 4, false>(x, b, f, dead, fold),
                                (_, true) => pair::<A, 4, true>(x, b, f, dead, fold),
                            }
                        }
                    }
                    for ((f, wc), x) in cols.iter().zip(&sums) {
                        scale_into::<A>(&mut acc, x, E8::splat(*wc * scale.pow(f.len() as u64)))
                    }
                    hsum4(&acc)
                })
                .reduce(|| [E::ZERO; 4], add4);
        if last.is_some() {
            for a in at.iter_mut() {
                for c in 0..2 * h {
                    a[c] = a[c].or(a[c + 2 * h])
                }
            }
        }
        pc[i] = send_gruen::<A>(tr, claim, pinv[i], add4(t, [rest, E::ZERO, rest, rest]));
        (last, one) = (Some(pc[i]), after);
    }
    let (full, inv) = (l.place.len(), last.map(|_| Tensor::eq_inv(pr)));
    let end = last.map(|r| [scale + scale * r, scale * r].map(E8::splat));
    let (buf, mut e) = rayon::join(
        || {
            table(A * full, 32, |x| {
                let (a, k, i) = (x / full, x % full, l.place[x % full] as usize);
                if i >= l.busy || at[a][..at[a].len().min(2)].iter().all(|c| c.is_none()) {
                    return ones();
                }
                if let Some(&next) = l.place.get(k + 4) {
                    at[a].iter().take(2).flatten().for_each(|o| ahead(&ly.d, w * next as usize + o))
                }
                let dead = || if a == 0 { eq[i] * E8::splat(one) } else { E8::splat(one) };
                let get = |c: usize| at[a][c].map_or_else(dead, |o| load(&ly.d[w * i + o]));
                let (Some([x, y]), Some(t)) = (end, &inv) else { return get(0) };
                let v = (get(0).mul_wide(x) + get(1).mul_wide(y)).reduce();
                if a == 0 { v * t.at(k) } else { v }
            })
        },
        || eq_rows(pr),
    );
    let parts = crate::outer::arr::from_fn(|a| Shared(buf.ptr().wrapping_add(a * full)));
    // SAFETY: buf holds A full blocks, and pointer a starts its a-th part of full, so the parts are disjoint;
    // buf is owned here, and no reference into it is live during the call.
    let (pt, f) = unsafe { rows::<A>(tr, claim, &[parts], full, Some((pr, &mut e))) };
    *pr = pt;
    tr.send_e(&f[0]);
    let s = tr.chals(A / 2);
    *claim = mle_eval(&f[0], &s);
    pc.extend(s);
}
/// u^(2^k) `by[k]`: with `by[8 a + j + M t]` = `f[t]` for j < M, the terms of the leaves folded by f down to M
/// columns a byte. Before any fold the first two bytes' factors are one.
#[inline(always)]
pub(super) fn scaled<const M: usize>(u: E8, by: &[E]) -> [E8; 8 * BYTES] {
    let mut v = ladder(u);
    for k in if M == 8 { 16 } else { 0 }..KB {
        v[k] = v[k] * E8::splat(by[k])
    }
    v
}
/// start plus the terms of column j of byte a whose bits are set.
#[inline(always)]
pub(super) fn leaf<const M: usize>(mut start: E8, e: K8, v: &[E8; 8 * BYTES], a: usize, j: usize) -> E8 {
    for t in 0..8 / M {
        let k = 8 * a + j + M * t;
        start = add_if(start, mask(e, k), load(&v[k]))
    }
    start
}
/// A round of the lowest layer over the top bit of the M columns left of each byte; f folds the bits above.
pub(super) fn leaf_pass<const M: usize>(l: &Terms, eq: &[E8], wc: &[E], f: &[E]) -> T4 {
    let (ns, one) = (l.slots.len(), ones());
    let by =
        |s: usize, k: usize| if k < 16 { f[k % 8 / M] } else { f[k % 8 / M] * wc[s + SO * (k % (M / 2))] };
    let by: Vec<E> = l.slots.iter().flat_map(|s| (0..KB).map(move |k| by(*s, k))).collect();
    psum(l.busy_runs, 1, |a, b| {
        let mut acc = [Sum::zero(); 4];
        for q in a..b {
            let (mut sum, mut rest) = (vec![[Sum::zero(); 3]; l.runs[q].len()], E::ONE);
            for r in (0..ns).filter(|r| !is_zero(l.u[q * ns + r])) {
                let v = scaled::<M>(l.u[q * ns + r], &by[KB * r..]);
                // The products of the first two bytes' terms at the columns 0 and 4; those at j and j + 4 are
                // their powers.
                let mut cross = [one; 4];
                for j in 0..M / 2 {
                    let (k, w) = (j + M / 2, wc[l.slots[r] + SO * j]);
                    let wj = E8::splat(w);
                    rest += w;
                    if M == 8 && j == 0 {
                        cross = [v[0] * v[8], v[4] * v[12], v[0] * v[12], v[4] * v[8]]
                    } else if M == 8 {
                        cross = crate::outer::arr::map(cross, E8::sq)
                    }
                    for (i, s) in l.runs[q].clone().zip(&mut sum) {
                        let e = l.ex[i * ns + r];
                        let p = if M == 8 {
                            let m = [mask(e, j), mask(e, 8 + j), mask(e, k), mask(e, 8 + k)];
                            let lo = add_if(E8::zero(), m[0] & m[1], cross[0]);
                            let hi = add_if(E8::zero(), m[2] & m[3], cross[1]);
                            points(
                                add_if(add_if(lo + one, m[0], v[j]), m[1], v[8 + j]),
                                add_if(add_if(hi + one, m[2], v[k]), m[3], v[8 + k]),
                                add_if(add_if(lo + hi, m[0] & m[3], cross[2]), m[2] & m[1], cross[3]),
                            )
                        } else {
                            let (x0, x1) = (leaf::<M>(one, e, &v, 0, j), leaf::<M>(one, e, &v, 0, k));
                            let (y0, y1) = (leaf::<M>(one, e, &v, 1, j), leaf::<M>(one, e, &v, 1, k));
                            points(x0 * y0, x1 * y1, (x0 + x1) * (y0 + y1))
                        };
                        let (x, y) = (leaf::<M>(wj, e, &v, 2, j), leaf::<M>(wj, e, &v, 2, k));
                        let z = x + mulx(x + y);
                        s[0].add(p[0], x);
                        s[1].add(p[2], z);
                        s[2].add(p[3], z + x + y);
                    }
                }
            }
            for (i, s) in l.runs[q].clone().zip(&sum) {
                for (t, s) in [0, 2, 3].into_iter().zip(s) {
                    acc[t].add(s.reduce() + E8::splat(rest), eq[i])
                }
            }
        }
        hsum4(&acc)
    })
}
/// The layer of leaves: the three rounds over a byte's columns run on sums of terms, and the rest on stored
/// values.
pub(super) fn bottom(tr: &mut impl Tr, claim: &mut E, pr: &mut Vec<E>, pc: &mut Vec<E>, l: &Terms) {
    let ((eq, pad), pinv, ns) = (l.eq(pr, l.busy), inv_all(pc), l.slots.len());
    for i in (CLS..CLS + 3).rev() {
        let (wc, f) = (eq_table(&pc[..i]), eq_table(&pc[i + 1..]));
        let t = match i - CLS {
            2 => leaf_pass::<8>(l, &eq, &wc, &f),
            1 => leaf_pass::<4>(l, &eq, &wc, &f),
            _ => leaf_pass::<2>(l, &eq, &wc, &f),
        };
        pc[i] = send_gruen::<4>(tr, claim, pinv[i], add4(t, [pad, E::ZERO, pad, pad]));
    }
    let f = eq_table(&pc[CLS..]).repeat(BYTES);
    let live = |c: usize| c < BYTES * SO && l.slots.contains(&(c % SO));
    let mut ly = Layer::new(l.busy, (0..4 * SO).map(live).collect());
    l.by_run(&mut ly.d, ly.w).par_iter_mut().enumerate().for_each(|(q, d)| {
        for r in 0..ns {
            let v = scaled::<1>(l.u[q * ns + r], &f);
            for (i, o) in l.runs[q].clone().zip(d.chunks_exact_mut(BYTES * ns)) {
                for a in 0..BYTES {
                    ahead(o, BYTES * (r + 1) + a);
                    o[BYTES * r + a] = leaf::<1>(ones(), l.ex[i * ns + r], &v, a, 0)
                }
            }
        }
    });
    layer_rounds::<4>(tr, claim, pr, pc, l, ly, CLS, (&eq, pad));
}
