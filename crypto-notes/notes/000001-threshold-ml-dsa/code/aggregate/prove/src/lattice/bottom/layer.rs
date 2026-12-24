//! One layer of Bottom's step 4: the rounds on bits, then the folds of stored blocks, then the last nine
//! variables.

use super::*;

/// The offsets into the staged bytes of a side's terms, and for each of its eight weights the constant and
/// the matrices.
type Side = (Vec<usize>, Vec<(Mat, Vec<Mat>)>);
/// The fold of the low k bits of o from bits. A block is [half][side][row bits r, position bits c] of E8,
/// whose lanes are three bits of the nibble index. L carries w_h eq(row, r) and R carries eq(pos, c), so that
/// sums inside a block need no weights.
struct BitFold {
    /// The bits of o that the fold binds.
    k: usize,
    /// The values of across that a block reads.
    nq: usize,
    /// One entry for each side of each term.
    side: Vec<Side>,
}
impl BitFold {
    /// The fold of layer ly after the challenges r, with the row weights er and the position weights ec.
    fn new(ly: &Layer, r: &[E], er: &[E], ec: &[E]) -> BitFold {
        let mut e = eq_table(r);
        e.resize(e.len().max(8), E::ZERO);
        let e = e8s(&e);
        let forms: Vec<_> = ly.h.iter().flat_map(|(w, l, r)| [(*w, l, er), (E::ONE, r, ec)]).collect();
        let weight = |x: usize| {
            let (w, f, ws) = forms[x / 8];
            let s = ws[x % 8] * w;
            let of = |e: &E8| f.t.iter().map(|t| mats(e.mul(E8::splat(s * t.1)))).collect::<Vec<_>>();
            (crate::boolean::arr::map(E8::splat(s * f.c).0, transpose_bytes), e.iter().flat_map(of).collect())
        };
        let mut all = (0..8 * forms.len()).into_par_iter().map(weight).collect::<Vec<_>>().into_iter();
        let off = |f: &Form| (0..e.len()).flat_map(|q| f.t.iter().map(move |t| (q * 6 + t.0) * 64)).collect();
        let side = forms.iter().map(|f| (off(f.1), all.by_ref().take(8).collect())).collect();
        BitFold { k: r.len(), nq: e.len(), side }
    }
    /// The bytes that the matrices read for a block, nq values of across: those that t holds, or else made in
    /// y.
    ///
    /// # Safety
    /// blk < 2^(m - k). An absent block panics where t holds the bytes.
    unsafe fn stage<'a>(&self, t: &'a Tr, blk: usize, y: &'a mut [[V; 48]]) -> &'a [[V; 48]] {
        let (o, k) = (blk << self.k, self.k);
        if t.holds(k) {
            let at = (t.run[o >> t.lo] as usize) << t.lo | o & ((1 << t.lo) - 1);
            return &t.staged[at / 8..][..self.nq];
        }
        for (q, y) in y[..self.nq].iter_mut().enumerate() {
            let none = t.data.last().unwrap();
            // SAFETY: 8 q + u < 2^k where it is read, so the index is below 2^m.
            across(|u| if k >= 3 || u >> k == 0 { unsafe { t.get(o + 8 * q + u) } } else { none }, y)
        }
        &y[..self.nq]
    }
    /// Writes the entries with row bits r0 and r0 + 1 of the sides 2 h and 2 h + 1, for two blocks given as
    /// (staged bytes, place), which may be one.
    ///
    /// # Safety
    /// Each block's bytes are nq values of across, its place has room for 64 entries a side from there on,
    /// and r0 < 7. No other thread reads or writes entries(r0, h) of either place during the call.
    unsafe fn rows(&self, blocks: [(*const [V; 48], *mut E8); 2], r0: usize, h: usize) {
        /// Four entries under one list of matrices, so that a matrix is read once for four products.
        ///
        /// # Safety
        /// w.1 holds a matrix for each offset, each y can be read at each offset, and each out can be written
        /// and is touched by no other thread.
        #[inline(always)]
        unsafe fn four(
            off: &[usize],
            w: &(Mat, Vec<Mat>),
            y: [*const u64; 4],
            out: [*mut E8; 4],
            next: *const u64,
        ) {
            // SAFETY: as the caller promises.
            unsafe {
                let (mut a, m) = ([w.0; 4], w.1.as_ptr());
                let x = |k: usize| {
                    let o = *off.get_unchecked(k);
                    _mm_prefetch::<_MM_HINT_T0>(next.wrapping_add(o) as *const i8);
                    crate::boolean::arr::map(y, |y| splat(*y.add(o)))
                };
                let mut k = off.len() & 1;
                if k == 1 {
                    let x = x(0);
                    for l in 0..ED {
                        for g in 0..4 {
                            a[g][l] = xor(a[g][l], _mm512_gf2p8affine_epi64_epi8::<0>(x[g], (*m)[l]))
                        }
                    }
                }
                while k < off.len() {
                    let (x, z) = (x(k), x(k + 1));
                    for l in 0..ED {
                        let (p, q) = ((*m.add(k))[l], (*m.add(k + 1))[l]);
                        for g in 0..4 {
                            a[g][l] = xor3(
                                a[g][l],
                                _mm512_gf2p8affine_epi64_epi8::<0>(x[g], p),
                                _mm512_gf2p8affine_epi64_epi8::<0>(z[g], q),
                            )
                        }
                    }
                    k += 2
                }
                for g in 0..4 {
                    *out[g] = E8(crate::boolean::arr::map(a[g], transpose_bytes))
                }
            }
        }
        for (s, (off, ws)) in self.side.iter().enumerate().skip(2 * h).take(2) {
            for j in 0..8 {
                // A left side's matrices go by the row and a right side's by the position.
                let (w, at): (usize, [(usize, usize); 4]) = if s & 1 == 0 {
                    (
                        r0 + j / 4,
                        crate::boolean::arr::from_fn(|g| (g / 2, 8 * (r0 + j / 4) + 2 * (j % 4) + g % 2)),
                    )
                } else {
                    (j, crate::boolean::arr::from_fn(|g| (g / 2, 8 * (r0 + g % 2) + j)))
                };
                // The next call for these blocks reads the next two rows. After the last rows the guess is
                // the blocks four on, which come next where staged holds them.
                let next = if r0 < 6 { 8 * r0 + 16 } else { 4 * self.nq * 384 } + 8 * (j % 2);
                let next = (blocks[j / 2 % 2].0 as *const u64).wrapping_add(next);
                // SAFETY: an entry's index is below 64, an offset plus 64 words lies inside the staged bytes,
                // and new gives each weight one matrix an offset. A prefetch does not fault.
                unsafe {
                    let y = crate::boolean::arr::map(at, |(b, x)| (blocks[b].0 as *const u64).add(x));
                    four(
                        off,
                        &ws[w],
                        y,
                        crate::boolean::arr::map(at, |(b, x)| blocks[b].1.add(64 * s + x)),
                        next,
                    )
                }
            }
        }
    }
}
/// The entries of a block that step (r0, h) writes and then reads: rows r0 and r0 + 1 of the sides 2 h and 2
/// h + 1. The steps with even r0 share no entry, so that tasks may work on one block.
fn entries(r0: usize, h: usize) -> impl Iterator<Item = usize> {
    (2 * h..2 * h + 2).flat_map(move |s| 64 * s + 8 * r0..64 * s + 8 * r0 + 16)
}
/// Writes entries(r0, h) of the block at o as the fold of the blocks s: of two by co[1] if one variable is
/// bound, else of four by co.
///
/// # Safety
/// Each pointer has a block behind it that holds those entries, o's is none of the others, and no other
/// thread reads or writes those entries of o during the call.
#[inline(always)]
unsafe fn fold_step(s: [*const E8; 4], o: *mut E8, one: bool, co: &[E8; 3], r0: usize, h: usize) {
    for x in entries(r0, h) {
        // SAFETY: x is one of the entries that the caller vouches for.
        unsafe {
            let a0 = *s[0].add(x);
            *o.add(x) = if one {
                a0.add(a0.add(*s[1].add(x)).mul(co[1]))
            } else {
                fold4(&[a0, *s[1].add(x), *s[2].add(x), *s[3].add(x)], co)
            }
        }
    }
}
/// Adds to acc the products of the sides at entries at..at + 16 of the grid point whose Boolean points s
/// lists, summed over them.
///
/// # Safety
/// Each b[s[i]] has a block behind it that holds those entries.
#[inline(always)]
unsafe fn prods<const N: usize>(acc: &mut Acc8, b: &[*const E8; 4], s: &[usize], at: usize) {
    // SAFETY: as the caller promises.
    unsafe {
        let p: [*const E8; N] = crate::boolean::arr::from_fn(|i| b[s[i]].add(at));
        let mut a = *acc;
        let f = |i: usize| match N {
            1 => *p[0].add(i),
            2 => (*p[0].add(i)).add(*p[1 % N].add(i)),
            _ => e8x(*p[0].add(i), *p[1 % N].add(i), *p[2 % N].add(i)).add(*p[3 % N].add(i)),
        };
        for i in (0..16).step_by(2) {
            prod2(&mut a, f(i), f(64 + i), f(i + 1), f(65 + i));
        }
        *acc = a;
    }
}
/// Proves claim = sum_x eq(p, x) sum_h w_h L_h R_h: k1 variables on bits, then two a pass, where the first
/// skip passes store nothing. It returns the new point and the values (L_h, R_h).
pub(super) fn prove_layer(
    tr: &mut Prover,
    t: &Tr,
    d: &Dims,
    ly: &Layer,
    p: &[E],
    mut claim: E,
    k1: usize,
    mut skip: usize,
) -> (Vec<E>, Vec<E>) {
    let (m, bs) = (d.m, 128 * ly.h.len());
    let mut r = vec![];
    let (el, ec, er) =
        (E8::from_slice(&eq_table(&p[m..m + 3])), eq_table(&p[m + 3..m + 6]), eq_table(&p[m + 6..]));
    // The grids for each value of the next pass's variables give these rounds, and then that pass's Boolean
    // points.
    let k2 = 2.min(m - k1);
    let firsts = |k: usize| t.firsts(k, eq_wide(&p[k..m]));
    let groups = firsts(k1 + k2);
    let (grids, ec2, rest) = (
        if ly.planes == 6 { bit_grid::<9> } else { bit_grid::<27> }(t, ly, p, k1, k2, &groups),
        eq_table(&p[k1..k1 + k2]),
        ly.kappa(),
    );
    let mut g: Vec<E> =
        (0..grids[0].len()).map(|u| grids.iter().zip(&ec2).map(|(g, e)| *e * g[u]).sum()).collect();
    (0..1 << k1).for_each(|u| g[ternary(u)] += rest);
    all_ones(&mut g, &p[..k1], claim);
    grid_rounds(tr, g, &p[..k1], &mut claim, &mut r);
    let known: Vec<E> =
        grids.into_par_iter().map(|g| r.iter().fold(g, |g, r| bind(&g, *r))[0] + rest).collect();
    let (mut known, mut groups) = (Some(known), Some(groups));
    let absent: Vec<E8> =
        ly.h.iter()
            .flat_map(|(w, l, r)| {
                let (er, ec) = (&er, &ec);
                (0..128).map(move |x| E8::splat(if x < 64 { *w * l.c * er[x / 8] } else { r.c * ec[x % 8] }))
            })
            .collect();
    // The stored blocks, their places, and the variables bound since.
    let mut prev: Option<(Scratch<E8>, Vec<u32>, usize)> = None;
    let last = loop {
        let k = r.len();
        let k2 = 2.min(m - k);
        let (gs, eo) = groups.take().unwrap_or_else(|| firsts(k + k2));
        // The blocks of a group that is first among its copies take places in order, and its copies read the
        // same places.
        let (mut at, mut nb) = (vec![ABSENT; 1 << (m - k)], 0);
        for x in t.ids(k).into_iter().map(|x| x as usize) {
            let y = t.first(k + k2, x >> k2) << k2 | x & ((1 << k2) - 1);
            at[x] = if y == x { nb as u32 } else { at[y] };
            nb += (y == x) as usize
        }
        let keep = skip == 0 || k2 == 0;
        skip = skip.saturating_sub(1);
        let bf = prev.is_none().then(|| BitFold::new(ly, &r, &er, &ec));
        let ny = bf.as_ref().map_or(1, |b| b.nq);
        let mut cur = Scratch::<E8>::new(if keep { nb * bs } else { 0 });
        let cp = SyncPtr(cur.as_mut_ptr());
        let cubes: Vec<_> = (0..3usize.pow(k2 as u32)).map(|u| cube(u, k2)).collect();
        let ones = ternary((1 << k2) - 1);
        let co = if k >= 2 { coef(&r) } else { [E8::splat(*r.last().unwrap_or(&E::ZERO)); 3] };
        let ab: &[E8] = &absent;
        let steps = bs / 32;
        let made = bf.as_ref().is_some_and(|f| !t.holds(f.k));
        // A group is worked in steps of two rows of two sides, and few groups are cut into one task a step,
        // unless each task would have to stage the group's bytes.
        let cut = if gs.len() < 2 * pool::threads() && !made { steps } else { 1 };
        // Where a block that is not kept starts in a task's scratch, so that all steps reuse the same cache
        // lines.
        let unkept = |u: usize, r0: usize, h: usize| u * (bs + 4) + bs + 48 - 8 * r0 - 128 * h;
        // SAFETY: only a group that is first among its copies has a task, and it owns its places in cur,
        // which holds nb blocks. The tasks of a cut group take distinct steps with even r0, and a step writes
        // and reads entries(r0, h) alone. A block in the scratch has room for bs entries, as asserted, and
        // the other blocks are only read.
        let tot = par_sum(gs.len() * cut, gs.len() / (4 * pool::threads()), |rg| unsafe {
            let (mut y, sc, mut tot) = (
                Scratch::<[V; 48]>::new(4 * ny),
                Scratch::<E8>::new(if keep { 0 } else { unkept(3, 0, 0) + bs }),
                [E::ZERO; 9],
            );
            // One pointer for the task, from Buf::ptr: b holds pointers into sc for earlier u of the same
            // step, which a pointer taken through DerefMut at each u would invalidate.
            let sp = sc.ptr();
            for task in rg {
                let (mut b, g) = ([ab.as_ptr(); 4], gs[task / cut] as usize);
                let mut acc = [Acc8::new(); 9];
                let here = |u: &usize| at[(g << k2) + u] != ABSENT;
                let mut ys = [core::ptr::null(); 4];
                if let Some(f) = &bf {
                    for (u, y) in y.chunks_mut(ny).enumerate().take(1 << k2).filter(|x| here(&x.0)) {
                        ys[u] = f.stage(t, (g << k2) + u, y).as_ptr()
                    }
                }
                for step in task % cut * steps / cut..(task % cut + 1) * steps / cut {
                    let (r0, h) = (step % 4 * 2, step / 4);
                    // Blocks are folded from bits two at a time.
                    let mut waits = None;
                    for u in (0..1 << k2).filter(here) {
                        let i = (g << k2) + u;
                        let o = if keep {
                            cp.get().add(at[i] as usize * bs)
                        } else {
                            assert!(unkept(u, r0, h) + bs <= sc.len(), "a block inside the scratch");
                            sp.add(unkept(u, r0, h))
                        };
                        b[u] = o;
                        if let Some(f) = &bf {
                            match waits.take() {
                                Some(x) => f.rows([x, (ys[u], o)], r0, h),
                                None => waits = Some((ys[u], o)),
                            }
                        } else {
                            let (pv, n, kp) = prev.as_ref().unwrap();
                            let s: [*const E8; 4] =
                                crate::boolean::arr::from_fn(|v| match (i << kp) + v % (1 << kp) {
                                    j if n[j] != ABSENT => pv.as_ptr().add(n[j] as usize * bs),
                                    _ => ab.as_ptr(),
                                });
                            fold_step(s, o, *kp == 1, &co, r0, h)
                        }
                    }
                    if let (Some(f), Some(x)) = (&bf, waits) {
                        f.rows([x; 2], r0, h)
                    }
                    for (u, s) in cubes.iter().enumerate() {
                        if u != ones && (s.len() > 1 || known.is_none()) {
                            let x = 128 * h + 8 * r0;
                            match s.len() {
                                1 => prods::<1>(&mut acc[u], &b, s, x),
                                2 => prods::<2>(&mut acc[u], &b, s, x),
                                _ => prods::<4>(&mut acc[u], &b, s, x),
                            }
                        }
                    }
                }
                for (t, a) in tot.iter_mut().zip(&acc[..cubes.len()]) {
                    *t += a.reduce().mul(el).hsum() * eo[g];
                }
            }
            tot
        });
        if k2 == 0 {
            break cur;
        }
        let mut g: Vec<E> = tot[..cubes.len()].to_vec();
        let rest = ly.kappa() * (E::ONE + gs.iter().map(|g| eo[*g as usize]).sum());
        for u in 0..1 << k2 {
            g[ternary(u)] = known.as_ref().map_or(g[ternary(u)] + rest, |v| v[u])
        }
        known = None;
        all_ones(&mut g, &p[k..k + k2], claim);
        grid_rounds(tr, g, &p[k..k + k2], &mut claim, &mut r);
        prev = keep.then_some((cur, at, k2))
    };
    // The last nine variables, with the carried weights removed: six with the rows in the lanes, then the
    // rows in scalars.
    let mut inv: Vec<E> =
        ly.h.iter().flat_map(|h| er.iter().map(move |e| *e * h.0).chain(ec.iter().copied())).collect();
    batch_inv(&mut inv);
    let turn = |(s, b): (usize, &[E8])| -> Vec<E8> {
        let inv = &inv[8 * s..][..8];
        let of = |c: usize| {
            let limb = |l: usize| transpose8x8_q(crate::boolean::arr::from_fn(|r| b[8 * r + c].0[l]));
            let (t, w): ([_; ED], _) = (crate::boolean::arr::from_fn(limb), E8::splat(inv[c]));
            let w = if s & 1 == 0 { E8::from_slice(inv) } else { w };
            (0..8).map(move |n| E8(crate::boolean::arr::from_fn(|l| t[l][n])).mul(w))
        };
        (0..8).flat_map(of).collect()
    };
    let mut v: Vec<Vec<E8>> = last.chunks(64).enumerate().map(turn).collect();
    let er = E8::from_slice(&er);
    for j in m..m + 6 {
        let (e, mut acc) = (eq_table(&p[j + 1..m + 6]), [Acc8::new(); 3]);
        for (w, v) in ly.h.iter().zip(v.chunks(2)) {
            for (e, (a, b)) in e.iter().zip(v[0].chunks(2).zip(v[1].chunks(2))) {
                let e = E8::splat(*e * w.0);
                let (a0, a1) = (a[0].mul(e), a[1].mul(e));
                acc[0].add_prod(a0, b[0]);
                acc[1].add_prod(a1, b[1]);
                acc[2].add_prod(a0.add(a1), b[0].add(b[1]))
            }
        }
        let g = acc.iter().map(|a| a.reduce().mul(er).hsum()).collect();
        grid_rounds(tr, g, &p[j..j + 1], &mut claim, &mut r);
        let c = E8::splat(r[j]);
        for a in v.iter_mut() {
            *a = a.chunks(2).map(|x| x[0].add(x[0].add(x[1]).mul(c))).collect();
        }
    }
    let mut v: Vec<Vec<E>> = v.iter().map(|a| a[0].to_array().to_vec()).collect();
    for j in m + 6..m + 9 {
        let (e, mut g) = (eq_table(&p[j + 1..]), vec![E::ZERO; 3]);
        for (w, v) in ly.h.iter().zip(v.chunks(2)) {
            for (e, (a, b)) in e.iter().zip(v[0].chunks(2).zip(v[1].chunks(2))) {
                for (g, x) in g.iter_mut().zip([a[0] * b[0], a[1] * b[1], (a[0] + a[1]) * (b[0] + b[1])]) {
                    *g += w.0 * *e * x
                }
            }
        }
        grid_rounds(tr, g, &p[j..j + 1], &mut claim, &mut r);
        let c = r[j];
        for a in v.iter_mut() {
            *a = a.chunks(2).map(|x| x[0] + c * (x[0] + x[1])).collect();
        }
    }
    (r, v.iter().map(|a| a[0]).collect())
}
