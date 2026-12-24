//! The prover's side of the linear check of the Boolean half (specs/aggregate-inner-proof.md, section 8). It
//! proves the linear check on the slot oracle `O1` and then, when asked, the closing rounds. The verifier's
//! items come from `circuits::boolean::linear_check` and are re-exported, so one path reaches both.
pub use circuits::boolean::linear_check::*;

use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::keccak::{self};
use crate::boolean::simd::*;
use crate::boolean::transcript::*;

use rayon::prelude::*;

/// Flattens blocks of eight elements into a plain list of elements.
fn to_aos(t: &[E8]) -> Vec<E> {
    t.iter().flat_map(|x| x.to_array()).collect()
}
/// The line through `a` at 0 and `b` at 1, evaluated at `r`.
#[inline(always)]
fn lerp(a: E8, b: E8, r: E8) -> E8 {
    a.add(a.add(b).mul(r))
}
/// The sparse part of the weights: sorted word keys, with the weight word at each key.
/// Its words come from expression terms and from links that do not factor over steps.
struct Sparse {
    keys: Vec<usize>,
    data: Buf<Word>,
}
/// Builds the sparse part from the circuit's expression terms and the given links.
fn build_sparse(
    c: &Circuit,
    plan: &Plan,
    sd: &[Side; 2],
    lag: &[E; 64],
    v: &[Vec<Word>],
    links: &[(usize, &[E], E)],
) -> Sparse {
    let lag8 = word_soa(lag);
    let v: Vec<&Word> = v.iter().flat_map(|x| x.iter().chain([&lag8])).collect();
    let src: Vec<Twice> = v.iter().map(|w| Twice::from_word(w)).collect();
    let mut wt: Vec<E> = Vec::new();
    for k in 0..2 {
        for row in plan.r#gen[k].chunk_by(|a, b| a.0 == b.0) {
            let r = sd[k].row(row[0].0 as usize);
            wt.extend(row.iter().map(|e| r * sd[k].r#gen[e.1 as usize]));
        }
    }
    for s in sd {
        wt.extend(c.units.iter().map(|u| s.eq_t[u.t0]));
    }
    let np = plan.pats.len();
    let mut sp = vec![E::ZERO; 2 * np];
    for k in 0..2 {
        for (i, p) in plan.pats.iter().enumerate().skip(k * plan.n_lag.0) {
            if p.spread {
                sp[k * np + i] = Subset(v[26 * k + p.src as usize]).get(p.mask)
            }
        }
    }
    // The nonzero words of the links, merged by key with the words that carry terms.
    let mut lw: Vec<(usize, &[E], E)> = links
        .iter()
        .flat_map(|(base, m, w)| {
            m.par_chunks(64)
                .enumerate()
                .with_min_len(256)
                .filter(|x| x.1.iter().any(|e| !e.is_zero()))
                .map(move |(j, x)| (base + j, x, *w))
                .collect::<Vec<_>>()
        })
        .collect();
    lw.sort_by_key(|x| x.0);
    let (mut ti, mut li) =
        (plan.by_word.chunk_by(|a, b| a.0 == b.0).peekable(), lw.chunk_by(|a, b| a.0 == b.0).peekable());
    let mut groups = vec![];
    loop {
        let (a, b) =
            (ti.peek().map_or(usize::MAX, |x| x[0].0 as usize), li.peek().map_or(usize::MAX, |x| x[0].0));
        let j = a.min(b);
        if j == usize::MAX {
            break;
        }
        groups.push((
            j,
            if a == j { ti.next().unwrap() } else { &[][..] },
            if b == j { li.next().unwrap() } else { &[][..] },
        ));
    }
    let mut data: Buf<Word> = Buf::pooled(groups.len());
    data.par_iter_mut().zip(&groups).with_min_len(16).for_each(|(out, (_, ts, ls))| {
        let mut acc = [Acc8::new(); 8];
        let mut hit = 0u8;
        for t in ts.chunk_by(|a, b| (a.1, a.2) == (b.1, b.2)) {
            let (k, w) = (t[0].1 as usize, E8::splat(t.iter().map(|x| wt[x.3 as usize]).sum()));
            let ps = &plan.combos[t[0].2 as usize];
            let mut x = [E8::zero(); 8];
            let mut on = 0u8;
            for i in ps {
                let p = &plan.pats[*i as usize];
                if p.spread {
                    let (g, e) = (p.k as usize >> 3, E8::splat(sp[k * np + *i as usize]));
                    on |= 1 << g;
                    for l in 0..ED {
                        x[g].0[l] = _mm512_mask_xor_epi64(x[g].0[l], 1 << (p.k & 7), x[g].0[l], e.0[l])
                    }
                } else {
                    let s = &src[26 * k + p.src as usize];
                    for g in 0..8 {
                        let kk = (p.mask >> (8 * g)) as u8;
                        if kk != 0 {
                            on |= 1 << g;
                            x[g] = x[g].add(s.masked(8 * g + p.k as usize, kk))
                        }
                    }
                }
            }
            hit |= on;
            while on != 0 {
                let g = on.trailing_zeros() as usize;
                on &= on - 1;
                acc[g].add_prod(x[g], w);
            }
        }
        for (_, m, w) in *ls {
            let k = E8::splat(*w);
            hit = !0;
            for g in 0..8 {
                acc[g].add_prod(load_aos(&m[8 * g..8 * g + 8]), k);
            }
        }
        for g in 0..8 {
            out[g] = if hit >> g & 1 != 0 { acc[g].reduce() } else { E8::zero() };
        }
    });
    Sparse { keys: groups.iter().map(|g| g.0).collect(), data }
}
impl Sparse {
    /// Groups the keys into pairs that differ in the lowest variable, as (first entry, count of entries).
    fn pairs(&self) -> Vec<(usize, usize)> {
        let mut at = 0;
        self.keys
            .chunk_by(|a, b| a >> 1 == b >> 1)
            .map(|g| {
                at += g.len();
                (at - g.len(), g.len())
            })
            .collect()
    }
    /// The round's coefficients of degree 0 and 2 for the sparse weights against the table `z`.
    fn round(&self, pairs: &[(usize, usize)], z: &ZTab) -> (E, E) {
        pairs
            .par_chunks(48)
            .enumerate()
            .map(|(c, ch)| {
                let (mut a, mut b) = (Dot::new(), Dot::new());
                for (x, &(i, n)) in ch.iter().enumerate() {
                    let m = &self.data[i];
                    let key = self.keys[i];
                    for g in 0..8 {
                        let (z0, z1) = z.pair(48 * c + x, i, n, key, g);
                        if key & 1 == 0 {
                            a.add(&kara(m[g]), &kara(z0));
                        }
                        b.add(
                            &kara(if n == 2 { m[g].add(self.data[i + 1][g]) } else { m[g] }),
                            &kara(z0.add(z1)),
                        );
                    }
                }
                (a.sum(), b.sum())
            })
            .reduce(|| (E::ZERO, E::ZERO), |x, y| (x.0 + y.0, x.1 + y.1))
    }
    /// Binds the lowest variable to `r` and halves the keys.
    fn fold(&self, pairs: &[(usize, usize)], r: E) -> Sparse {
        let (r1, r0) = (E8::splat(r), E8::splat(r + E::ONE));
        let mut data: Buf<Word> = Buf::pooled(pairs.len());
        data.par_iter_mut().zip(pairs).with_min_len(48).for_each(|(o, &(i, n))| {
            let m = &self.data[i];
            for g in 0..8 {
                o[g] = if n == 2 {
                    lerp(m[g], self.data[i + 1][g], r1)
                } else {
                    m[g].mul(if self.keys[i] & 1 == 1 { r1 } else { r0 })
                };
            }
        });
        Sparse { keys: pairs.iter().map(|p| self.keys[p.0] >> 1).collect(), data }
    }
}
/// The table of words while the step variables are bound.
/// It keeps only the words that the sparse part reads: `at` follows the sparse keys.
/// For each pair with one key, `sib` holds the other word, contracted from the base table before the round.
struct ZTab<'a> {
    /// The base table, one word of 64 elements after another.
    aos: std::borrow::Cow<'a, [E]>,
    /// Step variables bound in the base table.
    base: usize,
    /// Challenges bound since the base table was taken.
    r: Vec<E>,
    /// Whether each run of `2^ul` words, a lane or a block of a lane, is used; `fresh` gives zero for others.
    used: Vec<bool>,
    /// Step variables under each entry of `used`, counted in the first base table.
    ul: usize,
    at: Buf<Word>,
    sib: Buf<Word>,
    /// The count of step variables in all.
    tl: usize,
}
impl<'a> ZTab<'a> {
    fn new(aos: &'a [E], used: Vec<bool>, ul: usize, tl: usize) -> ZTab<'a> {
        ZTab { aos: aos.into(), base: 0, r: vec![], used, ul, at: Buf::pooled(1), sib: Buf::pooled(1), tl }
    }
    /// Block `g` of word `j` of the base table.
    #[inline(always)]
    fn raw(&self, j: usize, g: usize) -> E8 {
        load_aos(&self.aos[64 * j + 8 * g..64 * j + 8 * g + 8])
    }
    /// The `eq` weights of the challenges in `r`, in the form that `fresh` takes.
    fn weights(&self) -> Vec<[V; KARA]> {
        eq_table(&self.r).iter().map(|e| kara(E8::splat(*e))).collect()
    }
    /// Word `key` of the present level, contracted from the base table with the weights `w`.
    /// It is zero if its entry of `used` is false.
    #[inline(always)]
    fn fresh(&self, key: usize, w: &[[V; KARA]]) -> Word {
        if !self.used[key >> (self.ul - self.base - self.r.len())] {
            return [E8::zero(); 8];
        }
        let (j0, mut acc) = (key << self.r.len(), [Acc8::new(); 8]);
        const LINES: usize = 8 * ED;
        for (c, ws) in w.chunks(4).enumerate() {
            let j = j0 + 4 * c;
            let next = self.aos.as_ptr().wrapping_add(64 * (j + 4)) as *const i8;
            for g in 0..8 {
                let mut a = acc[g].0;
                for p in 0..LINES / 2 {
                    _mm_prefetch::<_MM_HINT_T0>(next.wrapping_add(64 * (g * LINES / 2 + p)))
                }
                for (x, w) in ws.iter().enumerate() {
                    let z = kara(self.raw(j + x, g));
                    for i in 0..KARA {
                        a[2 * i] = xor(a[2 * i], _mm512_clmulepi64_epi128::<0x00>(z[i], w[i]));
                        a[2 * i + 1] = xor(a[2 * i + 1], _mm512_clmulepi64_epi128::<0x11>(z[i], w[i]));
                    }
                }
                acc[g].0 = a;
            }
        }
        crate::boolean::arr::from_fn(|g| acc[g].reduce())
    }
    /// Contracts the other word of each pair with one key, before a round.
    fn prepare(&mut self, keys: &[usize], pairs: &[(usize, usize)]) {
        if self.r.is_empty() {
            return;
        }
        let w = self.weights();
        let mut sib = Buf::<Word>::pooled(pairs.len().max(1));
        sib.par_iter_mut().zip(pairs).with_min_len(8).for_each(|(o, &(i, n))| {
            if n == 1 {
                *o = self.fresh(keys[i] ^ 1, &w)
            }
        });
        self.sib = sib;
    }
    /// Block `g` of the two words of pair `x`, whose first entry `i` has key `key`, with `n` entries.
    #[inline(always)]
    fn pair(&self, x: usize, i: usize, n: usize, key: usize, g: usize) -> (E8, E8) {
        if self.r.is_empty() {
            (self.raw(key & !1, g), self.raw(key | 1, g))
        } else if n == 2 {
            (self.at[i][g], self.at[i + 1][g])
        } else if key & 1 == 0 {
            (self.at[i][g], self.sib[x][g])
        } else {
            (self.sib[x][g], self.at[i][g])
        }
    }
    /// Binds the lowest variable to `r` at the words that the sparse part reads.
    fn fold(&mut self, keys: &[usize], pairs: &[(usize, usize)], r: E) {
        let r8 = E8::splat(r);
        let mut at = Buf::<Word>::pooled(pairs.len().max(1));
        at.par_iter_mut().zip(pairs).enumerate().with_min_len(48).for_each(|(x, (o, &(i, n)))| {
            for g in 0..8 {
                let (a, b) = self.pair(x, i, n, keys[i], g);
                o[g] = lerp(a, b, r8)
            }
        });
        self.at = at;
        self.r.push(r);
    }
    /// Every word of the present level; `keys` are the sparse keys of that level.
    fn snapshot(&self, keys: &[usize]) -> Vec<E8> {
        self.snapshot_with(keys, &[])
    }
    /// As `snapshot`, but takes a word from `known` where one is given, in place of contracting it.
    fn snapshot_with(&self, keys: &[usize], known: &[Option<Word>]) -> Vec<E8> {
        let w = self.weights();
        (0..32usize << self.left())
            .into_par_iter()
            .with_min_len(2)
            .flat_map_iter(|j| match keys.binary_search(&j) {
                Ok(i) if !self.r.is_empty() => self.at[i],
                _ => known.get(j).copied().flatten().unwrap_or_else(|| self.fresh(j, &w)),
            })
            .collect()
    }
    /// The count of step variables not yet bound.
    fn left(&self) -> usize {
        self.tl - self.base - self.r.len()
    }
    /// Takes `t`, a snapshot of the present level, as the new base table.
    fn rebase(&mut self, t: Vec<E>) {
        self.base += self.r.len();
        self.r.clear();
        self.aos = t.into();
    }
}
/// A term of the weights: `f` over steps from step `from` on, times the words `w` over lanes from `lane` on.
/// `z` holds the table summed against `w` at each step.
struct Dense {
    lane: usize,
    w: Vec<Word>,
    from: usize,
    f: Vec<E>,
    z: Vec<E>,
}
/// The weights and the table while the step variables are bound.
struct Part<'a> {
    sparse: Sparse,
    zt: ZTab<'a>,
    dense: Vec<Dense>,
    pairs: Vec<(usize, usize)>,
}
fn add(a: (E, E), b: (E, E)) -> (E, E) {
    (a.0 + b.0, a.1 + b.1)
}
impl Part<'_> {
    /// The round's coefficients of degree 0 and 2, over the sparse part and the dense terms.
    fn round(&mut self) -> (E, E) {
        let Part { sparse, zt, dense, pairs } = self;
        *pairs = sparse.pairs();
        let words = || {
            zt.prepare(&sparse.keys, pairs);
            sparse.round(pairs, zt)
        };
        let (a, b) = rayon::join(words, || {
            dense.par_iter().map(|d| small_round(&d.f, &d.z)).reduce(|| (E::ZERO, E::ZERO), add)
        });
        add(a, b)
    }
    /// Binds the lowest step variable to `r` in every part.
    fn fold(&mut self, r: E) {
        let Part { sparse, zt, dense, pairs } = self;
        let one = |d: &mut Dense| {
            small_fold(&mut d.f, r);
            small_fold(&mut d.z, r);
            d.from >>= 1
        };
        let words = || rayon::join(|| sparse.fold(pairs, r), || zt.fold(&sparse.keys, pairs, r)).0;
        *sparse = rayon::join(words, || dense.par_iter_mut().for_each(one)).0
    }
    /// The weight of every word of the present level.
    fn weights(&self) -> Vec<Word> {
        let left = self.zt.left();
        let one = |j: usize| {
            let mut acc = [Acc8::new(); 8];
            for d in &self.dense {
                let (l, t) = ((j >> left).wrapping_sub(d.lane), (j & ((1 << left) - 1)).wrapping_sub(d.from));
                if let (Some(w), Some(f)) = (d.w.get(l), d.f.get(t)) {
                    acc.iter_mut().zip(w).for_each(|(a, w)| a.add_prod(*w, E8::splat(*f)))
                }
            }
            let own = self.sparse.keys.binary_search(&j).map_or([E8::zero(); 8], |i| self.sparse.data[i]);
            crate::boolean::arr::from_fn(|g| own[g].add(acc[g].reduce()))
        };
        (0..32usize << left).into_par_iter().map(one).collect()
    }
    /// The weights and the table at the present level, as a `Pair`.
    /// `known` gives words that the base table does not hold.
    fn pair(&self, known: impl FnOnce() -> Vec<Option<Word>> + Send) -> Pair {
        let (z, m) = rayon::join(
            || self.zt.snapshot_with(&self.sparse.keys, &known()),
            || self.weights().into_flattened(),
        );
        Pair { m, z }
    }
}
/// The step factors of the units' three dense terms: round inputs on side 0, outputs on side 0, inputs on
/// side 1.
fn unit_steps(c: &Circuit, sd: &[Side; 2]) -> [Vec<E>; 3] {
    let mut f = [(); 3].map(|_| vec![E::ZERO; 1 << c.tl]);
    for u in &c.units {
        for t in u.t0..u.t0 + u.rc.len() {
            f[1][t] = sd[0].eq_t[t];
            if t > u.t0 {
                f[0][t - 1] = sd[0].eq_t[t];
                f[2][t - 1] = sd[1].eq_t[t];
            }
        }
    }
    f
}
/// The dense term of the sample of the slot oracle `O1`, scaled by `by`, with its sums left empty.
fn sample_term(o: &Ood, tl: usize, by: E) -> Dense {
    let xs = word_soa(&(0..64).map(|s| E::from(K(1 << s))).collect::<Vec<_>>());
    let w = eq_table(&o.p_j[tl..]).iter().map(|l| xs.map(|x| x.mul(E8::splat(*l)))).collect();
    Dense { lane: 0, w, from: 0, f: eq_table_scaled(&o.p_j[..tl], by), z: vec![] }
}
/// Writes the round messages and collects the challenges.
struct Rounds<'a> {
    tr: &'a mut Prover,
    /// The constants' part of the summand at the point whose unbound coordinates are zero.
    konst: E,
    /// The factor of `konst` from the challenges so far.
    e0: E,
    /// The challenges drawn so far, lowest variable first.
    point: Vec<E>,
}
impl Rounds<'_> {
    /// Writes the coefficients of degree 0 and 2, with the constants' part added to the first, and draws the
    /// challenge.
    fn send(&mut self, (h0, h2): (E, E)) -> E {
        self.tr.write(h0 + self.e0 * self.konst);
        self.tr.write(h2);
        let r = self.tr.challenge();
        self.point.push(r);
        self.e0 *= E::ONE + r;
        r
    }
}
mod wide;
/// A dense pair of weights `m` and table `z`, in blocks of eight elements.
struct Pair {
    m: Vec<E8>,
    z: Vec<E8>,
}
impl Pair {
    /// The round's coefficients of degree 0 and 2.
    fn round(&self) -> (E, E) {
        self.m
            .par_chunks(256)
            .zip(self.z.par_chunks(256))
            .map(|(m, z)| {
                let (mut a, mut b) = (Acc8::new(), Acc8::new());
                for o in (0..m.len()).step_by(16) {
                    for g in o..o + 8 {
                        a.add_prod(m[g], z[g]);
                        b.add_prod(m[g].add(m[g + 8]), z[g].add(z[g + 8]));
                    }
                }
                (a.reduce().hsum(), b.reduce().hsum())
            })
            .reduce(|| (E::ZERO, E::ZERO), |x, y| (x.0 + y.0, x.1 + y.1))
    }
    /// Binds the lowest variable to `r` in both tables.
    fn fold(&mut self, r: E) {
        let r = E8::splat(r);
        for t in [&mut self.m, &mut self.z] {
            *t = (0..t.len() / 2)
                .into_par_iter()
                .with_min_len(128)
                .map(|x| {
                    let o = x / 8 * 16 + x % 8;
                    lerp(t[o], t[o + 8], r)
                })
                .collect();
        }
    }
}
/// The round's coefficients of degree 0 and 2 for the product of two plain tables.
fn small_round(m: &[E], z: &[E]) -> (E, E) {
    let (mut a, mut b) = (EAcc::default(), EAcc::default());
    for x in (0..m.len()).step_by(2) {
        a.add_prod(m[x], z[x]);
        b.add_prod(m[x] + m[x + 1], z[x] + z[x + 1]);
    }
    (a.reduce(), b.reduce())
}
/// Binds the lowest variable of a plain table to `r`.
fn small_fold(t: &mut Vec<E>, r: E) {
    *t = t.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect();
}

/// Sums the table `z` against weights over lanes and bits, separately at each step. The outputs are, in
/// order: `vk` side 0, the outputs `wo` times `lag`, `vk` side 1, `el` if given, then `more`. Each weight of
/// `more` applies from its first lane on.
fn contract_lanes(
    z: &[E],
    vk: [&[Word]; 2],
    lag: &Word,
    wo: (E, &[u64; 25]),
    el: Option<&[E]>,
    more: &[(usize, &[Word])],
    lanes: &[usize],
    tl: usize,
) -> Vec<Vec<E>> {
    let ks = |w: &[Word]| -> Vec<[V; KARA]> { w.iter().flatten().map(|x| kara(*x)).collect() };
    let (k0, k1, kl) = (ks(vk[0]), ks(vk[1]), lag.map(kara));
    let km: Vec<Vec<[V; KARA]>> = more.iter().map(|x| ks(x.1)).collect();
    let ke: Vec<[V; KARA]> = el.into_iter().flatten().map(|e| kara(E8::splat(*e))).collect();
    let xs: [V; 8] = crate::boolean::arr::from_fn(|g| {
        let a: [u64; 8] = crate::boolean::arr::from_fn(|i| 1 << (8 * g + i));
        // SAFETY: `a` is an array of eight words, which is what `load` reads.
        unsafe { load(a.as_ptr()) }
    });
    let res: Vec<Vec<E>> = (0..1usize << tl)
        .into_par_iter()
        .with_min_len(2)
        .map(|t| {
            let (mut a, mut o, mut m) = ([Dot::new(); 3], [Acc3::zero(); 8], vec![Dot::new(); more.len()]);
            for &l in lanes {
                let p = &z[((l << tl) + t) << 6..][..64];
                let mut b = Acc3::zero();
                if l < 25 {
                    let w = splat(wo.1[l]);
                    for g in 0..8 {
                        let y = load_aos(&p[8 * g..8 * g + 8]);
                        let x = kara(y);
                        a[0].add(&x, &k0[8 * l + g]);
                        a[1].add(&x, &k1[8 * l + g]);
                        o[g].add_prod_k(y, w);
                        b.add_prod_k(y, xs[g]);
                    }
                } else {
                    for g in 0..8 {
                        b.add_prod_k(load_aos(&p[8 * g..8 * g + 8]), xs[g]);
                    }
                }
                if !ke.is_empty() {
                    a[2].add(&kara(b.reduce()), &ke[l])
                }
                for (q, x) in more.iter().enumerate() {
                    if l >= x.0 && l < x.0 + x.1.len() {
                        for g in 0..8 {
                            m[q].add(&kara(load_aos(&p[8 * g..8 * g + 8])), &km[q][8 * (l - x.0) + g]);
                        }
                    }
                }
            }
            let mut d = Dot::new();
            for g in 0..8 {
                d.add(&kara(o[g].reduce()), &kl[g])
            }
            [a[0].sum(), d.sum() * wo.0, a[1].sum()]
                .into_iter()
                .chain(el.map(|_| a[2].sum()))
                .chain(m.into_iter().map(|x| x.sum()))
                .collect()
        })
        .collect();
    (0..res[0].len()).map(|q| res.iter().map(|r| r[q]).collect()).collect()
}
/// Splits link weights over whole lanes as `f` over steps times words over lanes and bits, if they factor so.
/// It checks every entry and returns the words and `f`.
fn rank_one(m: &[E], tl: usize) -> Option<(Vec<Word>, Vec<E>)> {
    let n = 64usize << tl;
    if m.len() < n {
        return None;
    }
    let i = m.iter().position(|e| !e.is_zero())?;
    let (t0, inv) = (i % n / 64, m[i].inv());
    let f: Vec<E> = (0..1usize << tl).map(|t| m[i - 64 * t0 + 64 * t] * inv).collect();
    let w: Vec<Word> = m.chunks(n).map(|x| word_soa(&x[64 * t0..64 * t0 + 64])).collect();
    m.par_chunks(64)
        .enumerate()
        .with_min_len(64)
        .all(|(j, x)| {
            let (a, mut d) = (E8::splat(f[j % (n / 64)]), zero());
            for g in 0..8 {
                let e = w[j / (n / 64)][g].mul(a).add(load_aos(&x[8 * g..8 * g + 8]));
                for l in 0..ED {
                    d = _mm512_or_si512(d, e.0[l])
                }
            }
            _mm512_test_epi64_mask(d, d) == 0
        })
        .then_some((w, f))
}
/// Proves the linear check of the Boolean half (specs/aggregate-inner-proof.md, section 8) on the table
/// `zhat`. With `closing`, it then proves the closing rounds. With `wide`, the first rounds run on the wide
/// slot's parts, and `zhat` is not read. It returns the claim on `O1` and the table as it stands after
/// `log_row` rounds.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn prove_in(
    c: &Circuit,
    plan: &Plan,
    inp: &LinearInput,
    zhat: &[E],
    links: &[(Link, &[E])],
    log_row: usize,
    closing: Option<(&[(usize, usize)], usize, &[E])>,
    wide: Option<(&crate::boolean::wide::Wide, &Witness, &crate::boolean::tail::Tail)>,
    tr: &mut Prover,
) -> (EvalClaim, Vec<E>) {
    let lag = lagrange_s(inp.rho);
    let al: [E; 6] = tr.challenges(6).try_into().unwrap();
    let lw = tr.challenges(links.len());
    let sd = sides(c, inp, &al);
    let (tl, lj) = (c.tl, c.log_words());
    assert!(tl >= 1 && links.iter().all(|(l, _)| l.tau == inp.rho_out && l.base % (1 << l.log_len) == 0));
    let (l2, lag8) = (Twice::new(&lag), word_soa(&lag));
    let v: Vec<Vec<Word>> = sd.iter().map(|s| s.pull_back8(&l2)).collect();
    let vo: Vec<Word> = (0..25).map(|l| lag8.map(|x| x.mul(E8::splat(sd[0].wo[l])))).collect();
    let sel = closing.map_or(E::ZERO, |x| closing::selector(&inp.rho_out, x.1));
    let (mut out, mut tab) = (Rounds { tr, konst: E::ZERO, e0: E::ONE, point: vec![] }, vec![]);
    let mut pair = if let Some(x) = wide {
        assert!(log_row >= crate::boolean::wide::BL && closing.is_none_or(|x| x.0.is_empty()));
        wide::first_rounds(x, inp, &al, &lag, &v, &vo, links.iter().zip(lw).collect(), sel, &mut out)
    } else {
        let term = |(w, f): (&Vec<Word>, Vec<E>)| Dense { lane: 0, w: w.clone(), from: 0, f, z: vec![] };
        let mut dense: Vec<Dense> =
            [&v[0], &vo, &v[1]].into_iter().zip(unit_steps(c, &sd)).map(term).collect();
        dense.extend(inp.ood.as_ref().map(|o| sample_term(o, tl, al[5])));
        let lanes: Vec<usize> =
            (0..32).filter(|l| c.used.iter().any(|u| u.0 < (l + 1) << tl && u.1 > l << tl)).collect();
        // A link whose weights factor over steps joins the dense terms; the others join the sparse part.
        let (mut ls, more): (Vec<(usize, &[E], E)>, usize) = (vec![], dense.len());
        for ((l, m), w) in links.iter().zip(&lw) {
            assert!(m.len() == 64 << l.log_len);
            match rank_one(m, tl) {
                None => ls.push((l.base, *m, *w)),
                Some((x, f)) => dense.push(Dense {
                    lane: l.base >> tl,
                    w: x,
                    from: 0,
                    f: f.iter().map(|e| *e * *w).collect(),
                    z: vec![],
                }),
            }
        }
        // Each output weight `kappa(y) g_x` lies in K; `contract_lanes` scales them by `al[4]`.
        let wk: [u64; 25] = crate::boolean::arr::from_fn(|i| {
            let e = inp.kappa[i / 5] * E::from_f8(GAMMA[i % 5]);
            assert!(e.0[1..].iter().all(|x| *x == 0), "kappa(y) is in K for y < 5");
            e.0[0]
        });
        let el = inp.ood.as_ref().map(|o| eq_table(&o.p_j[tl..]));
        let (zq, sparse) = rayon::join(
            || {
                contract_lanes(
                    zhat,
                    [&v[0], &v[1]],
                    &lag8,
                    (al[4], &wk),
                    el.as_deref(),
                    &dense[more..].iter().map(|x| (x.lane, &x.w[..])).collect::<Vec<_>>(),
                    &lanes,
                    tl,
                )
            },
            || build_sparse(c, plan, &sd, &lag, &v, &ls),
        );
        dense.iter_mut().zip(zq).for_each(|(d, z)| d.z = z);
        let zt = ZTab::new(zhat, (0..32).map(|l| lanes.contains(&l)).collect(), tl, tl);
        let mut part = Part { sparse, zt, dense, pairs: vec![] };
        let own = |x: (_, _, _)| closing::by_slot_constant(c, x.0, &sd, &v, &lag8, x.2);
        out.konst = closing.map_or(E::ZERO, |x| sel * constants(c, &sd, &lag) + own(x));
        for k in 0..tl {
            if k == log_row {
                tab = to_aos(&part.zt.snapshot(&part.sparse.keys));
                part.zt.rebase(tab.clone());
            }
            let r = out.send(part.round());
            part.fold(r)
        }
        part.pair(Vec::new)
    };
    for k in out.point.len()..=lj {
        if k == log_row {
            tab = to_aos(&pair.z);
        }
        if k == lj {
            break;
        }
        let r = out.send(pair.round());
        pair.fold(r);
    }
    let (mut m, mut z) = (to_aos(&pair.m), to_aos(&pair.z));
    for _ in 0..6 {
        let r = out.send(small_round(&m, &z));
        small_fold(&mut m, r);
        small_fold(&mut z, r);
    }
    let Rounds { tr, e0, point: mut p_j, .. } = out;
    tr.write(z[0]);
    let cl = EvalClaim { out: inp.rho_out.clone(), p_s: p_j.split_off(lj), p_j, value: z[0] };
    match (closing, wide) {
        (Some(_), Some(x)) => closing::prove_wide(x.0, inp, &sd, &v, &lag, &cl, sel * e0, tr),
        (Some((public, _, by_slot)), None) => {
            closing::prove(c, public, plan, &sd, &v, &lag, &cl, [sel, e0], by_slot, tr)
        }
        _ => {}
    }
    (cl, tab)
}
/// The constants' part of the summand: round constants and the constant parts of expressions.
fn constants(c: &Circuit, sd: &[Side; 2], lag: &[E; 64]) -> E {
    let l8 = word_soa(lag);
    let bs = Subset(&l8);
    let mut acc = EAcc::default();
    for u in &c.units {
        let b = keccak::linear(&crate::boolean::arr::from_fn(|l| u.input[l].konst));
        let lb: Vec<E> = b.iter().map(|x| bs.get(*x)).collect();
        for s in sd {
            let mut t = EAcc::default();
            for i in 0..25 {
                t.add_prod(s.wb[i], lb[i]);
            }
            acc.add_prod(t.reduce(), s.eq_t[u.t0]);
        }
        let mut t = EAcc::default();
        for (r, rc) in u.rc.iter().enumerate() {
            t.add_prod(sd[0].eq_t[u.t0 + r], bs.get(*rc));
        }
        acc.add_prod(t.reduce(), sd[0].wo[0]);
    }
    let one = |(g, row): (usize, &GenRow)| {
        let mut acc = E::ZERO;
        for k in 0..2 {
            let mut t = EAcc::default();
            let mut any = false;
            for (e, w) in sd[k].exprs(k, row).into_iter().flatten() {
                if e.konst != 0 {
                    t.add_prod(w, bs.get(e.konst));
                    any = true;
                }
            }
            if any {
                acc += t.reduce() * sd[k].row(g)
            }
        }
        acc
    };
    acc.reduce()
        + c.gen_rows.par_iter().enumerate().with_min_len(1 << 10).map(one).reduce(|| E::ZERO, |a, b| a + b)
}

pub mod closing;
#[cfg(test)]
mod tests;
