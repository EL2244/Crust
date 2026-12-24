//! Prover side of the closing rounds of the linear check, as in specs/aggregate-inner-proof.md, section 8.
//! The trusted side lives in the circuits crate, and its items are re-exported here.
//! `prove_wide` runs the same rounds for the slots of specs/unregistered-keys.md, section 5.
//! There the block circuit and the signature circuit share the rounds.
pub use circuits::boolean::linear_check::closing::*;

use super::*;

use crate::boolean::wide::Wide;
/// XORs `a` into each entry of `h` whose bit is set in `mask`.
#[inline(always)]
fn xor_masked(h: &mut Word, mask: u64, a: E) {
    let a = E8::splat(a);
    for g in 0..8 {
        let k = (mask >> (8 * g)) as u8;
        if k != 0 {
            for l in 0..ED {
                h[g].0[l] = _mm512_mask_xor_epi64(h[g].0[l], k, h[g].0[l], a.0[l])
            }
        }
    }
}
/// Writes `e` at entry `j` of a table that stores eight entries in each `E8`, limb by limb.
#[inline(always)]
fn put(t: &mut [E8], j: usize, e: E) {
    let p = &mut t[j / 8] as *mut E8 as *mut u64;
    for l in 0..ED {
        // SAFETY: `t[j / 8]` is bounds-checked, and an `E8` holds `ED` vectors of eight words, so for
        // `l < ED` offset `8 l + j % 8` lies inside it. An `E8` is aligned to 64 bytes, so each such `u64` is
        // aligned. The `&mut` borrow of `t` makes this the only access.
        unsafe { *p.add(8 * l + j % 8) = e.0[l] }
    }
}
/// Reads entry `j` of a table that stores eight entries in each `E8`, limb by limb.
#[inline(always)]
fn get(t: &[E8], j: usize) -> E {
    let p = &t[j / 8] as *const E8 as *const u64;
    // SAFETY: `t[j / 8]` is bounds-checked, and an `E8` holds `ED` vectors of eight words, so for `l < ED`
    // offset `8 l + j % 8` lies inside it. An `E8` is aligned to 64 bytes, so each such `u64` is aligned.
    // The entry is initialized, and every bit pattern is a valid word.
    E(crate::boolean::arr::from_fn(|l| unsafe { *p.add(8 * l + j % 8) }))
}
/// The side and the weight number of each of the six expressions of a generic row.
const SIDE: [(usize, usize); 6] = [(1, 0), (1, 1), (0, 0), (1, 2), (1, 3), (0, 1)];
/// Gives a position's index, c + 2 idx, and the sources of its weight over the bit variables.
/// Each source comes with its factor.
/// Source 25 k + l is input lane l on side k, and source 50 is `lag`.
fn weighed(c: &Circuit, sd: &[Side; 2], p: (usize, usize)) -> (usize, Vec<(usize, E)>) {
    if let Some(u) = c.units.get(p.0) {
        return (1 + 2 * (32 * p.0 + p.1), (0..2).map(|k| (25 * k + p.1, sd[k].eq_t[u.t0])).collect());
    }
    let (g, (k, j)) = (p.0 - c.units.len(), SIDE[p.1]);
    (2 * (8 * g + p.1), vec![(50, sd[k].r#gen[j] * sd[k].row(g))])
}
/// Inner product of two words of 64 entries.
fn dot(a: &Word, b: &Word) -> E {
    let mut s = Acc8::new();
    a.iter().zip(b).for_each(|(x, y)| s.add_prod(*x, *y));
    s.reduce().hsum()
}
/// Gives the part of the linear check's constant that the words by slot give at the public positions.
pub(in crate::boolean::linear_check) fn by_slot_constant(
    c: &Circuit,
    public: &[(usize, usize)],
    sd: &[Side; 2],
    pulled: &[Vec<Word>],
    lag: &Word,
    by_slot: &[E],
) -> E {
    let source = |s: usize| if s == 50 { lag } else { &pulled[s / 25][s % 25] };
    let one = |(p, x): (&(usize, usize), &[E])| -> E {
        let x = word_soa(x);
        weighed(c, sd, *p).1.into_iter().map(|(s, a)| a * dot(source(s), &x)).sum()
    };
    public.iter().zip(by_slot.chunks(64)).map(one).sum()
}
/// The expression number of each entry of `Plan::r#gen`, by side.
const EX: [[usize; 4]; 2] = [[2, 5, 0, 0], [0, 1, 3, 4]];
/// Lists each nonzero constant as its index c + 2 idx, its mask word, and whether its position is public.
fn constants_of(c: &Circuit, public: &[(usize, usize)]) -> Vec<(usize, u64, bool)> {
    let nu = c.units.len();
    let gk = c.gen_rows.iter().enumerate().flat_map(|(g, r)| {
        [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2]
            .into_iter()
            .enumerate()
            .map(move |(e, x)| (2 * (8 * g + e), x.konst, (nu + g, e)))
    });
    let uk = c.units.iter().enumerate().flat_map(|(u, x)| {
        x.input.iter().enumerate().map(move |(l, x)| (1 + 2 * (32 * u + l), x.konst, (u, l)))
    });
    gk.chain(uk).filter(|x| x.1 != 0).map(|(i, k, p)| (i, k, public.contains(&p))).collect()
}
/// Sums, for each pattern on each side, the row weight times the word weight over the pattern's uses.
/// `w0` weighs the expressions of generic rows, and `eq_t` the steps of units.
fn pattern_sums(c: &Circuit, plan: &Plan, w0: &[[E; 6]], eq_t: [&[E]; 2], ej: &[E]) -> Vec<E> {
    let (np, nc) = (plan.pats.len(), plan.combos.len());
    let mut ca = vec![EAcc::default(); 2 * nc];
    for k in 0..2 {
        for &(g, x, a, b) in &plan.r#gen[k] {
            let w = w0[g as usize][EX[k][x as usize]];
            for t in &plan.pairs[a as usize..b as usize] {
                ca[t.1 as usize].add_prod(w, ej[t.0 as usize])
            }
        }
        for (u, r) in c.units.iter().zip(&plan.units) {
            for t in &plan.pairs[r.0 as usize..r.1 as usize] {
                ca[k * nc + t.1 as usize].add_prod(eq_t[k][u.t0], ej[t.0 as usize])
            }
        }
    }
    let mut pa = vec![E::ZERO; 2 * np];
    for k in 0..2 {
        for (i, x) in plan.combos.iter().enumerate().skip(k * plan.n_lag.1) {
            let a = ca[k * nc + i].reduce();
            for p in x {
                pa[k * np + *p as usize] += a
            }
        }
    }
    pa
}
/// Adds each pattern, weighted by `pa`, to the vector over the bit variables of its source.
fn add_patterns(plan: &Plan, pa: &[E], es: &[E], ht: &mut [Word]) {
    let (np, es2, mut acc) = (plan.pats.len(), Twice::new(es.try_into().unwrap()), [Acc8::new(); 8]);
    for k in 0..2 {
        for (i, p) in plan.pats.iter().enumerate().skip(k * plan.n_lag.0) {
            let (a, src) = (pa[k * np + i], if p.src == 25 { 50 } else { 25 * k + p.src as usize });
            if p.spread {
                xor_masked(&mut ht[src], p.mask, a * es[p.k as usize])
            } else if p.mask.count_ones() == 1 {
                xor_masked(
                    &mut ht[src],
                    p.mask.rotate_left(p.k as u32),
                    a * es[p.mask.trailing_zeros() as usize],
                )
            } else {
                let (m, a) = (p.mask.rotate_left(p.k as u32), E8::splat(a));
                for g in 0..8 {
                    let kk = (m >> (8 * g)) as u8;
                    if kk != 0 {
                        let x = es2.masked(8 * g + (64 - p.k as usize) % 64, kk);
                        if src == 50 { acc[g].add_prod(x, a) } else { ht[src][g] = ht[src][g].add(x.mul(a)) }
                    }
                }
            }
        }
    }
    for g in 0..8 {
        ht[50][g] = ht[50][g].add(acc[g].reduce())
    }
}
/// Adds each constant to the vector over the bit variables of its source.
fn add_constants(c: &Circuit, ks: &[(usize, u64, bool)], w0: &[[E; 6]], eq_t: [&[E]; 2], hk: &mut [Word]) {
    for &(i, x, _) in ks {
        let idx = i / 2;
        if i & 1 == 0 {
            xor_masked(&mut hk[50], x, w0[idx / 8][idx % 8])
        } else {
            for k in 0..2 {
                xor_masked(&mut hk[25 * k + idx % 32], x, eq_t[k][c.units[idx / 32].t0])
            }
        }
    }
}
/// Runs the six rounds over the bit variables on the tables of all sources and returns their challenges.
fn bit_rounds(w: &mut [E8], h: &mut [E8], tr: &mut Prover) -> Vec<E> {
    let mut rs = vec![];
    for k in 0..6 {
        let len = 512 >> k;
        let (mut a, mut b) = (Dot::new(), Dot::new());
        // Sources 56 to 63 are empty, so their entries are skipped.
        for x in (0..len / 2).filter(|x| x % 8 < 7) {
            a.add(&kara(w[x]), &kara(h[x]));
            b.add(&kara(w[x].add(w[x + len / 2])), &kara(h[x].add(h[x + len / 2])));
        }
        tr.write(a.sum());
        tr.write(b.sum());
        let r = tr.challenge();
        rs.push(r);
        let r = E8::splat(r);
        for x in (0..len / 2).filter(|x| x % 8 < 7) {
            w[x] = lerp(w[x], w[x + len / 2], r);
            h[x] = lerp(h[x], h[x + len / 2], r);
        }
    }
    rs
}
/// Gives `T` of every expression at its index c + 2 idx, with the bit variables bound to the weights `q`.
fn bound_terms(plan: &Plan, es: &[E], q: &[E], ej: &[E]) -> Vec<(usize, E)> {
    let (q2, q8, esk) = (Twice::new(q.try_into().unwrap()), word_soa(q), word_soa(es).map(kara));
    let pv: Vec<E> = plan
        .pats
        .iter()
        .map(|p| {
            if p.spread {
                es[p.k as usize] * Subset(&q8).get(p.mask)
            } else if p.mask.count_ones() == 1 {
                let s = p.mask.trailing_zeros() as usize;
                es[s] * q[(s + p.k as usize) & 63]
            } else {
                let mut a = Dot::new();
                for g in 0..8 {
                    let k = (p.mask >> (8 * g)) as u8;
                    if k != 0 {
                        a.add(&esk[g], &kara(q2.masked(8 * g + p.k as usize, k)));
                    }
                }
                a.sum()
            }
        })
        .collect();
    let cv: Vec<E> = plan.combos.iter().map(|x| x.iter().map(|i| pv[*i as usize]).sum()).collect();
    let sum = |ps: &[(u32, u32)]| {
        let mut x = EAcc::default();
        for t in ps {
            x.add_prod(ej[t.0 as usize], cv[t.1 as usize]);
        }
        x.reduce()
    };
    let lane = |t: &(u32, u32)| plan.pats[plan.combos[t.1 as usize][0] as usize].src as usize;
    let mut ts: Vec<(usize, E)> = (0..2)
        .flat_map(|k| plan.r#gen[k].iter().map(move |x| (k, x)))
        .map(|(k, &(g, x, a, b))| {
            (2 * (8 * g as usize + EX[k][x as usize]), sum(&plan.pairs[a as usize..b as usize]))
        })
        .collect();
    for (u, r) in plan.units.iter().enumerate() {
        for ps in plan.pairs[r.0 as usize..r.1 as usize].chunk_by(|a, b| lane(a) == lane(b)) {
            ts.push((1 + 2 * (32 * u + lane(&ps[0])), sum(ps)))
        }
    }
    ts
}
/// Runs the closing rounds of the linear check for one slot circuit, then writes `Tv` and `Kv`.
/// `pulled` holds the input lanes by side. `by_slot` is empty, or has 64 values for each public position.
#[allow(clippy::too_many_arguments)]
pub(in crate::boolean::linear_check) fn prove(
    c: &Circuit,
    public: &[(usize, usize)],
    plan: &Plan,
    sd: &[Side; 2],
    pulled: &[Vec<Word>],
    lag: &[E; 64],
    cl: &EvalClaim,
    [sigma, e0]: [E; 2],
    by_slot: &[E],
    tr: &mut Prover,
) {
    use crate::boolean::opening::kernels::fold_and_eval;
    use crate::boolean::opening::kernels::fold_top;
    use crate::boolean::opening::kernels::round_eval;
    use crate::boolean::opening::kernels::to_scalars;
    let (l, v, se) = (bits(c), cl.value, sigma * e0);
    let (es, et, el) = (eq_table(&cl.p_s), eq_table(&cl.p_j[..c.tl]), eq_table(&cl.p_j[c.tl..]));
    let ej: Vec<E> =
        plan.words.iter().map(|j| el[*j as usize >> c.tl] * et[*j as usize & ((1 << c.tl) - 1)]).collect();
    let ng = (1usize << (l - 3)).min(16 << c.tl);
    let w0: Vec<[E; 6]> = (0..ng)
        .map(|g| {
            let r = [sd[0].row(g), sd[1].row(g)];
            SIDE.map(|(k, j)| sd[k].r#gen[j] * r[k])
        })
        .collect();
    let ks = constants_of(c, public);
    let pa = pattern_sums(c, plan, &w0, [&sd[0].eq_t, &sd[1].eq_t], &ej);
    let (mut ht, mut hk) = (vec![[E8::zero(); 8]; 51], vec![[E8::zero(); 8]; 51]);
    add_patterns(plan, &pa, &es, &mut ht);
    add_constants(c, &ks, &w0, [&sd[0].eq_t, &sd[1].eq_t], &mut hk);
    let own: Vec<_> =
        public.iter().zip(by_slot.chunks(64)).map(|(p, x)| (weighed(c, sd, *p), word_soa(x))).collect();
    let mut hm = vec![[E8::zero(); 8]; 51];
    for ((_, sources), x) in &own {
        for &(src, a) in sources {
            let a = E8::splat(a * e0);
            hm[src].iter_mut().zip(x).for_each(|(h, x)| *h = h.add(x.mul(a)))
        }
    }
    let (v8, se8) = (E8::splat(v), E8::splat(se));

    // One table holds all sources at entry source + 64 x, with x bit-reversed, so the lowest variable is on
    // top.
    let (mut w, mut h, lag8) = (Buf::<E8>::pooled(512), Buf::<E8>::pooled(512), word_soa(lag));
    w.fill(E8::zero());
    h.fill(E8::zero());
    for (src, x) in pulled.iter().flatten().chain([&lag8]).enumerate() {
        for g in 0..8 {
            let mut a = Acc8::new();
            a.add_prod(ht[src][g], v8);
            a.add_prod(hk[src][g], se8);
            for (b, (p, q)) in
                x[g].to_array().into_iter().zip(a.reduce().add(hm[src][g]).to_array()).enumerate()
            {
                let at = src + 64 * ((8 * g + b).reverse_bits() >> (usize::BITS - 6));
                put(&mut w, at, p);
                put(&mut h, at, q)
            }
        }
    }
    let rs = bit_rounds(&mut w, &mut h, tr);
    let ws: Vec<[E; 1]> = to_aos(&w[..7]).into_iter().map(|x| [x]).collect();
    let q = eq_table(&rs);
    let (q8, ts) = (word_soa(&q), bound_terms(plan, &es, &q, &ej));
    let kq: Vec<E> = ks.iter().map(|x| Subset(&q8).get(x.1)).collect();
    // Tables over (c, idx) are stored bit-reversed, so the lowest variable is on top.
    let rev = |i: usize| i.reverse_bits() >> (usize::BITS as usize - l - 1);
    let mut len = 2usize << (l - 3);
    let (mut w, mut h) = (Buf::<E8>::pooled(len), Buf::<E8>::pooled(len));
    w.fill(E8::zero());
    h.fill(E8::zero());
    let gw = SIDE.map(|(k, j)| sd[k].r#gen[j] * ws[50][0]);
    for g in 0..ng {
        let r = [sd[0].row(g), sd[1].row(g)];
        for e in 0..6 {
            put(&mut w, rev(2 * (8 * g + e)), gw[e] * r[SIDE[e].0])
        }
    }
    for (u, x) in c.units.iter().enumerate() {
        for ln in 0..25 {
            put(
                &mut w,
                rev(1 + 2 * (32 * u + ln)),
                sd[0].eq_t[x.t0] * ws[ln][0] + sd[1].eq_t[x.t0] * ws[25 + ln][0],
            )
        }
    }
    for (i, a) in &ts {
        put(&mut h, rev(*i), v * *a)
    }
    for (x, b) in ks.iter().zip(&kq) {
        let j = rev(x.0);
        let o = get(&h, j);
        put(&mut h, j, o + se * *b)
    }
    for ((i, _), x) in &own {
        let o = get(&h, rev(*i));
        put(&mut h, rev(*i), o + e0 * dot(x, &q8))
    }
    let (mut ri, mut msg) = (vec![], None);
    while len >= 2 {
        let (h0, h2) = msg.take().unwrap_or_else(|| round_eval(&w[..len], &h[..len]));
        tr.write(h0);
        tr.write(h2);
        let r = tr.challenge();
        ri.push(r);
        if len >= 4 {
            msg = Some(fold_and_eval(&mut w[..len], &mut h[..len], r))
        } else {
            fold_top(&mut w[..len], &mut h[..len], r)
        }
        len /= 2;
    }
    let back =
        |x: Vec<E>| -> Vec<E> { (0..8).map(|i: usize| x[i.reverse_bits() >> (usize::BITS - 3)]).collect() };
    let (mut w, mut h) = (back(to_scalars(&w[..1])), back(to_scalars(&h[..1])));
    for _k in 0..3 {
        let (h0, h2) = small_round(&w, &h);
        tr.write(h0);
        tr.write(h2);
        let r = tr.challenge();
        ri.push(r);
        small_fold(&mut w, r);
        small_fold(&mut h, r);
    }
    let m = ri.len() / 2;
    let (lo, hi) = (eq_table(&ri[..m]), eq_table(&ri[m..]));
    let at = |it: &mut dyn Iterator<Item = (usize, E)>| -> E {
        let mut a = vec![EAcc::default(); hi.len()];
        for (i, x) in it {
            a[i >> m].add_prod(lo[i & ((1 << m) - 1)], x)
        }
        a.into_iter().zip(&hi).map(|(a, e)| a.reduce() * *e).sum()
    };
    // Public constants are message constants, which `Kc` holds as zero.
    let (t, k) = (
        [at(&mut ts.iter().copied())],
        [at(&mut ks.iter().zip(&kq).filter(|x| !x.0.2).map(|(x, b)| (x.0, *b)))],
    );
    let tv = t[0];
    let kv = k[0];
    tr.write(tv);
    tr.write(kv);
    tr.challenge();
}
/// Runs the closing rounds for a slot of specs/unregistered-keys.md, section 5, then writes `Tb`, `Kb`, `Ts`,
/// `Ks`. The rows of all blocks are summed first, so the rounds run over the rows of the two circuits.
#[allow(clippy::too_many_arguments)]
pub(in crate::boolean::linear_check) fn prove_wide(
    wide: &Wide,
    inp: &LinearInput,
    sd: &[Side; 2],
    pulled: &[Vec<Word>],
    lag: &[E; 64],
    cl: &EvalClaim,
    se: E,
    tr: &mut Prover,
) {
    use crate::boolean::opening::kernels::fold_and_eval;
    use crate::boolean::opening::kernels::fold_top;
    use crate::boolean::opening::kernels::round_eval;
    use crate::boolean::opening::kernels::to_scalars;
    use crate::boolean::wide::{BL, IDX, POLYS, SIG_AT, SL, TL};
    let cs = [&wide.block, &wide.sig];
    let (es, el, blk) = (eq_table(&cl.p_s), eq_table(&cl.p_j[TL..]), eq_table(&cl.p_j[BL..TL]));
    let f: E = cl.p_j[SL..TL].iter().copied().product();
    let v = [cl.value, cl.value * f];
    let ej = [0, 1].map(|x| -> Vec<E> {
        let (tl, et) = (cs[x].tl, eq_table(&cl.p_j[..cs[x].tl]));
        wide.plans[x]
            .words
            .iter()
            .map(|j| el[*j as usize >> tl] * et[*j as usize & ((1 << tl) - 1)])
            .collect()
    });
    // The weights of the steps by side: for `Tb`, for `Kb`, and for `Ts` and `Ks`.
    let over = |k: usize, by: &dyn Fn(usize) -> E| -> Vec<E> {
        (0..1 << BL).map(|t| (0..POLYS).map(|b| sd[k].eq_t[(b << BL) + t] * by(b)).sum()).collect()
    };
    let steps: [[Vec<E>; 2]; 3] = [
        [0, 1].map(|k| over(k, &|b| blk[b])),
        [0, 1].map(|k| over(k, &|_| E::ONE)),
        [0, 1].map(|k| sd[k].eq_t[SIG_AT..].to_vec()),
    ];
    let planes = [inp.kappa.clone(), eq_table(&inp.rho_y)];
    let w0 = steps.each_ref().map(|q| -> Vec<[E; 6]> {
        let row = |g: usize| [0, 1].map(|k| planes[k][16 + g % 16] * q[k][g / 16]);
        (0..1 << (IDX - 3)).map(row).map(|r| SIDE.map(|(k, j)| sd[k].r#gen[j] * r[k])).collect()
    });
    let ks = cs.map(|c| constants_of(c, &[]));
    let both = |x: usize| [&steps[x][0][..], &steps[x][1][..]];
    let (mut ht, mut hk) = (vec![[E8::zero(); 8]; 51], vec![[E8::zero(); 8]; 51]);
    let sums = |x: usize| pattern_sums(cs[x], &wide.plans[x], &w0[2 * x], both(2 * x), &ej[x]);
    let sums = rayon::join(|| sums(0), || sums(1));
    for (x, pa) in [sums.0, sums.1].iter().enumerate() {
        add_patterns(&wide.plans[x], &pa.iter().map(|a| *a * v[x]).collect::<Vec<_>>(), &es, &mut ht);
        add_constants(cs[x], &ks[x], &w0[1 + x], both(1 + x), &mut hk);
    }
    let (mut w, mut h) = (vec![E8::zero(); 512], vec![E8::zero(); 512]);
    for (src, x) in pulled.iter().flatten().chain([&word_soa(lag)]).enumerate() {
        for g in 0..8 {
            let y = ht[src][g].add(hk[src][g].mul(E8::splat(se)));
            for (b, (p, q)) in x[g].to_array().into_iter().zip(y.to_array()).enumerate() {
                let at = src + 64 * ((8 * g + b).reverse_bits() >> (usize::BITS - 6));
                put(&mut w, at, p);
                put(&mut h, at, q)
            }
        }
    }
    let rs = bit_rounds(&mut w, &mut h, tr);
    let (ws, q) = (to_aos(&w[..7]), eq_table(&rs));
    let q8 = word_soa(&q);
    let bound = |x: usize| bound_terms(&wide.plans[x], &es, &q, &ej[x]);
    let ts = <[_; 2]>::from(rayon::join(|| bound(0), || bound(1)));
    let kq =
        ks.each_ref().map(|k| -> Vec<(usize, E)> { k.iter().map(|x| (x.0, Subset(&q8).get(x.1))).collect() });
    // Three pairs of tables over (c, idx), stored bit-reversed.
    let rev = |i: usize| i.reverse_bits() >> (usize::BITS as usize - IDX - 1);
    let mut len = 2usize << (IDX - 3);
    let pair = |x: usize| {
        let (mut w, mut h) = (vec![E8::zero(); len], vec![E8::zero(); len]);
        for (g, r) in w0[x].iter().enumerate() {
            (0..6).for_each(|e| put(&mut w, rev(2 * (8 * g + e)), r[e] * ws[50]))
        }
        for (u, y) in cs[x / 2].units.iter().enumerate() {
            let weight = |l: usize| steps[x][0][y.t0] * ws[l] + steps[x][1][y.t0] * ws[25 + l];
            (0..25).for_each(|l| put(&mut w, rev(1 + 2 * (32 * u + l)), weight(l)))
        }
        let terms = ts[x / 2].iter().filter(|_| x != 1).map(|t| (t.0, v[x / 2] * t.1));
        for (i, a) in terms.chain(kq[x / 2].iter().filter(|_| x != 0).map(|t| (t.0, se * t.1))) {
            let o = get(&h, rev(i));
            put(&mut h, rev(i), o + a)
        }
        (w, h)
    };
    let mut pairs: Vec<_> = (0..3usize).into_par_iter().map(pair).collect();
    let mut ri = vec![];
    let mut msg: Vec<_> = pairs.par_iter().map(|(w, h)| round_eval(w, h)).collect();
    while len >= 2 {
        tr.write(msg.iter().map(|m| m.0).sum());
        tr.write(msg.iter().map(|m| m.1).sum());
        let r = tr.challenge();
        ri.push(r);
        pairs.par_iter_mut().zip(&mut msg).for_each(|((w, h), m)| {
            if len >= 4 {
                *m = fold_and_eval(&mut w[..len], &mut h[..len], r)
            } else {
                fold_top(&mut w[..len], &mut h[..len], r)
            }
        });
        len /= 2;
    }
    let back = |x: &[E8]| -> Vec<E> {
        let x = to_scalars(&x[..1]);
        (0..8).map(|i: usize| x[i.reverse_bits() >> (usize::BITS - 3)]).collect()
    };
    let mut pairs = [0, 1, 2].map(|x| (back(&pairs[x].0), back(&pairs[x].1)));
    for _ in 0..3 {
        let msg = pairs.each_ref().map(|(w, h)| small_round(w, h));
        tr.write(msg.iter().map(|m| m.0).sum());
        tr.write(msg.iter().map(|m| m.1).sum());
        let r = tr.challenge();
        ri.push(r);
        for (w, h) in &mut pairs {
            small_fold(w, r);
            small_fold(h, r)
        }
    }
    let at = eq_table(&ri);
    let out = [&ts[0], &kq[0], &ts[1], &kq[1]].map(|x| {
        let mut a = EAcc::default();
        x.iter().for_each(|(i, y)| a.add_prod(at[*i], *y));
        a.reduce()
    });
    out.into_iter().for_each(|x| tr.write(x));
    tr.challenge();
}
