//! The prover of the opening of specs/aggregate-inner-proof.md, section 9. It batches each group's claims,
//! runs the ring switch, and then the levels of folds, commitments and queries. The verifier's items come
//! from `circuits::boolean::opening` and are re-exported here.
pub use circuits::boolean::opening::*;

#[cfg(feature = "wide")]
pub use params::*;

use crate::boolean::commit::*;

use crate::boolean::field::*;
use crate::boolean::simd::*;
use crate::boolean::transcript::*;

use rayon::prelude::*;

/// Returns the first `n` powers of `x`, from 1 up.
pub fn powers(x: E, n: usize) -> Vec<E> {
    let mut o = Vec::with_capacity(n);
    let mut t = E::ONE;
    for _ in 0..n {
        o.push(t);
        t *= x;
    }
    o
}
/// Returns true if every claim has the first claim's column and bit weights, and the column weight is an
/// `Eq`. Such claims share one table of columns and need no rounds over rows or columns.
pub fn aligned(c: &[Claim]) -> bool {
    matches!(c[0].w_col, Weights::Eq(_)) && c.iter().all(|x| x.w_col == c[0].w_col && x.w_bit == c[0].w_bit)
}

pub mod kernels;

use crate::boolean::linear_check::word_soa;
use crate::boolean::partial::contract;
#[cfg(feature = "wide")]
use crate::outer::sha_lanes::Hash;
use kernels::*;
/// The prover's data for one group of oracles and its claims.
pub struct GroupData<'a> {
    /// The group's oracles.
    pub oracles: Vec<&'a ProverOracle>,
    /// The columns of each oracle: `cols[o]` holds those of oracle `o`, in the order of `Group::oracles[o]`.
    pub cols: Vec<Vec<&'a [u64]>>,
    /// The claims on the group, each a column weight, a bit weight, a row point and a value.
    pub claims: &'a [Claim],
    /// For each claim, a known part `(c0, v)` of its table from column `c0` on; other columns are computed.
    pub tables: Vec<Option<(usize, Vec<E>)>>,
}
/// Binds the top variable of a scalar table at `r`, halving its length.
fn fold_s(x: &mut Vec<E>, r: E) {
    let h = x.len() / 2;
    for i in 0..h {
        x[i] = x[i] + r * (x[i] + x[i + h]);
    }
    x.truncate(h);
}
/// Returns the coefficients `c0, c2` of a round on the top variable of the product of `w` and `f`.
fn eval_s(w: &[E], f: &[E]) -> (E, E) {
    let h = w.len() / 2;
    let (mut a, mut b) = (EAcc::default(), EAcc::default());
    for i in 0..h {
        a.add_prod(w[i], f[i]);
        b.add_prod(w[i] + w[i + h], f[i] + f[i + h]);
    }
    (a.reduce(), b.reduce())
}
/// Draws the ring switch's two challenges and returns the 64 weights `xi_i` of section 9.
fn ring_powers(tr: &mut Prover) -> Vec<E> {
    let ch = [tr.challenge(), tr.challenge()];
    let mut o = vec![E::ONE];
    for j in 1..64 {
        o.push(o[j - 1] * ch[(j - 1) / RING_STEP].frob(j - 1))
    }
    o
}

/// Returns each claim's table, whose entry `64 c + s` sums `eq(p_row, k)` times bit `s` of word `k` of column
/// `c`. Columns that `d.tables` does not give are computed from the oracles, two claims at a time.
pub fn complete_tables(g: &Group, d: &mut GroupData) -> Vec<Vec<E>> {
    let all: Vec<(usize, &[u64])> = g
        .oracles
        .iter()
        .zip(&d.cols)
        .flat_map(|(ids, c)| ids.iter().copied().zip(c.iter().copied()))
        .collect();
    let mut out = vec![vec![E::ZERO; 64 << g.kappa]; d.claims.len()];
    let mut todo: Vec<(Vec<usize>, Vec<usize>)> = vec![];
    for (t, o) in out.iter_mut().enumerate() {
        let (c0, n) = match &d.tables[t] {
            Some((c0, v)) => {
                o[c0 * 64..c0 * 64 + v.len()].copy_from_slice(v);
                (*c0, v.len() / 64)
            }
            None => (0, 0),
        };
        let miss: Vec<usize> = (0..all.len()).filter(|i| all[*i].0 < c0 || all[*i].0 >= c0 + n).collect();
        if miss.is_empty() {
            continue;
        }
        match todo.iter_mut().find(|x| x.0 == miss) {
            Some(x) => x.1.push(t),
            None => todo.push((miss, vec![t])),
        }
    }
    for (miss, ts) in todo {
        let cols: Vec<&[u64]> = miss.iter().map(|i| all[*i].1).collect();
        for pair in ts.chunks(2) {
            let pts: Vec<&[E]> = pair.iter().map(|t| &d.claims[*t].p_row[..]).collect();
            for (t, r) in pair.iter().zip(contract(&cols, &pts)) {
                for (k, i) in miss.iter().enumerate() {
                    let c = all[*i].0;
                    out[*t][c * 64..c * 64 + 64].copy_from_slice(&r[k * 64..k * 64 + 64]);
                }
            }
        }
    }
    out
}
/// The weights `w` and the folded table `f` that a group's reduction leaves, eight elements a block.
struct Reduced {
    w: Buf<E8>,
    f: Buf<E8>,
}
/// Returns the weighted sum of the 64-entry rows of `t`, with row `c` weighted by `a[c]`: 64 values.
fn col_contract(t: &[E], a: &[E]) -> Vec<E> {
    let mut x = [Acc8::new(); 8];
    for (c, w) in a.iter().enumerate() {
        x.iter_mut()
            .zip(t[64 * c..][..64].chunks(8))
            .for_each(|(x, y)| x.add_prod(E8::load_aos(y), E8::splat(*w)))
    }
    to_scalars(&crate::boolean::arr::map(x, |a| a.reduce()))
}
/// Runs the rounds over the row variables, highest first, on the claims batched by `mu`.
/// Returns the row point; the last three variables are bound on scalars.
fn row_rounds(g: &Group, d: &GroupData, mu: &[E], tr: &mut Prover) -> Vec<E> {
    let all: Vec<(usize, &[u64])> = g
        .oracles
        .iter()
        .zip(&d.cols)
        .flat_map(|(ids, c)| ids.iter().copied().zip(c.iter().copied()))
        .collect();
    let mut v: Vec<(Buf<E8>, Buf<E8>)> = d
        .claims
        .par_iter()
        .zip(mu)
        .map(|(c, m)| {
            let (wc, wb) = (c.w_col.table(), c.w_bit.table());
            let live: Vec<(&[u64], E)> =
                all.iter().filter(|x| !wc[x.0].is_zero()).map(|x| (x.1, wc[x.0])).collect();
            (eq_table8(&c.p_row, *m), weighted_bits(&live, &wb, g.log_msg))
        })
        .collect();
    let (mut pt, mut len) = (vec![E::ZERO; g.log_msg], 1usize << (g.log_msg - 3));
    let add = |a: (E, E), b: (E, E)| (a.0 + b.0, a.1 + b.1);
    for b in (3..g.log_msg).rev() {
        let (g0, g2) =
            v.par_iter().map(|(w, f)| round_eval(&w[..len], &f[..len])).reduce(|| (E::ZERO, E::ZERO), add);
        tr.write(g0);
        tr.write(g2);
        let r = tr.challenge();
        pt[b] = r;
        v.par_iter_mut().for_each(|(w, f)| fold_top(&mut w[..len], &mut f[..len], r));
        len /= 2;
    }
    let mut s: Vec<(Vec<E>, Vec<E>)> =
        v.iter().map(|(w, f)| (to_scalars(&w[..1]), to_scalars(&f[..1]))).collect();
    for b in (0..3).rev() {
        let (g0, g2) = s.iter().map(|(w, f)| eval_s(w, f)).fold((E::ZERO, E::ZERO), add);
        tr.write(g0);
        tr.write(g2);
        let r = tr.challenge();
        pt[b] = r;
        for (w, f) in s.iter_mut() {
            fold_s(w, r);
            fold_s(f, r);
        }
    }
    pt
}
/// Runs `group_rounds` and then its fold at once.
fn reduce_group(g: &Group, d: GroupData, fold: Option<Fold>, tr: &mut Prover) -> Reduced {
    group_rounds(g, d, tr)(fold)
}
/// Writes the rounds that reduce a group's claims to one claim on its folded columns.
/// The returned closure folds the columns and the weights; it reads no transcript, so it may run later.
fn group_rounds<'a>(
    g: &'a Group,
    mut d: GroupData<'a>,
    tr: &mut Prover,
) -> impl FnOnce(Option<Fold>) -> Reduced + Send + use<'a> {
    let cl = d.claims;
    let n = cl.len();
    // The tables of weights take their lengths from the claims, so refuse a claim of another shape here.
    let fits = |w: &Weights, k: usize| match w {
        Weights::Eq(p) => p.len() == k,
        Weights::Table(t) => u32::try_from(k).ok().and_then(|k| 1usize.checked_shl(k)) == Some(t.len()),
    };
    assert!(
        n > 0
            && cl
                .iter()
                .all(|c| { fits(&c.w_col, g.kappa) && fits(&c.w_bit, 6) && c.p_row.len() == g.log_msg }),
        "claim shape: each claim of a group needs w_col over kappa, w_bit over 6 and p_row of log_msg coordinates"
    );
    let al = aligned(cl);
    // Claims with different weights first take rounds over the rows, so that one table and one row point
    // remain.
    let (tabs, mu, pr) = if al || n == 1 {
        let t = complete_tables(g, &mut d);
        (t, powers(tr.challenge(), n), None)
    } else {
        let mu = powers(tr.challenge(), n);
        let pr = in_pool(|| row_rounds(g, &d, &mu, tr));
        let cols: Vec<&[u64]> = d.cols.iter().flatten().copied().collect();
        let mut t = vec![E::ZERO; 64 << g.kappa];
        for (c, x) in g.oracles.iter().flatten().zip(contract(&cols, &[&pr]).pop().unwrap().chunks(64)) {
            t[64 * c..64 * c + 64].copy_from_slice(x);
        }
        let mu = cl.iter().zip(mu).map(|(c, m)| m * eq_eval(&c.p_row, &pr)).collect();
        (vec![t], mu, Some(pr))
    };

    let (img, fold_pt) = in_pool(|| {
        let p_col = if al {
            let Weights::Eq(p) = &cl[0].w_col else { unreachable!() };
            p.clone()
        } else {
            let t = &tabs[0];
            let mut wc: Vec<Vec<E>> =
                cl.iter().zip(&mu).map(|(c, m)| c.w_col.table().iter().map(|x| *x * *m).collect()).collect();
            let mut wb: Vec<Vec<E>> = cl.iter().map(|c| c.w_bit.table()).collect();
            let mut u: Vec<Vec<E>> =
                wb.par_iter().map(|w| t.chunks(64).map(|r| dot(r, w)).collect()).collect();
            let rounds = |w: &mut Vec<Vec<E>>, f: &mut Vec<Vec<E>>, k: usize, tr: &mut Prover| {
                let mut pt = vec![E::ZERO; k];
                for b in (0..k).rev() {
                    let (g0, g2) = w
                        .iter()
                        .zip(f.iter())
                        .map(|(w, f)| eval_s(w, f))
                        .fold((E::ZERO, E::ZERO), |a, x| (a.0 + x.0, a.1 + x.1));
                    tr.write(g0);
                    tr.write(g2);
                    let r = tr.challenge();
                    pt[b] = r;
                    for x in w.iter_mut().chain(f.iter_mut()) {
                        fold_s(x, r);
                    }
                }
                pt
            };
            let pc = rounds(&mut wc, &mut u, g.kappa, tr);
            let mut w =
                vec![(0..64).map(|s| wb.iter_mut().zip(&wc).map(|(b, c)| b[s] * c[0]).sum()).collect()];
            rounds(&mut w, &mut vec![col_contract(t, &eq_table(&pc))], 6, tr);
            pc
        };
        let tstar: Vec<E> = if tabs.len() == 1 {
            tabs.into_iter().next().unwrap()
        } else {
            (0..64usize << g.kappa)
                .into_par_iter()
                .with_min_len(256)
                .map(|i| {
                    let mut x = EAcc::default();
                    for (t, m) in tabs.iter().zip(&mu) {
                        x.add_prod(t[i], *m);
                    }
                    x.reduce()
                })
                .collect()
        };
        let a = eq_table(&p_col);
        tr.write_list(&col_contract(&tstar, &a));
        let gp = ring_powers(tr);

        // Entry `64 c + i` holds the pair for column `c` and power `i`, so the top variable is a column bit.
        let (mut aw, mut yf) = (Buf::<E8>::pooled(8 << g.kappa), Buf::<E8>::pooled(8 << g.kappa));
        aw.par_chunks_mut(8).zip(yf.par_chunks_mut(8)).enumerate().for_each(|(c, (aw, yf))| {
            let mut x = a[c];
            let aa: [E; 64] = core::array::from_fn(|i| {
                let v = gp[i] * x;
                x = x.sqr();
                v
            });
            aw.copy_from_slice(&word_soa(&aa));
            yf.copy_from_slice(&word_soa(&twisted_sums(&tstar[c * 64..c * 64 + 64])))
        });
        let mut fold_pt = vec![E::ZERO; g.kappa];
        let mut len = aw.len();
        for b in (0..g.kappa).rev() {
            let (g0, g2) = round_eval(&aw[..len], &yf[..len]);
            tr.write(g0);
            tr.write(g2);
            let r = tr.challenge();
            fold_pt[b] = r;
            fold_top(&mut aw[..len], &mut yf[..len], r);
            len /= 2;
        }
        let coef = to_scalars(&aw[..8]);
        (linearised_images(&coef), fold_pt)
    });
    let eqc = eq_table(&fold_pt);
    let (cols, ws): (Vec<&[u64]>, Vec<E>) = g
        .oracles
        .iter()
        .zip(&d.cols)
        .flat_map(|(ids, c)| ids.iter().zip(c).map(|(i, c)| (*c, eqc[*i])))
        .unzip();
    move |fold| {
        let (pts, mu): (Vec<&[E]>, Vec<E>) = match &pr {
            Some(p) => (vec![p], vec![E::ONE]),
            None => (cl.iter().map(|c| &c.p_row[..]).collect(), mu),
        };
        let f = || match fold {
            Some(x) => x(&eqc),
            None => fold_columns(&cols, &ws),
        };
        let (f, w) = in_pool(|| rayon::join(f, || folded_weights(&pts, &mu, &img)));
        Reduced { f, w }
    }
}
/// Runs `f` on a thread of the pool, so that its many short parallel steps do not each enter the pool anew.
fn in_pool<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    rayon::scope(|_| f())
}
#[cfg(feature = "wide")]
/// Opens the rows of `o` at `idx`, with their paths up to the cap.
fn open_rows(o: &ProverOracle, idx: &[usize], tr: &mut Prover) {
    o.open_paths(idx, cap_bits(idx.len(), o.shape().log_len()), tr);
}

/// A caller's fold of group 0's columns: from the table of column weights, the weighted sum of the columns.
pub type Fold<'a> = &'a (dyn Fn(&[E]) -> Buf<E8> + Sync);
/// Runs the opening of specs/aggregate-inner-proof.md, section 9, on the groups of `data`, for the inner
/// hash. With `tail = (b, t)`, group 0's values at positions whose low `b` bits are `t` or more equal the
/// value with all low `b` bits set. Commitments then skip repeated work, and the proof is the same. If
/// `fold0` is given, it folds group 0's columns in place of the plain fold.
#[cfg(feature = "wide")]
pub fn open_with_tail(
    p: &Params,
    data: Vec<GroupData>,
    fold0: Option<Fold>,
    mut tail: Option<(usize, usize)>,
    tr: &mut Prover,
) {
    let inner = |g: &Group| Hash::of_level(g.level.into()) == Hash::Keccak12;
    assert!(p.groups.iter().all(inner), "this opening is written for the inner hash only");
    let bs = p.boundaries();
    let base: Vec<Vec<&ProverOracle>> = data.iter().map(|d| d.oracles.clone()).collect();
    let mut groups = p.groups.iter().zip(data);
    let first = groups.next().map(|(g, d)| group_rounds(g, d, tr)).expect("a group");
    // Group 0's fold runs beside the other groups' rounds.
    let others =
        || core::iter::once(None).chain(groups.map(|(g, d)| Some(reduce_group(g, d, None, tr)))).collect();
    let (mut red, Reduced { mut w, mut f }): (Vec<Option<Reduced>>, _) = rayon::join(others, || first(fold0));
    let mut prev: Option<ProverOracle> = None;
    for (l, b) in bs.iter().enumerate() {
        (w, f, prev) = in_pool(|| {
            let (mut w, mut f) = (w, f);
            let n = 1usize << (b.size - 3);
            let mut len = n;
            if let Some(j) = b.join {
                tail = None;
                let s = red[j].take().unwrap();
                let z = E8::splat(tr.challenge());
                let (mut w2, mut f2) = (Buf::<E8>::pooled(2 * n), Buf::<E8>::pooled(2 * n));
                w2[..n].copy_from_slice(&w[..n]);
                f2[..n].copy_from_slice(&f[..n]);
                f2[n..].copy_from_slice(&s.f[..n]);
                w2[n..].par_iter_mut().zip(&s.w[..n]).for_each(|(o, x)| *o = x.mul(z));
                (w, f, len) = (w2, f2, 2 * n);
            }
            let tot = b.size + b.join.is_some() as usize;
            let mut ood = None;
            let next = if b.last {
                tr.write_list(&to_scalars(&f[..len]));
                None
            } else {
                let v = p.levels[l];
                let o = commit_e8_tail(
                    &f[..len],
                    v.fold,
                    v.log_inv_rate,
                    crate::boolean::merkle::Tag { level: p.groups[0].level, salt: tr.salt(), start: None },
                    tail,
                );
                tr.write_com(&p.commitment(&o, v.queries));
                let x = ood_point(tr.challenge(), tot);
                tr.write(eval_tensor(&f[..len], &x));
                ood = Some(x);
                Some(o)
            };
            tr.grind_nonce(p.pow_at(l));
            let mut pend: Vec<(Vec<&ProverOracle>, usize, usize)> = vec![match &prev {
                None => (base[0].clone(), p.groups[0].queries, 0),
                Some(o) => (vec![o], p.levels[l - 1].queries, 0),
            }];
            if let Some(j) = b.join {
                pend.push((base[j].clone(), p.groups[j].queries, 1));
            }
            let idx = crate::boolean::queries::draw_queries(tr, p.pow_at(l), &p.query_specs(b, l));
            for (x, i) in pend.iter().zip(&idx) {
                for o in &x.0 {
                    open_rows(o, i, tr);
                }
            }
            let mut lam = powers(tr.challenge(), 2 + idx.iter().map(|i| i.len()).sum::<usize>());
            let mut at = 2;
            // Query `q` of `T` takes the power `T + 1 - q` of the challenge, as the verifier sums.
            lam[2..].reverse();
            let mut msg = None;
            if b.join.is_none() {
                msg = add_query_rows(
                    &mut w[..n],
                    b.size,
                    pend[0].0[0].shape().log_inv_rate,
                    &idx[0],
                    &lam[at..],
                    Some((ood.as_ref().map(|x| (&x[..], lam[1])), &f[..n])),
                );
            } else {
                if let Some(x) = ood {
                    add_tensor(&mut w[..len], &x, lam[1]);
                }
                for (x, i) in pend.iter().zip(&idx) {
                    add_query_rows(
                        &mut w[x.2 * n..(x.2 + 1) * n],
                        b.size,
                        x.0[0].shape().log_inv_rate,
                        i,
                        &lam[at..at + i.len()],
                        None,
                    );
                    at += i.len();
                }
            }
            drop(pend);
            drop(prev);
            bind_top(&mut w, &mut f, len, b.rounds, msg, tr);
            (w, f, next)
        });
    }
}
/// Runs `rounds` rounds on the top variables of the first `len` blocks of `w` and `f`, then on scalars.
/// `msg` is the first round's message, if it is known.
fn bind_top(
    w: &mut [E8],
    f: &mut [E8],
    mut len: usize,
    rounds: usize,
    mut msg: Option<(E, E)>,
    tr: &mut Prover,
) {
    let mut left = rounds;
    while left > 0 && len >= 2 {
        let (g0, g2) = msg.take().unwrap_or_else(|| round_eval(&w[..len], &f[..len]));
        tr.write(g0);
        tr.write(g2);
        let r = tr.challenge();
        left -= 1;
        if left > 0 && len >= 4 {
            msg = Some(fold_and_eval(&mut w[..len], &mut f[..len], r));
        } else {
            fold_top(&mut w[..len], &mut f[..len], r);
        }
        len /= 2;
    }
    if left > 0 {
        let (mut ws, mut fs) = (to_scalars(&w[..1]), to_scalars(&f[..1]));
        for _ in 0..left {
            let (g0, g2) = eval_s(&ws, &fs);
            tr.write(g0);
            tr.write(g2);
            let r = tr.challenge();
            fold_s(&mut ws, r);
            fold_s(&mut fs, r);
        }
    }
}
/// Runs the opening on group `g`, which a second, short group may join at the first level. The short table
/// lies at the start of the upper half of a table with one variable more, and zeros fill the rest. The first
/// level leaves out the codewords that hold only such zeros. `draw` gives the positions of each query set
/// from its count of queries and its depth. `grinding` has one entry more than `levels`: the last is for the
/// table sent in the clear.
pub fn open_joined(
    (g, data): (&Group, GroupData),
    short: Option<(&Group, GroupData)>,
    levels: &[Level],
    grinding: &[u32],
    draw: impl Fn(&mut Prover, &[(usize, usize)]) -> Vec<Vec<usize>> + Sync,
    tr: &mut Prover,
) {
    use crate::outer::sha_lanes::frame::LEVEL_0;
    use crate::outer::sha_lanes::frame::tree_level;
    assert!(data.oracles.len() == 1 && grinding.len() == levels.len() + 1);
    let groups = [Some((g, &data)), short.as_ref().map(|(g, d)| (*g, d))];
    // A query set is an oracle, its count of queries and the first block of its part of the table.
    let mut first = vec![];
    for (k, (h, d)) in groups.into_iter().flatten().enumerate() {
        assert!(d.oracles.len() == 1 && h.log_msg >= 3 && h.log_msg <= g.log_msg);
        let held = d.oracles[0].shape().log_msg == h.log_msg;
        assert!(held, "the oracle must have its group's rows");
        assert!(crate::outer::sha_lanes::Tree::of_level(h.level).is_some());
        let same = tree_level(tr.sponge().level as u32, 0) == tree_level(h.level, 0);
        assert!(same, "the transcript and the trees name different classes");
        first.push((d.oracles[0], h.queries, k << (g.log_msg - 3)))
    }
    let Reduced { mut w, mut f } = reduce_group(g, data, None, tr);
    let (mut size, mut listed) = (g.log_msg, usize::MAX);
    if let Some((h, d)) = short {
        let fold = levels.first().map_or(0, |v| v.fold);
        let fits = fold >= 1 && h.log_msg + fold > size;
        assert!(fits, "the short block must fill whole codewords of the first level");
        let s = reduce_group(h, d, None, tr);
        let z = E8::splat(tr.challenge());
        let (n, m) = (1usize << (size - 3), 1usize << (h.log_msg - 3));
        let (mut w2, mut f2) = (Buf::pooled_zeroed(2 * n), Buf::pooled_zeroed(2 * n));
        w2[..n].copy_from_slice(&w[..n]);
        f2[..n].copy_from_slice(&f[..n]);
        f2[n..n + m].copy_from_slice(&s.f[..m]);
        let scaled = w2[n..n + m].par_iter_mut().zip(&s.w[..m]);
        scaled.for_each(|(o, x)| *o = x.mul(z));
        listed = (1 << (fold - 1)) + (1 << (h.log_msg + fold - size - 1));
        (w, f, size) = (w2, f2, size + 1)
    }
    let mut prev = None::<ProverOracle>;
    for (l, bits) in grinding.iter().enumerate() {
        let level = levels.get(l);
        assert!(size >= 3 && level.is_none_or(|v| v.fold <= size));
        prev = in_pool(|| {
            let n = 1usize << (size - 3);
            let (mut next, mut outside) = (None, None);
            if let Some(v) = level {
                let word = tree_level(g.level, LEVEL_0 + l as u8);
                let tag = crate::boolean::merkle::Tag { start: tr.sponge().tree_start(), ..word.into() };
                let o = commit_e8_banded(&f[..n], v.fold, listed, v.log_inv_rate, tag);
                tr.write_words(&o.root[..crate::boolean::merkle::digest_words(word)]);
                let x = ood_point(tr.challenge(), size);
                tr.write(eval_tensor(&f[..n], &x));
                (next, outside) = (Some(o), Some(x))
            } else {
                tr.write_list(&to_scalars(&f[..n]))
            }
            tr.grind(*bits);
            let sets = match &prev {
                Some(o) => &[(o, levels[l - 1].queries, 0)][..],
                None => &first,
            };
            let counts: Vec<_> = sets.iter().map(|s| (s.1, s.0.shape().log_len())).collect();
            let at = draw(tr, &counts);
            for (s, at) in sets.iter().zip(&at) {
                s.0.open_dedup(at, tr);
            }
            let mut gamma = powers(tr.challenge(), 2 + at.iter().map(Vec::len).sum::<usize>());
            // Query `q` of `T` takes the power `T + 1 - q` of the challenge, as the verifier sums.
            gamma[2..].reverse();
            let outside = outside.as_ref().map(|x| (&x[..], gamma[1]));
            let (mut msg, mut rest) = (None, &gamma[2..]);
            for (s, at) in sets.iter().zip(&at) {
                let OracleShape { log_msg, log_inv_rate, .. } = s.0.shape();
                // A set over the whole table also takes the `Ood` term and the first round's message.
                let also = (log_msg == size).then_some((outside, &f[..n]));
                let part = &mut w[s.2..][..1 << (log_msg - 3)];
                msg = add_query_rows(part, log_msg, log_inv_rate, at, &rest[..at.len()], also);
                rest = &rest[at.len()..]
            }
            if let (Some((x, scale)), [_, _]) = (outside, sets) {
                add_tensor(&mut w[..n], x, scale)
            }
            let rounds = level.map_or(size, |v| v.fold);
            bind_top(&mut w, &mut f, n, rounds, msg, tr);
            next
        });
        if let Some(v) = level {
            (size, listed) = (size - v.fold, usize::MAX)
        }
    }
}

#[cfg(feature = "wide")]
pub mod params;
#[cfg(test)]
mod tests;
