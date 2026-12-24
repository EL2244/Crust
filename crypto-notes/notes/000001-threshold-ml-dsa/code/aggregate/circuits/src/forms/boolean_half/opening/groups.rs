//! Each group of the opening before the first boundary (aggregate-inner-proof.md, section 9): its claims
//! batched with u, its bits checked against the slice that the prover sends, its rows and columns bound by
//! plain rounds, and the ring switch. Also the ring switch's weights of all groups at their points, with one
//! ladder of square roots for every challenge.

use super::*;

/// A group after its ring switch and column rounds.
pub(super) struct Reduced<V> {
    /// The claim h_grp in hand.
    pub(super) h: V,
    /// The point of the group's slices: its rows, then its columns.
    pub(super) rho: Vec<V>,
    /// The ring switch's challenges ch_0 and ch_1.
    pub(super) ch: Vec<V>,
    /// The column challenges cp.
    pub(super) col: Vec<V>,
}
/// sum_t u^t x[t], by Horner's rule from the last term.
pub(super) fn batch<C: Ctx>(c: &mut C, u: &C::V, x: &[C::V]) -> C::V {
    let mut s = x[x.len() - 1].clone();
    c.each("group claim batch", x.len() - 1, |c, i| {
        let v = &x[x.len() - 2 - i];
        let o = c.hint_e(c.val(&s) * c.val(u) + c.val(v));
        let rhs = c.add(&o, v);
        c.assert_mul(&s, u, &rhs, "horner");
        s = o;
    });
    s
}
/// The eq table of the first four coordinates of r, or of all of them if there are fewer.
pub(super) fn low<C: Ctx>(c: &mut C, r: &[C::V]) -> Vec<C::V> {
    let b = r.len().min(4);
    eq_wires(c, &r[..b], 1 << b)
}
/// A group's claims up to its column rounds. An aligned group (one claim, eq weights on its columns) reads
/// its slice at once. Any other group binds its rows, columns and bits by plain rounds first, and checks the
/// claims' weights at that point.
pub(super) fn reduce<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    g: &Group,
    gc: &GroupClaims<C::V, Vec<C::V>>,
) -> Reduced<C::V> {
    let (cl, n): (&[Claim<C::V>], usize) = (gc.claims, gc.claims.len());
    let ok = |w: &Weights<C::V>, k: usize| match w {
        Weights::Eq(p) => p.len() == k,
        Weights::Table(t) => t.len() == 1 << k,
    };
    assert!(
        (1..=crate::boolean::setup::MAX_CLAIMS).contains(&n)
            && (n == 1 || !gc.aligned && gc.shared == 0)
            && cl.iter().all(|x| ok(&x.w_col, g.kappa) && ok(&x.w_bit, 6) && x.p_row.len() == g.log_msg),
        "claim shapes"
    );
    let u = tr.chal(c);
    let mut h = batch(c, &u, &cl.iter().map(|x| x.value.clone()).collect::<Vec<_>>());
    let (rho, s) = if gc.aligned {
        let Weights::Eq(pc) = &cl[0].w_col else { panic!("an aligned claim has eq weights on its columns") };
        let s = tr.read_list(c, 64);
        let a = match &cl[0].w_bit {
            Weights::Eq(p) => {
                let lo = low(c, p);
                fold_list_with(c, &s, p, &lo)
            }
            Weights::Table(t) => c.dot(&s, t),
        };
        c.assert_eq(&a, &h, "ring switch");
        ([&cl[0].p_row[..], pc].concat(), s)
    } else {
        let pr = if n > 1 { plain(c, tr, "plain", &mut h, g.log_msg) } else { cl[0].p_row.clone() };
        let pc = plain(c, tr, "plain", &mut h, g.kappa);
        let ps = plain(c, tr, "plain", &mut h, 6);
        let s = tr.read_list(c, 64);
        let los = c.each("low table", 2, |c, i| low(c, if i == 0 { &ps } else { &pc }));
        let f = fold_list_with(c, &s, &ps, &los[0]);
        // Tables claim by claim; eq weights coordinate by coordinate in the order of the rounds, all claims
        // in one step.
        let mut a: Vec<Option<C::V>> = c.each("group claim table", n, |c, t| {
            let x: Vec<C::V> = [(&cl[t].w_col, &pc, &los[1]), (&cl[t].w_bit, &ps, &los[0])]
                .into_iter()
                .filter_map(|(w, r, lo)| match w {
                    Weights::Table(v) => Some(fold_list_with(c, v, r, lo)),
                    _ => None,
                })
                .collect();
            (!x.is_empty()).then(|| c.prod(&x))
        });
        let eqs = |w: &Weights<C::V>| match w {
            Weights::Eq(p) => Some(p.clone()),
            _ => None,
        };
        let pts: [(_, Vec<Option<_>>); 3] = [
            (&pr, cl.iter().map(|x| (n > 1).then(|| x.p_row.clone())).collect()),
            (&pc, cl.iter().map(|x| eqs(&x.w_col)).collect()),
            (&ps, cl.iter().map(|x| eqs(&x.w_bit)).collect()),
        ];
        for (r, own) in &pts {
            c.each("group claim eq", r.len(), |c, i| {
                for (a, p) in a.iter_mut().zip(own) {
                    let (k, Some(p)) = (r.len() - 1 - i, p) else {
                        continue;
                    };
                    let f = c.eq1(&p[k], &r[k]);
                    *a = Some(match a {
                        Some(x) => c.mul(x, &f),
                        None => f,
                    });
                }
            });
        }
        let a: Vec<C::V> = a.into_iter().map(|x| x.unwrap()).collect();
        let w = batch(c, &u, &a);
        c.assert_mul(&w, &f, &h, "alignment");
        ([pr, pc].concat(), s)
    };
    let (ch, mut h) = c.scope("ring", |c| {
        let ch = tr.chals(c, 2);
        let t = rs_target(c, &ch, &s);
        (ch, t)
    });
    let col = plain(c, tr, "plain", &mut h, g.kappa);
    Reduced { h, rho, ch, col }
}
/// The ring switch's weight of each group at its point: group j's coordinates are p[..its rows], then its
/// column challenges. The roots sqrt^i(1 + x) are made once for each challenge x, whichever groups read it.
pub(super) fn ladders<C: Ctx>(c: &mut C, red: &[Reduced<C::V>], p: &[C::V], cols: &[Vec<C::V>]) -> Vec<C::V> {
    c.scope("ladder", |c| {
        let mut s: Vec<C::V> = p.iter().chain(cols.iter().flatten()).map(|x| c.add(x, &c.one())).collect();
        let mut at = p.len();
        let ids: Vec<Vec<usize>> = red
            .iter()
            .map(|r| {
                let (m, a) = (r.rho.len() - r.col.len(), at);
                at += r.col.len();
                (0..m).chain(a..at).collect()
            })
            .collect();
        let all: Vec<&C::V> = red.iter().flat_map(|r| &r.rho).collect();
        let mut tab = c.each("point", all.len(), |c, k| c.fix(all[k])).into_iter();
        let rho: Vec<Vec<C::V>> = red.iter().map(|r| tab.by_ref().take(r.rho.len()).collect()).collect();
        let terms = |c: &mut C, s: &[C::V]| -> Vec<Hx<C::V>> {
            ids.iter()
                .zip(&rho)
                .map(|(id, r)| {
                    let f: Vec<C::V> = id.iter().zip(r).map(|(&k, x)| c.add(&s[k], x)).collect();
                    let pr = c.prod(&f[..f.len() - 1]);
                    Hx::Prod(pr, f[f.len() - 1].clone())
                })
                .collect()
        };
        let mut x: Vec<Vec<Hx<C::V>>> = terms(c, &s).into_iter().map(|t| vec![t]).collect();
        c.each("step", 63, |c, _| {
            let prev = core::mem::take(&mut s);
            s = c.each("k", prev.len(), |c, k| {
                let r = c.hint_e(crate::outer::bit_claim::sqrt_fast(c.val(&prev[k])));
                c.assert_mul(&r, &r, &prev[k], "square root");
                r
            });
            for (o, t) in x.iter_mut().zip(terms(c, &s)) {
                o.push(t)
            }
        });
        c.each("group", red.len(), |c, j| horner(c, &red[j].ch, &x[j]))
    })
}
