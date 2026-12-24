//! The opening of the inner proof (aggregate-inner-proof.md, section 9), generic over the context. Each group
//! of oracles is batched and ring-switched alone; group 1 joins the running table at the boundary that the
//! schedule names; then each boundary's queries and out-of-domain sample, and the final evaluation, close the
//! claim.
//!
//! The whole transcript is read first. Each set of queries then runs one Horner sum over its values and
//! terms, and all groups share one ladder of square roots.

use crate::boolean::opening::Claim;
use crate::boolean::opening::Group;
use crate::boolean::opening::GroupClaims;
use crate::boolean::opening::Params;
use crate::boolean::opening::Weights;
use crate::boolean::opening::cap_bits;
use crate::boolean::queries::query_positions;
use crate::outer::context::Ctx;
use crate::outer::keccak::HW;
use crate::outer::linear_check::Hx;
use crate::outer::linear_check::horner;
use crate::outer::linear_check::rs_target;
use crate::outer::opening::DOMS;
use crate::outer::opening::Opened;
use crate::outer::opening::QuerySet;
use crate::outer::opening::Round;
use crate::outer::opening::bind_index;
use crate::outer::opening::cap_order;
use crate::outer::opening::check_queries;
use crate::outer::opening::eq_tab_scaled;
use crate::outer::opening::eq_wires;
use crate::outer::opening::fold_list_with;
use crate::outer::opening::next_claim;
use crate::outer::opening::read_round;
use crate::outer::params::index_width;
use crate::outer::rounds::plain;
use crate::outer::transcript::Verifier;
mod groups;
use groups::ladders;
use groups::low;
use groups::reduce;

/// What the transcript gives at one boundary.
struct At<'a, V> {
    /// The join's challenge zj, at the boundary where group 1 joins.
    z: Option<V>,
    /// The out-of-domain sample (zd, vd) of the level's commitment; none at the last level.
    ood: Option<(V, V)>,
    /// The words from which the queries' positions come.
    words: Vec<V>,
    /// The challenge gq that batches the boundary's values.
    gamma: V,
    /// The query sets: the running table's, then the joining group's with its number.
    sets: Vec<(Option<usize>, QuerySet<'a, V>)>,
    /// The index of the boundary's first round among all rounds.
    first: usize,
}

/// Checks the claims of all groups. The caller has absorbed each cap as sent, has fixed each claim by the
/// transcript or by rows on a path to an absorbed cap, and compares the words read with the proof's length.
pub fn verify<'a, C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<'a, C>,
    p: &Params,
    groups: &[GroupClaims<C::V, Vec<C::V>>],
) {
    assert!(
        groups.len() == p.groups.len()
            && groups.iter().zip(&p.groups).all(|(x, g)| x.coms.len() == g.oracles.len())
    );
    let bs = p.boundaries();
    // The level is the trees' tag: at 2^16 or above, its high bits would enter the domain bits of their
    // hashes.
    assert!(u64::from(p.groups[0].level) < crate::outer::hash::TAG_BOUND, "the level is a tag below 2^16");
    let tag = c.ck(p.groups[0].level as u64);
    assert!(p.groups.iter().all(|g| g.level == p.groups[0].level));
    let red = c.each("group", groups.len(), |c, j| reduce(c, tr, &p.groups[j], &groups[j]));
    let digests = |w: &[C::V]| -> Vec<[C::V; HW]> {
        cap_order(&w.chunks(HW).map(|d| core::array::from_fn(|i| d[i].clone())).collect::<Vec<_>>())
    };
    // The transcript, boundary by boundary: commitments, grinding, the queries' words and the rounds.
    let mut ms: Vec<Round<C::V>> = Vec::new();
    let mut fin: Vec<C::V> = Vec::new();
    let mut prev: Option<Vec<[C::V; HW]>> = None;
    let mut ats: Vec<At<'a, C::V>> = c.each("level", bs.len(), |c, l| {
        let b = &bs[l];
        let (z, tot) = (b.join.map(|_| tr.chal(c)), b.size + b.join.is_some() as usize);
        let (mut next, mut ood) = (None, None);
        if b.last {
            fin = tr.read_list(c, 1 << tot)
        } else {
            let words = p.com_words(&p.level_shape(b, l), p.levels[l].queries);
            next = Some(cap_order(&tr.read_digests(c, words / HW)));
            let z = tr.chal(c);
            ood = Some((z, tr.read_e(c)))
        }
        tr.grind(c, p.pow_at(l) as usize);
        let specs = p.query_specs(b, l);
        let words: Vec<C::V> =
            (0..index_width(specs.iter().map(|s| s.count).sum())).map(|_| tr.chal_k(c)).collect();
        let gamma = tr.chal(c);
        let xs = query_positions(&specs, &words.iter().map(|w| c.valk(w)).collect::<Vec<_>>());
        let from: Vec<Option<usize>> = [(l == 0).then_some(0)].into_iter().chain(b.join.map(Some)).collect();
        let sets = from
            .into_iter()
            .zip(specs.iter().zip(xs))
            .map(|(j, (sp, xs))| {
                let shapes: Vec<_> = match j {
                    Some(j) => (0..p.groups[j].oracles.len())
                        .map(|o| {
                            (p.groups[j].shape(o), digests(&groups[j].coms[o]), p.groups[j].oracles[o][0])
                        })
                        .collect(),
                    None => vec![(p.level_shape(&bs[l - 1], l - 1), prev.take().unwrap(), 0)],
                };
                let (t, capb) = (shapes[0].0.tree(), cap_bits(sp.count, sp.depth));
                let steps = vec![1; sp.depth - capb];
                assert!(sp.count.ilog2() as usize <= capb, "more queries than rows");
                let sib = t.path_words(capb);
                let trees = shapes
                    .into_iter()
                    .map(|(s, cap, col0)| Opened {
                        wd: s.ncols,
                        cap,
                        paths: tr.hint_slice((s.ncols + sib) * sp.count),
                        col0,
                        weights: None,
                    })
                    .collect();
                let fam = (0..usize::BITS as usize).rev().filter(|f| sp.count >> f & 1 == 1).collect();
                (
                    j,
                    QuerySet {
                        tag: tag.clone(),
                        doms: DOMS,
                        n: b.size,
                        depth: sp.depth,
                        capb,
                        steps,
                        fam,
                        xs,
                        words: j.is_some(),
                        trees,
                    },
                )
            })
            .collect();
        let first = ms.len();
        ms.extend(c.each("round", b.rounds, |c, _| read_round(c, tr)));
        prev = next;
        At { z, ood, words, gamma, sets, first }
    });
    // Each challenge is fixed once, in a table that the later checks read.
    let all: Vec<&C::V> = ms.iter().map(|m| &m.r).chain(red.iter().flat_map(|r| &r.col)).collect();
    let mut tab = c.each("challenges", all.len(), |c, k| c.fix(all[k]));
    let cols: Vec<Vec<C::V>> = {
        let mut t = tab.split_off(ms.len()).into_iter();
        red.iter().map(|r| t.by_ref().take(r.col.len()).collect()).collect()
    };
    // A group with an oracle whose columns are no aligned range takes one weight a column.
    let loose: Vec<bool> = p
        .groups
        .iter()
        .map(|g| {
            let l = 1usize << g.kappa.min(4);
            g.oracles.iter().any(|o| {
                !(o.windows(2).all(|w| w[1] == w[0] + 1) && (o[0] % l == 0 || o[0] % l + o.len() <= l))
            })
        })
        .collect();
    for (j, g) in p.groups.iter().enumerate().filter(|x| loose[x.0]) {
        let t = c.scope("column weights", |c| eq_wires(c, &cols[j], 1 << g.kappa));
        let s = ats.iter_mut().flat_map(|a| &mut a.sets).find(|s| s.0 == Some(j)).unwrap();
        for (o, ids) in s.1.trees.iter_mut().zip(&g.oracles) {
            o.weights = Some(ids.iter().map(|&i| t[i].clone()).collect())
        }
    }
    let ats = ats;
    // A join's first round binds the variable that tells its two blocks apart; pt holds the other challenges,
    // last first.
    let top = |l: usize| bs[l].join.map(|_| tab[ats[l].first].clone());
    let pt: Vec<C::V> = (0..ms.len())
        .rev()
        .filter(|&j| !ats.iter().any(|a| a.z.is_some() && a.first == j))
        .map(|j| tab[j].clone())
        .collect();
    assert_eq!(pt.len(), bs[0].size);
    let drawn = |l: usize| -> Vec<C::V> {
        tab[ats[l].first..ats[l].first + bs[l].rounds].iter().rev().cloned().collect()
    };
    let folds: Vec<(usize, usize, Vec<C::V>)> = ats
        .iter()
        .enumerate()
        .flat_map(|(l, a)| a.sets.iter().enumerate().map(move |(k, s)| (l, k, s.0)))
        .map(|(l, k, j)| {
            (
                l,
                k,
                match j {
                    Some(j) => cols[j].clone(),
                    None => drawn(l - 1),
                },
            )
        })
        .collect();
    let last = drawn(bs.len() - 1);
    let los = c.each("low table", folds.len() + 1, |c, i| low(c, folds.get(i).map_or(&last, |f| &f.2)));
    let gv = c.scope("last polynomial", |c| fold_list_with(c, &fin, &last, &los[folds.len()]));
    let q: Vec<C::V> = c.each("inverse", pt.len(), |c, b| {
        let i = c.inv(&pt[b]);
        c.add(&i, &c.one())
    });
    // A value added to the claim at boundary l reaches the end times all later challenges, and a query's term
    // has the factor 1 + top where it lies in block 0 of a join. So d is gv times the product of 1 + 1/top
    // over those joins, and after[l] the product of 1 + top over the joins at l and after it.
    // Section 9 requires the first challenge of a join to differ from 1 and every challenge to be nonzero.
    // The inverse of top refuses top = 0, and the inverse of 1 + 1/top refuses top = 1.
    let (mut d, mut after, mut qt) =
        (vec![(gv.clone(), c.inv(&gv))], vec![None::<C::V>; bs.len() + 1], vec![None; bs.len()]);
    let mut ds: Vec<Vec<(C::V, C::V)>> = vec![Vec::new(); bs.len()];
    for l in (0..bs.len()).rev() {
        let cur = d[0].clone();
        after[l] = after[l + 1].clone();
        match top(l) {
            Some(t) => {
                let (i, t1) = (c.inv(&t), c.add(&t, &c.one()));
                let x = c.add(&i, &c.one());
                let ix = c.inv(&x);
                d = vec![(c.mul(&cur.0, &x), c.mul(&cur.1, &ix))];
                after[l] = Some(match &after[l + 1] {
                    Some(a) => c.mul(a, &t1),
                    None => t1,
                });
                qt[l] = Some(x);
                ds[l] = vec![d[0].clone(), cur];
            }
            _ => ds[l] = vec![cur],
        }
    }
    let scaled = |c: &mut C, v: C::V, by: &Option<C::V>| match by {
        Some(a) => c.mul(&v, a),
        None => v,
    };
    let (mut w, mut fi) = (c.zero(), 0);
    // Each boundary's check of its queries and its sample, as the value that the claim takes on where its
    // rounds begin.
    let adds: Vec<C::V> = c.each("level check", bs.len(), |c, l| {
        let (a, mut u, mut fields, mut widths, mut fixed) =
            (&ats[l], c.zero(), Vec::new(), Vec::new(), Vec::new());
        c.each("set", a.sets.len(), |c, k| {
            let (s, r) = (&a.sets[k].1, &folds[fi].2);
            let hi = if a.sets[k].0.is_some_and(|j| loose[j]) {
                vec![ds[l][k].1.clone()]
            } else {
                eq_tab_scaled(c, Some(&ds[l][k].1), &r[r.len().min(4)..])
            };
            // The sum goes on in the joining group's terms.
            if k == 1 {
                u = c.mul(&u, qt[l].as_ref().unwrap())
            }
            let (x, f) = check_queries(c, s, &los[fi], &hi, &q, &a.gamma, u.clone());
            let (wi, fx) = s.fixed();
            u = x;
            fields.extend(f);
            widths.extend(wi);
            fixed.extend(fx);
            fi += 1;
        });
        bind_index(c, &a.words, &fields, &widths, &fixed);
        // gamma (v + d (Tz + gamma u)): the sample's weight is the tensor of (1, z^(2^k)), a query's form
        // with z for the query's point.
        let mut s = c.mul(&u, &a.gamma);
        if let Some((z, _)) = &a.ood {
            let own: Vec<&C::V> = q[..bs[l].size].iter().chain(&qt[l]).collect();
            let (n, mut zs) = (own.len(), vec![z.clone()]);
            let mut e = c.add(z, own[n - 1]);
            // Straight code, not a loop: these rows read the table of q.
            c.scope("sample", |c| {
                for k in 0..n - 1 {
                    let x = c.sq(&zs[k]);
                    let f = c.add(&x, own[n - 2 - k]);
                    e = c.mul(&e, &f);
                    zs.push(x)
                }
            });
            s = c.add(&s, &e);
        }
        let mut s = c.mul(&ds[l][a.sets.len() - 1].0, &s);
        if let Some((_, v)) = &a.ood {
            s = c.add(&s, v)
        }
        let s = c.mul(&s, &a.gamma);
        match (&a.z, bs[l].join) {
            (Some(z), Some(j)) => {
                let v = c.mul(z, &red[j].h);
                c.add(&s, &v)
            }
            _ => s,
        }
    });
    // The claim through all rounds, with each boundary's value added where its rounds begin.
    let mut t = red[0].h.clone();
    assert!(bs.iter().all(|b| b.rounds >= 1));
    c.each("claim", ms.len(), |c, j| {
        if let Some(l) = ats.iter().position(|a| a.first == j) {
            t = c.add(&t, &adds[l])
        }
        t = next_claim(c, &t, &ms[j]);
    });
    // The ring switch's weights: group 0 lies in block 0 of every join, group j in block 1 of its own join
    // and in block 0 of later ones.
    let ring = ladders(c, &red, &pt, &cols);
    for (j, a) in ring.into_iter().enumerate() {
        let v = match bs.iter().position(|b| b.join == Some(j)) {
            None => scaled(c, a, &after[0]),
            Some(l) => {
                let x = c.prod(&[a, ats[l].z.clone().unwrap(), top(l).unwrap()]);
                scaled(c, x, &after[l + 1])
            }
        };
        w = c.add(&w, &v);
    }
    c.assert_mul(&w, &gv, &t, "final evaluation");
}
