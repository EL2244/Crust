//! `Open` of the inner format.
use super::super::context::Ctx;
use super::super::transcript::Verifier;
use super::*;
use crate::outer::field::*;
use crate::outer::keccak::HW;
use crate::outer::ntt::tables;

pub(super) struct Lv<'a, V> {
    pub(super) n: usize,
    pub(super) cap: Vec<[V; HW]>,
    pub(super) ood: Option<(V, V)>,
    pub(super) words: Vec<V>,
    pub(super) gamma: V,
    pub(super) xs: Vec<usize>,
    pub(super) paths: &'a [u64],
}
pub(super) struct Qv<V> {
    pub(super) bits: Vec<V>,
    pub(super) cur: Vec<[V; HW]>,
    pub(super) parts: Vec<(usize, V)>,
}
/// A tree that a set of queries opens.
pub struct Opened<'a, V> {
    /// Words of a row.
    pub wd: usize,
    /// The cap, by index.
    pub cap: Vec<[V; HW]>,
    /// For each query its row, then its siblings.
    pub paths: &'a [u64],
    /// The number of its first column among those that the fold weighs.
    pub col0: usize,
    /// A weight for each column, where the columns are no aligned range.
    pub weights: Option<Vec<V>>,
}
/// Queries into one or more trees of one shape.
pub struct QuerySet<'a, V> {
    /// The trees' tag.
    pub tag: V,
    /// The domains of rows and nodes.
    pub doms: [u64; 2],
    /// Variables of the code's messages.
    pub n: usize,
    /// The trees' depth.
    pub depth: usize,
    /// The cap has `2^capb` digests.
    pub capb: usize,
    /// The index bits that each step of a path uses.
    pub steps: Vec<usize>,
    /// The families of queries.
    pub fam: Vec<usize>,
    /// The rows queried, as values for the witness.
    pub xs: Vec<usize>,
    /// Whether rows hold words rather than elements.
    pub words: bool,
    /// The trees.
    pub trees: Vec<Opened<'a, V>>,
}
impl<V> QuerySet<'_, V> {
    /// The family and the top bits of each query.
    pub fn strata(&self) -> Vec<(usize, usize)> {
        self.fam.iter().flat_map(|&f| (0..1usize << f).map(move |j| (f, rev(j, f)))).collect()
    }
    /// The free bits of each query, and the value of the bits above them.
    pub fn fixed(&self) -> (Vec<usize>, Vec<usize>) {
        self.strata().iter().map(|&(f, top)| (self.depth - f, top << (self.depth - f))).unzip()
    }
}
/// Checks the paths, and continues the sum `u = gamma u + T_q + fold of row q`, with `T_q = prod_(b<n) (q_b +
/// cm(x_q >> b))`. It returns the sum and the index fields, which the caller ties to the drawn words.
pub fn check_queries<C: Ctx>(
    c: &mut C,
    s: &QuerySet<C::V>,
    lo: &[C::V],
    hi: &[C::V],
    q: &[C::V],
    gamma: &C::V,
    mut u: C::V,
) -> (C::V, Vec<Vec<C::V>>) {
    let (fams, n, depth, ll) = (s.strata(), s.n, s.depth, lo.len().next_power_of_two());
    let sib = s.steps.iter().map(|e| ((1 << e) - 1) * HW).sum::<usize>();
    assert!(
        n >= 2 && ll <= 16 && fams.len() == s.xs.len() && s.steps.iter().sum::<usize>() + s.capb == depth
    );
    assert!(
        s.trees.iter().all(|t| t.cap.len() == 1 << s.capb)
            && s.trees.iter().all(|t| if let Some(w) = &t.weights {
                s.words && w.len() == t.wd
            } else if s.words {
                t.col0 % ll == 0 && (ll == 16 || t.wd <= ll) || t.col0 % ll + t.wd <= ll
            } else {
                t.col0 == 0 && s.trees.len() == 1
            })
    );
    let zero = vec![0u64; s.trees.iter().map(|t| t.wd + sib).max().unwrap()];
    let qs: Vec<Qv<C::V>> = c.par_each("query", fams.len(), |c, j| {
        let x = s.xs[j];
        let (mut bits, mut sels, mut cur, mut parts) = (Vec::new(), None, Vec::new(), Vec::new());
        for t in &s.trees {
            let row: Vec<C::V> = {
                let per = t.wd + sib;
                let path = t.paths.get(per * j..per * (j + 1)).unwrap_or(&zero[..per]);
                let (row, b, se, d) =
                    climb_path_sel(c, &s.tag, s.doms, t.wd, &s.steps, x, path, sels.as_deref(), |c, k, w| {
                        if s.words {
                            let at = t.col0 + super::super::hash::MSG * k;
                            parts.push(match &t.weights {
                                Some(v) => (0, c.dot(w, &v[at - t.col0..at - t.col0 + w.len()])),
                                None => (at / ll, c.dot(w, &lo[at % ll..at % ll + w.len()])),
                            })
                        }
                    });
                if sels.is_none() {
                    // The bits that name the cap's entry are words too, so that no row of a query holds a
                    // constant that depends on its index. bind_index ties them later.
                    let top: Vec<C::V> = (b.len()..depth).map(|k| c.hint_k((x >> k & 1) as u64)).collect();
                    c.assert_bits(&top);
                    (bits, sels) = ([b, top].concat(), Some(se));
                }
                cur.push(d);
                if s.words {
                    continue;
                }
                row
            };
            let row: Vec<C::V> = row.chunks(ED).map(|w| c.join(w)).collect();
            let at = t.col0;
            parts.extend(c.each("part", row.len().div_ceil(ll), |c, a| {
                let r = &row[a * ll..row.len().min((a + 1) * ll)];
                (at / ll + a, c.dot(r, &lo[at % ll..at % ll + r.len()]))
            }));
        }
        Qv { bits, cur, parts }
    });
    {
        let mut q0 = 0;
        c.each("family", s.fam.len(), |c, fi| {
            let (f, k, h) = (s.fam[fi], s.capb - s.fam[fi], depth - s.capb);
            c.par_each("cap", 1 << f, |c, j| {
                let (v, top) = (&qs[q0 + j], fams[q0 + j].1);
                let sel = selectors(c, &v.bits[h..h + k]);
                for (t, d) in s.trees.iter().zip(&v.cur) {
                    selected(c, k, &sel, &t.cap[top << k..(top + 1) << k], d, "merkle cap")
                }
            });
            q0 += 1 << f;
        });
    }
    let basis = &tables().basis;
    let fields = c.each("batch", qs.len(), |c, j| {
        let (v, bits) = (&qs[j], &qs[j].bits);
        let field = index_fields(c, bits);
        let y = |c: &C, b: usize| c.add(&q[b], &c.comb_k(&bits[b..], basis));
        let mut pr = y(c, 0);
        for b in 1..n - 1 {
            let f = y(c, b);
            pr = c.mul(&pr, &f)
        }
        let top = y(c, n - 1);
        let a: Vec<C::V> =
            [gamma, &pr].into_iter().chain(v.parts.iter().map(|p| &hi[p.0])).cloned().collect();
        let b: Vec<C::V> = [&u, &top].into_iter().chain(v.parts.iter().map(|p| &p.1)).cloned().collect();
        u = c.dot(&a, &b);
        field
    });
    (u, fields)
}

/// Verifies `t = sum_y w0(y) W(y)`. `om0` gives `w0` at the final point. The caller has bounded the tags, and
/// compares the words read with the proof's length.
///
/// The last check is rearranged so that a query's value and its weight share one sum. With `gp` the extension
/// of `G` at `p`, level `i` adds `gamma v + gamma^2 gp u` to the claim, where `u` sums `T_q + val_q / gp` and
/// `T_q = prod_b (1 + 1/p_b + cm(x_q >> b))`. The last level has no sample and adds `gamma gp u`.
#[allow(clippy::too_many_arguments)]
pub fn verify_open<'a, C: Ctx>(
    p: &Params,
    c: &mut C,
    tr: &mut Verifier<'a, C>,
    cap: Vec<[C::V; HW]>,
    tag0: &C::V,
    doms0: [u64; 2],
    target: &C::V,
    om0: impl FnOnce(&mut C, &mut Verifier<'a, C>, &[C::V]) -> C::V,
) {
    p.check();
    assert!(!p.last(), "a proof in the inner format");
    // A tag of 2^16 or more would reach the domain's bits. A circuit bounds its tags by rows.
    if C::NATIVE {
        let bad = |c: &C, x: &C::V| {
            let v = c.val(x);
            !v.is_k() || v.0[0] >= super::super::hash::TAG_BOUND
        };
        if bad(c, tag0) || bad(c, &tr.tag) {
            c.assert_zero(&c.one(), "tag");
        }
    }
    assert_eq!(cap.len(), 1 << p.capb(0));
    let (tag, nl) = (tr.tag.clone(), p.levels.len());
    let tree = |i: usize| if i == 0 { (tag0, doms0) } else { (&tag, DOMS) };
    let steps: Vec<Vec<usize>> = (0..nl).map(|i| vec![1; p.depth(i) - p.capb(i)]).collect();
    let per = |i: usize| p.leaf_words(i) + steps[i].iter().map(|s| ((1 << s) - 1) * HW).sum::<usize>();
    let (mut ms, mut g, mut cap): (Vec<Round<C::V>>, Vec<C::V>, _) = (Vec::new(), Vec::new(), cap);
    let lvs: Vec<Lv<'a, C::V>> = c.each("level", nl, |c, i| {
        let (l, n) = (&p.levels[i], p.n_after(i));
        ms.extend(c.each("round", l.k, |c, _| read_round(c, tr)));
        let (mut next, mut ood) = (Vec::new(), None);
        if i + 1 < nl {
            next = tr.read_digests(c, 1 << p.capb(i + 1));
            let z = tr.chal(c);
            ood = Some((z, tr.read_e(c)));
        } else {
            g = tr.read_list(c, 1 << n)
        }
        tr.grind(c, l.grind);
        let words: Vec<C::V> = (0..p.index_words(i)).map(|_| tr.chal_k(c)).collect();
        let gamma = tr.chal(c);
        let xs = queries(l, p.depth(i), &words.iter().map(|w| c.valk(w)).collect::<Vec<_>>());
        let cap = cap_order(&core::mem::replace(&mut cap, next));
        let paths = tr.hint_slice(per(i) * xs.len());
        Lv { n, cap, ood, words, gamma, xs, paths }
    });
    let n_last = p.final_vars();
    ms.extend(c.each("round", n_last, |c, _| read_round(c, tr)));
    let pt: Vec<C::V> = ms.iter().rev().map(|m| m.r.clone()).collect();
    let mut w = om0(c, tr, &pt);
    // The inverses below refuse gp = 0 and p_b = 0.
    let los: Vec<Vec<C::V>> = c.each("low table", nl + 1, |c, i| {
        if i == nl {
            return eq_wires(c, &pt[..n_last.min(4)], g.len().min(16));
        }
        let (n, b) = (lvs[i].n, p.levels[i].k.min(4));
        eq_wires(c, &pt[n..n + b], if i == 0 { p.leaf_words(0).min(1 << b) } else { 1 << b })
    });
    let gv = c.scope("last polynomial", |c| fold_list_with(c, &g, &pt[..n_last], &los[nl]));
    let ig = c.inv(&gv);
    let q: Vec<C::V> = c.each("inverse", lvs[0].n, |c, b| {
        let i = c.inv(&pt[b]);
        c.add(&i, &c.one())
    });
    let adds: Vec<C::V> = c.each("level check", nl, |c, i| {
        let (l, lv, wd, depth, capb) = (&p.levels[i], &lvs[i], p.leaf_words(i), p.depth(i), p.capb(i));
        let n = lv.n;
        let (b, lo) = (l.k.min(4), &los[i]);
        let hi = eq_tab_scaled(c, Some(&ig), &pt[n + b..n + l.k]);
        let set = QuerySet {
            tag: tree(i).0.clone(),
            doms: tree(i).1,
            n,
            depth,
            capb,
            steps: steps[i].clone(),
            fam: l.fam.clone(),
            xs: lv.xs.clone(),
            words: i == 0,
            trees: vec![Opened { wd, cap: lv.cap.clone(), paths: lv.paths, col0: 0, weights: None }],
        };
        let zero = c.zero();
        let (u, fields) = check_queries(c, &set, lo, &hi, &q, &lv.gamma, zero);
        let (widths, fixed) = set.fixed();
        bind_index(c, &lv.words, &fields, &widths, &fixed);
        let mut s = c.mul(&gv, &u);
        if let Some((z, v)) = &lv.ood {
            let x = c.mul(&s, &lv.gamma);
            s = c.add(&x, v);
            let mut zs = vec![z.clone()];
            c.each("power", n - 1, |c, k| {
                let x = c.sq(&zs[k]);
                zs.push(x)
            });
            let mut e = lv.gamma.clone();
            c.each("sample", n, |c, k| {
                let f = c.eq1(&zs[k], &pt[n - 1 - k]);
                e = c.mul(&e, &f)
            });
            w = c.add(&w, &e);
        }
        c.mul(&s, &lv.gamma)
    });
    assert!(lvs.windows(2).all(|v| v[0].n > v[1].n) && n_last >= 1 && lvs[0].n < ms.len());
    let mut t = target.clone();
    c.each("claim", ms.len(), |c, j| {
        if let Some(i) = lvs.iter().position(|lv| lv.n == ms.len() - j) {
            t = c.add(&t, &adds[i])
        }
        t = next_claim(c, &t, &ms[j]);
    });
    c.assert_mul(&w, &gv, &t, "opening")
}
