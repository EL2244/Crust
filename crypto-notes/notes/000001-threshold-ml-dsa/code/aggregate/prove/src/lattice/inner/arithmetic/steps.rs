//! The arithmetic table's prover, step by step (aggregate-inner-proof.md, section 6): R1 over the rows, R2
//! over gamma and the cells with R3 and R4 in the outer proof's exponent module, R5 over the bases, R6 over
//! the tree over V1, R7 over the ranks and R8 over CLEAR.

use super::*;
use crate::boolean::field::K;
use crate::boolean::field::eq_table_scaled;
use crate::boolean::simd::Acc8;
use crate::boolean::simd::E8;
use crate::boolean::simd::mulx8;
use crate::boolean::transcript::Challenger;
use crate::boolean::transcript::Prover;
use crate::lattice::bottom;
use crate::lattice::dense::LevelClaim;
use crate::lattice::dense::ProductTrees;

/// A plain round's two sums over the pairs of vectors (vs[0], vs[1]), (vs[2], vs[3]), and so on.
fn plain_sums(vs: &[Vec<E>]) -> [E; 2] {
    let h = vs[0].len() / 2;
    if h < 8 {
        let each = |f: &dyn Fn(&[E]) -> E| -> E {
            let pair = |p: &[Vec<E>]| p[0].chunks(2).zip(p[1].chunks(2)).map(|(w, u)| f(w) * f(u)).sum::<E>();
            vs.chunks(2).map(pair).sum()
        };
        return [each(&|x| x[0]), each(&|x| x[0] + x[1])];
    }
    (0..h / 8)
        .into_par_iter()
        .with_min_len(32)
        .fold(
            || [Acc8::new(), Acc8::new()],
            |mut acc, q| {
                for p in vs.chunks(2) {
                    let (w0, w1) = deint(&p[0][16 * q..16 * q + 16]);
                    let (u0, u1) = deint(&p[1][16 * q..16 * q + 16]);
                    acc[0].add_prod(w0, u0);
                    acc[1].add_prod(w0.add(w1), u0.add(u1))
                }
                acc
            },
        )
        .map(|a| a.map(|x| x.reduce().hsum()))
        .reduce(|| [E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}

/// Plain rounds of sum_x vs[0](x) vs[1](x) + vs[2](x) vs[3](x) + ..., the lowest coordinate first.
fn plain(tr: &mut Prover, claim: &mut E, vs: &mut [Vec<E>]) -> Vec<E> {
    let mut pt = vec![];
    while vs[0].len() > 1 {
        let c = plain_sums(vs);
        tr.write_all(&c);
        let r = tr.challenge();
        *claim = next_claim(*claim, &c, r);
        pt.push(r);
        fold_all(vs, r)
    }
    pt
}

/// sum_k w[k] (v0 + v1 v2 v3) on the lines through the pairs k, at 0, 1, x and x + 1, with x = E(2).
fn row_sums(v: &[Vec<E>; 4], w: &[E]) -> [E; 4] {
    if w.len() < 8 {
        let at = |p: u64, j: usize, k: usize| v[j][2 * k] + k64(p) * (v[j][2 * k] + v[j][2 * k + 1]);
        let term = |p: u64, k: usize| w[k] * (at(p, 0, k) + at(p, 1, k) * at(p, 2, k) * at(p, 3, k));
        return [0, 1, 2, 3].map(|p| (0..w.len()).map(|k| term(p, k)).sum());
    }
    (0..w.len() / 8)
        .into_par_iter()
        .with_min_len(8)
        .fold(
            || [Acc8::new(); 4],
            |mut acc, q| {
                let f: [[E8; 4]; 4] = core::array::from_fn(|j| {
                    let (a, b) = deint(&v[j][16 * q..16 * q + 16]);
                    let dx = E8(a.add(b).0.map(mulx8));
                    [a, b, a.add(dx), b.add(dx)]
                });
                let wk = E8::load_aos(&w[8 * q..8 * q + 8]);
                for p in 0..4 {
                    acc[p].add_prod(wk, f[0][p].add(f[1][p].mul(f[2][p]).mul(f[3][p])))
                }
                acc
            },
        )
        .map(|acc| acc.map(|a| a.reduce().hsum()))
        .reduce(|| [E::ZERO; 4], |a, b| core::array::from_fn(|p| a[p] + b[p]))
}

/// R1's rounds of degree 4 with eq(xi, .) factored out, the lowest coordinate first.
fn row_rounds(tr: &mut Prover, claim: &mut E, xi: &[E], v: &mut [Vec<E>; 4]) -> Vec<E> {
    let n = xi.len();
    let mut pt = Vec::with_capacity(n);
    let (mut pre, mut w) = (E::ONE, par_eq_table(xi));
    for i in 0..n {
        w = drop_lowest(&w);
        let g = row_sums(v, &w);
        // g's coefficients from its values at 0, 1, x and x + 1, then h = pre (1 + xi_i + X) g.
        let gc = full_coeffs(&g);
        let (c, p) = (E::ONE + xi[i], pre);
        let hc: [E; 5] = core::array::from_fn(|k| {
            p * (if k < 4 { c * gc[k] } else { E::ZERO } + if k > 0 { gc[k - 1] } else { E::ZERO })
        });
        let send = [hc[0], hc[2], hc[3], hc[4]];
        tr.write_all(&send);
        let r = tr.challenge();
        debug_assert!(*claim == hc[0] + hc.iter().copied().sum::<E>() || !crate::honest());
        *claim = hc.iter().rev().fold(E::ZERO, |acc, x| acc * r + *x);
        pre *= c + r;
        pt.push(r);
        fold_all(v, r)
    }
    pt
}

/// R1: sum over the rows of eq(xi, rho) (LT + LL + 1 + eq(rho, ONE) (eta_0 + 1) + Rt Rk NL) = 0, over both
/// halves.
fn rows_prove(tr: &mut Prover, tab: &XTab, c: &Chal, lt: &[E], v1: &[E], link: &LinkVals) -> RowClaims {
    let n = tab.rows();
    let one_fix = c.eta[0] + E::ONE;
    let (lk, all, lv1) = (tab.lk, 2 * n, tab.lv1());
    // Row x is row x mod n of half x div n.
    let on_link = |v: &[E], x: usize| {
        if x % n < 1 << lk { v[x % n + ((x / n) << lk)] } else { E::ONE }
    };
    let rows = |f: &(dyn Fn(usize) -> E + Sync)| -> Vec<E> {
        (0..all).into_par_iter().with_min_len(512).map(f).collect()
    };
    let mut vs = [
        rows(&|x| lt[x] + on_link(&link.ll, x) + E::ONE + if x % n == tab.one { one_fix } else { E::ZERO }),
        rows(&|x| v1[((x / n) << lv1) + x % n]),
        rows(&|x| v1[((x / n) << lv1) + n + x % n]),
        rows(&|x| on_link(&link.nn, x)),
    ];
    let mut claim = E::ZERO;
    let pt = row_rounds(tr, &mut claim, &c.xi, &mut vs);
    let at_link = [&pt[..lk], &pt[tab.lr..]].concat();
    let o = RowClaims {
        lt: mle(lt, &pt),
        ll: mle(&link.ll, &at_link),
        nl: mle(&link.nn, &at_link),
        rt: vs[1][0],
        rk: vs[2][0],
        pt,
    };
    tr.write_all(&[o.lt, o.ll, o.nl, o.rt, o.rk]);
    debug_assert!(
        claim == eq_pts(&c.xi, &o.pt) * row_value(&o, tab.lr, lk, tab.one, c.eta[0]) || !crate::honest()
    );
    o
}

/// x + 1 for each x.
fn plus_one(v: &[E]) -> Vec<E> {
    v.par_iter().with_min_len(1024).map(|x| *x + E::ONE).collect()
}

/// R2: LM on MC, the dense tree over MC's rows and their cells, then plain rounds over the cells of sum_c
/// (W1(c) + lambda WM(c)) (C(c) + 1). The claim that leaves is on gamma at (MC's row and slot, the cell
/// point), without the half coordinates.
fn cells_prove(tr: &mut Prover, tab: &XTab, cells: &[E], lt: &[E], row_claims: &RowClaims) -> CellsOut {
    let sh = tab;
    let (m0, lmc) = tab.mc;
    let nm = 1usize << lmc;
    let (xi, xi_h) = row_claims.pt.split_at(tab.lr);
    let row = [&xi[..lmc], xi_h].concat();
    // The tree's row j + nm hf is row m0 + j of half hf.
    let lt_mc: Vec<E> = (0..2 * nm)
        .into_par_iter()
        .with_min_len(512)
        .map(|j| lt[(j >> lmc << tab.lr) + m0 + j % nm])
        .collect();
    let lm = mle(&lt_mc, &row);
    tr.write(lm);
    let leaf = |k: usize, j: usize| match tab.gamma[((m0 + j % nm) << LG) + k] {
        NONE => E::ONE,
        g => cells[(j >> lmc << tab.lc) + g as usize],
    };
    let dense = ProductTrees::dense(lmc + 1, LG, 0, (0..1u32 << LG).collect(), |k, v| {
        E8::load_aos(&core::array::from_fn::<E, 8, _>(|i| leaf(k, 8 * v + i)))
    });
    let lc = dense.prove_dense(tr, &LevelClaim { row, pos: vec![], value: lm });
    let lam = tr.challenge();
    let (ej, ek) = (par_eq_table(&lc.row[..lmc]), eq_table(&lc.pos));
    let wired: Vec<(u32, E)> = (0..nm)
        .into_par_iter()
        .with_min_len(64)
        .flat_map_iter(|j| {
            let (slots, e) = (tab.gamma[(m0 + j) << LG..].iter().zip(&ek), ej[j]);
            slots.filter(|x| *x.0 != NONE).map(move |(g, k)| (*g, e * *k))
        })
        .collect();
    let mut wm = vec![E::ZERO; 1 << tab.lc];
    for (g, e) in wired {
        wm[g as usize] += e
    }
    let mut w = spread(&wm, &eq_table_scaled(&lc.row[lmc..], lam));
    // Each closed block's point is eq over its block's low coordinates with the block's high bits: it is
    // added on the block alone.
    let mut blk = |first_row: usize, l: usize, first_cell: usize| {
        let e = eq_at(&xi[l..], first_row >> l);
        let el = par_eq_table(&xi[..l]);
        for (pi, h) in eq_table(xi_h).iter().enumerate() {
            let (e, at) = (e * *h, (pi << tab.lc) + first_cell);
            add_scaled(&mut w[at..at + el.len()], &el, e)
        }
    };
    blk(tab.we.0, tab.we.1, tab.wec);
    if wk_closed(sh) {
        blk(tab.wk.0, tab.wk.1, tab.wkc)
    }
    if tab.wa != (0, 0) {
        blk(tab.wa.0, tab.wa.1, tab.wac)
    }
    let u = plus_one(cells);
    let e_mc = eq_at(&xi[lmc..], m0 >> lmc);
    let mut claim = gamma_claim(row_claims.lt, e_mc, lm, lc.value, lam);

    let mut vs = [w, u];
    let pt = plain(tr, &mut claim, &mut vs);
    let ((pc, pc_h), u) = (pt.split_at(tab.lc), &vs[1]);
    let wmv = mle(&wm, pc);
    tr.write_all(&[wmv, u[0]]);
    debug_assert!(
        claim
            == (eq_pts(xi_h, pc_h) * w1_value(sh, xi, pc) + lam * eq_pts(&lc.row[lmc..], pc_h) * wmv) * u[0]
            || !crate::honest()
    );
    CellsOut { value: u[0] + E::ONE, pt }
}

/// R5: plain rounds over V1 of (W_beta + sum_i lambda^i eq(N_i, .)) (V1 + 1).
fn bases_prove(
    tr: &mut Prover,
    tab: &XTab,
    v1: &[E],
    t: &TermClaim,
    row_claims: &RowClaims,
    g: &GClaims,
) -> BasesOut {
    let sh = tab;
    let lv1 = sh.lv1();
    let pk = tr.challenges(sh.ck.1 + 1);
    let lam = tr.challenge();
    let xp = without(&t.xp, sh.lc);
    let wb_vec = beta_weights(tab, &xp);
    let mut w = spread(&wb_vec, &eq_table(&t.xp[sh.lc..][..1]));
    let mut l = lam;
    for (p, first, lb) in [
        (&row_claims.pt[..], 0, sh.lr),
        (&row_claims.pt[..], sh.rows(), sh.lr),
        (&g.g.0[..], sh.we.0, sh.we.1),
        (&g.gk.0[..], sh.wk.0, sh.wk.1),
        (&pk[..], sh.ck.0, sh.ck.1),
    ]
    .into_iter()
    .chain(g.ga.iter().map(|a| (&a.0[..], sh.wa.0, sh.wa.1)))
    {
        let ep = par_eq_table(&p[..lb]);
        for (pi, h) in eq_table(&p[lb..]).iter().enumerate() {
            add_scaled(&mut w[(pi << lv1) + first..][..ep.len()], &ep, l * *h)
        }
        l *= lam
    }

    let mut vs = [w, plus_one(v1)];
    let mut claim = merged_claim(t, row_claims, g, lam);
    let px = plain(tr, &mut claim, &mut vs);
    let (wb, u) = (mle(&wb_vec, &px[..lv1]), &vs[1]);
    tr.write_all(&[wb, u[0]]);
    BasesOut { v1: u[0] + E::ONE, px }
}

/// R6: the tree over V1 and its bottom, and the claims on O3 that its bit claim splits into: on TAU and KP at
/// once, and on MULT's TAU entries.
fn fixed_prove(
    tr: &mut Prover,
    tab: &XTab,
    fx: &Fixed,
    gp: ProductTrees<'_>,
    b: &BasesOut,
    lay: &TableLayout,
) -> [TableColumns; 2] {
    let lm = tab.lm;
    let nib = gp.prove(tr, &LevelClaim { row: b.px[..lm].to_vec(), pos: b.px[lm..].to_vec(), value: b.v1 });
    let (bc, _) = bottom::prove_table(tr, &fx.bits(), &fx.g, &nib);
    let (rowpt, wpt, pg) = split_points(tab.lr, lm, &bc);
    let pg_h = &pg[pg.len() - 1..];
    let bitw = eq_table(&bc.bit);
    let ww = eq_table(wpt);
    let bt = ByteTabs::new(&bitw);
    let x = |rg: usize, p: &[E], ww: &[E]| -> (Vec<E>, Vec<E>, E) {
        let (wc, pr) = lay.weights(rg, p, ww);
        let v = region_value_at(tab, pg_h, rg, p, ww, &bt);
        (wc, [pg_h, &pr].concat(), v)
    };
    let (wt, prt, vt) = x(R_TAU, &pad_entry(&rowpt, lay.le), &ww);
    let (wk, _, vk) = x(R_KP, &pad_entry(&rowpt, lay.le), &ww);
    let mrow = pad_entry(&[&bc.row[..], &bits_of(tab.mult >> lm, tab.lr - lm)[..]].concat(), lay.le);
    let (wm, prm, vm) = x(R_TAU, &mrow, &ww);

    tr.write_all(&[vt, vk, vm]);
    let mu = tr.challenge();
    let tau = TableColumns {
        wcol: wt.iter().zip(&wk).map(|(a, b)| *a + mu * *b).collect(),
        wbit: bitw.clone(),
        prow: prt,
        value: vt + mu * vk,
    };
    let mult = TableColumns { wcol: wm, wbit: bitw, prow: prm, value: vm };
    [tau, mult]
}

/// R7: the plain rounds over the slots of cL B + cR D, and the claims on EH and on WE's TAU entries.
fn rank_prove(
    tr: &mut Prover,
    tab: &XTab,
    c: &Chal,
    bitmap: &[u64],
    s: usize,
    lay: &TableLayout,
) -> [TableColumns; 2] {
    let n = tab.nkeys.next_power_of_two();
    let lj = tab.we.1 - 2;
    let half = &[c.etap.pow(FW as u64)][..];
    let weights: Vec<(usize, E)> = eq_table(half)
        .into_iter()
        .enumerate()
        .flat_map(|(pi, h)| (0..FW).map(move |w| ((pi << tab.l3) + w, h * c.etap.pow(w as u64))))
        .collect();
    // The weighted words of the entries first + step x for x below count, then zeros up to len.
    let entries = |first: usize, step: usize, count: usize, len: usize| -> Vec<E> {
        let entry = |at: usize| weights.iter().map(|(w, e)| *e * K(tab.words[at + w])).sum();
        let each = (0..len).into_par_iter().with_min_len(64);
        each.map(|x| if x < count { entry(first + step * x) } else { E::ZERO }).collect()
    };
    let (cl, cr) = rank_coefs(n, bitmap, s, c);
    let d = entries(tab.we.0 * TW, 4 * TW, 1 << lj, n.max(1 << lj));
    let mut vs = [cl, entries(tab.ehat, TW, tab.nkeys, n), cr, d[..n].to_vec()];
    let mut claim = E::ZERO;
    let pt = plain(tr, &mut claim, &mut vs);
    // D's value as a claim on the rows of WE: D(pt) = prod_(j >= lj) (1 + pt_j) D'(pt[..lj]).
    let dp = mle(&d[..1 << lj], &pt[..lj]);
    tr.write_all(&[vs[1][0], dp]);
    let mut o = rank_claims(tab.we, lj, &pt, c.etap, vs[1][0], dp, lay);
    for x in &mut o {
        x.prow.splice(0..0, half.iter().copied());
    }
    o
}

/// What the arithmetic table's prover reads besides the challenges.
pub struct Input<'a> {
    /// The table with the words of both halves.
    pub(crate) tab: &'a XTab,
    /// The link's part of R1.
    pub link: &'a LinkVals,
    /// The bitmap of the signers' offsets.
    pub bitmap: &'a [u64],
    /// The count s.
    pub s: usize,
    /// log2 of the rows of a column of O3.
    pub(crate) hc: usize,
}

/// What the prover computes from the table and eta alone, before R1.
pub struct Pre<'a> {
    /// R6's tree over V1.
    pub(crate) gp: ProductTrees<'a>,
    /// V1, the tree's roots.
    pub(crate) v1: Vec<E>,
    /// The input of the cells' check in the exponent.
    pub(crate) ti: Box<Built>,
    /// The cell products.
    pub(crate) cells: Vec<E>,
    /// LT of every row.
    pub lt: Vec<E>,
}

/// The first part of Pre, which may run beside other work that needs eta: R6's tree and V1.
pub(crate) fn pre_a<'a>(fx: &'a Fixed) -> (ProductTrees<'a>, Vec<E>) {
    let gp = ProductTrees::build(fx.bits(), &fx.g, fx.cut);
    let v1 = gp.roots();
    (gp, v1)
}

/// The second part of Pre: the cells' input and LT.
pub(crate) fn pre_b<'a>(tab: &XTab, (gp, v1): (ProductTrees<'a>, Vec<E>)) -> Pre<'a> {
    let (ti, cells) = terms_input(tab, &v1);
    let lt = lt_of(tab, &cells);
    Pre { gp, v1, ti, cells, lt }
}

/// The arithmetic table from R1 on, given R6's input and Pre. run_link proves the link between R1 and R2.
pub(crate) fn prove_from(
    tr: &mut Prover,
    inp: &Input,
    c: &Chal,
    fx: &Fixed,
    p: Pre<'_>,
    run_link: impl FnOnce(&mut Prover, &RowClaims) -> GClaims,
) -> Vec<TableColumns> {
    let tab = inp.tab;
    let lay = TableLayout::new(tab.le, inp.hc);
    let Pre { gp, v1, ti, cells, lt } = p;
    let row_claims = rows_prove(tr, tab, c, &lt, &v1, inp.link);
    let g = run_link(tr, &row_claims);
    let cl = cells_prove(tr, tab, &cells, &lt, &row_claims);
    let (tc, limb) = terms_prove(tr, tab, ti, &cl, &lay);
    let bases = bases_prove(tr, tab, &v1, &tc, &row_claims, &g);
    let [tau, mult] = fixed_prove(tr, tab, fx, gp, &bases, &lay);
    // With no EH entry there is no bitmap, so R7 does not run.
    let rank = (tab.nkeys != 0).then(|| rank_prove(tr, tab, c, inp.bitmap, inp.s, &lay));
    let copy = copy_of(tab, &c.zeta, &lay);
    [tau, mult, limb, copy].into_iter().chain(rank.into_iter().flatten()).collect()
}

/// R3 and R4: the cells' stage from the cells' claim, and the claim on the bases that it leaves for R5 and
/// the limbs' claim on O3.
fn terms_prove(
    tr: &mut Prover,
    tab: &XTab,
    ti: Box<Built>,
    cl: &CellsOut,
    lay: &TableLayout,
) -> (TermClaim, TableColumns) {
    use crate::outer::exponent::cell;
    let pc: Vec<crate::outer::field::E> = cl.pt.iter().map(|x| re(*x)).collect();
    let o = cell::fast::prove_built(tr, *ti, &tab.words, re(cl.value), &pc);
    let pb = tr.challenges(6);
    let bits: Vec<E> = o.c3_bits.iter().map(|x| be(*x)).collect();
    let wbit = eq_table(&pb);
    let value = bits.iter().zip(&wbit).map(|(a, b)| *a * *b).sum();
    let v = |p: &[crate::outer::field::E]| p.iter().map(|x| be(*x)).collect::<Vec<_>>();
    let at = v(&o.c3_pt);
    let (wcol, prow) = lay.at_point(&at[..tab.l3]);
    let prow = [&at[tab.l3..], &prow].concat();
    (TermClaim { xp: v(&o.xp), v: be(o.v) }, TableColumns { wcol, wbit, prow, value })
}
