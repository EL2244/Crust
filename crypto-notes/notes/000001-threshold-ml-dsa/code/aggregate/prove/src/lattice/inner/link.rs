//! The link's prover (aggregate-inner-proof.md, section 7): it takes R1's claims on the link rows to the
//! claims on the plane block, on O2, on the bases of WE and WK, and on the wiring omega.

pub use circuits::lattice::inner::link::*;

use super::arithmetic::blocks;
use super::arithmetic::deint;
use super::arithmetic::drop_lowest;
use super::arithmetic::fold_all;
use super::arithmetic::mle;
use super::arithmetic::par_eq_table;
use crate::boolean::field::E;
use crate::boolean::field::EAcc;
use crate::boolean::field::eq_table;
use crate::boolean::field::eq_table_scaled;
use crate::boolean::simd::Acc8;
use crate::boolean::simd::Buf;
use crate::boolean::simd::E8;
use crate::boolean::simd::load;
use crate::boolean::simd::store;
use crate::boolean::simd::transpose_bits;
use crate::boolean::simd::transpose_bytes;
use crate::boolean::simd::words_to_planes;
use crate::boolean::transcript::Challenger;
use crate::boolean::transcript::Prover;
use crate::lattice::bottom;
use crate::lattice::claims::ABSENT;
use crate::lattice::claims::BitClaim;
use crate::lattice::claims::Bits;
use crate::lattice::claims::SECOND;
use crate::lattice::claims::eval_bit_claim;
use crate::lattice::dense::LevelClaim;
use crate::lattice::dense::ProductTrees;
use crate::lattice::fq::DF;
use rayon::prelude::*;

/// The claims and formulas on values.
mod formulas;
/// The input and the tables made from it.
mod tables;
pub use formulas::*;
pub use tables::*;

/// Plain rounds on sum_k sum_x a_k(x) b_k(x), the highest coordinate first, as the product layers bind their
/// rows, until one entry is left in each table. It returns the challenges in the order drawn.
fn plain_rounds(tr: &mut Prover, a: &mut [Vec<E>], b: &mut [Vec<E>]) -> Vec<E> {
    let mut pt = vec![];
    while a[0].len() > 1 {
        let h = a[0].len() / 2;
        // Eight pairs at a time; in a shorter table the lanes from h on hold zeros.
        let at = |v: &[E], i: usize| {
            if h >= 8 {
                E8::load_aos(&v[i..i + 8])
            } else {
                E8::load_aos(&core::array::from_fn::<E, 8, _>(|k| if k < h { v[i + k] } else { E::ZERO }))
            }
        };
        let (mut c0, mut c2) = (Acc8::new(), Acc8::new());
        for (x, y) in a.iter().zip(b.iter()) {
            for i in (0..h).step_by(8) {
                let (x0, y0) = (at(x, i), at(y, i));
                c0.add_prod(x0, y0);
                c2.add_prod(x0.add(at(x, i + h)), y0.add(at(y, i + h)))
            }
        }
        tr.write_all(&[c0.reduce().hsum(), c2.reduce().hsum()]);
        let r = tr.challenge();
        pt.push(r);
        for v in a.iter_mut().chain(b.iter_mut()) {
            for i in (0..h).step_by(8) {
                let x = at(v, i);
                let y = x.add(x.add(at(v, i + h)).mul(E8::splat(r))).to_array();
                v[i..h.min(i + 8)].copy_from_slice(&y[..h.min(8)])
            }
            v.truncate(h)
        }
    }
    pt
}

/// The coefficients of X to X^4 of the sum over k of wt[k] times the four lines f[b][2 k] + X (f[b][2 k] +
/// f[b][2 k + 1]): step 8's round polynomial without its eq factor.
fn group_sums(f: &[Vec<E>; 4], wt: &[E]) -> [E; GD] {
    let pad = |v: &[E], n: usize| [v, &vec![E::ZERO; n - v.len()]].concat();
    // A table of fewer than eight pairs takes zeros, whose weight is zero.
    if wt.len() < 8 {
        return group_sums(&f.each_ref().map(|v| pad(v, 16)), &pad(wt, 8));
    }
    let two = |x: (E8, E8), y: (E8, E8)| {
        let (p0, p2) = (x.0.mul(y.0), x.1.mul(y.1));
        [p0, x.0.add(x.1).mul(y.0.add(y.1)).add(p0).add(p2), p2]
    };
    (0..wt.len() / 8)
        .into_par_iter()
        .with_min_len(8)
        .fold(
            || [Acc8::new(); GD],
            |mut co, k| {
                let line = |b: usize| {
                    let (x, y) = deint(&f[b][16 * k..16 * k + 16]);
                    (x, x.add(y))
                };
                let (x, e) = (line(0), E8::load_aos(&wt[8 * k..8 * k + 8]));
                let (s, t) = (two((x.0.mul(e), x.1.mul(e)), line(1)), two(line(2), line(3)));
                for u in 0..3 {
                    for v in (u == 0) as usize..3 {
                        co[u + v - 1].add_prod(s[u], t[v])
                    }
                }
                co
            },
        )
        .map(|co| co.map(|x| x.reduce().hsum()))
        .reduce(|| [E::ZERO; GD], |a, b| core::array::from_fn(|i| a[i] + b[i]))
}

/// Values in groups of eight lanes.
fn e8s(v: &[E]) -> Vec<E8> {
    v.as_chunks::<8>().0.iter().map(|x| E8::load_aos(x)).collect()
}

/// The sum of the products of a and b.
fn dot(a: &[E], b: &[E]) -> E {
    let mut s = EAcc::default();
    for (x, y) in a.iter().zip(b) {
        s.add_prod(*x, *y)
    }
    s.reduce()
}

/// The plane roots and the factors that the link rows read, in each half.
#[derive(Clone)]
pub struct Vals {
    /// The link's form.
    pub form: Form,
    /// The plane roots PL[side][position] at index (side << 14) | position, half 0's, then half 1's.
    pub roots: Vec<E>,
    /// The values of omega's factors, eight vectors of eight l each, in the order of wires.
    pub fv: Vec<E8>,
    /// The product of the factors of each product row l + 64 cs, and 1 where a row has none.
    pub(crate) prod: Vec<E>,
}

/// omega's entries once for each half, as (class, position, plane + 256 side), the half being one more class
/// and plane coordinate.
fn wires(form: Form) -> Vec<(usize, usize, usize)> {
    let (w, lc, lp) = (wiring_of(form), form.log_c(), 8 + form.side_bits());
    (0..2).flat_map(|h| w.iter().map(move |x| (x.0 + (h << lc), x.1, x.2 + (h << lp)))).collect()
}

impl Vals {
    /// The factors and products from the plane roots.
    pub fn new(form: Form, roots: Vec<E>) -> Vals {
        let w = wires(form);
        let factor = |i: usize| {
            let (_, s, p) = w[i / 8];
            let x = E8::load_aos(&roots[64 * p + 8 * (i % 8)..][..8]);
            (0..ex(s)).fold(x, |x, _| crate::lattice::products::sqr8(x))
        };
        let fv: Vec<E8> = (0..8 * w.len()).into_par_iter().with_min_len(64).map(factor).collect();
        let mut prod = vec![E::ONE; 2 << form.log_pr()];
        prod.par_chunks_mut(64).enumerate().for_each(|(c, o)| {
            let (i, end) = (w.partition_point(|x| x.0 < c), w.partition_point(|x| x.0 <= c));
            for (k, o) in o.chunks_mut(8).enumerate().filter(|_| i < end) {
                o.copy_from_slice(&(i + 1..end).fold(fv[8 * i + k], |p, j| p.mul(fv[8 * j + k])).to_array())
            }
        });
        Vals { form, roots, fv, prod }
    }
}

/// The claim on the roots of step 2's tree: rows l, positions the class coordinates and the half.
fn dense_root(c: &InClaim, om: E) -> LevelClaim {
    LevelClaim {
        row: c.xi[..6].to_vec(),
        pos: [&c.xi[6..10], &[om][..], &c.xi[10..]].concat(),
        value: c.ll + om * (c.ll + c.nl),
    }
}

/// Step 6's trees as built, with the values of the link rows.
pub struct Tree<'a> {
    /// The trees over the plane block, O2 and lane 31.
    pub(crate) gp: ProductTrees<'a>,
    /// The values read off their roots.
    pub v: Vals,
}

/// Builds the trees of the tables and the values of the link rows.
pub fn build(p: &Prepared) -> Tree<'_> {
    let gp = ProductTrees::build(p.bits(), &p.g, p.shape.log_words() - p.shape.wl());
    let v = Vals::new(p.shape.form(), gp.roots());
    Tree { gp, v }
}

impl Vals {
    /// LL and NL of the rows of the link block, by index l + 64 m, with half 1's after half 0's: the products
    /// of the factors, and 1 where a row has none.
    pub(crate) fn ll_nn(&self) -> (Vec<E>, Vec<E>) {
        let n = self.prod.len() / 2;
        let mut o = [vec![E::ONE; n], vec![E::ONE; n]];
        for (h, prod) in self.prod.chunks(1 << self.form.log_pr()).enumerate() {
            for (c, &(k0, m)) in classes_of(self.form).iter().enumerate() {
                o[k0][(h << self.form.lk()) + 64 * m..][..64].copy_from_slice(&prod[64 * c..][..64])
            }
        }
        let [a, b] = o;
        (a, b)
    }
}

impl Tree<'_> {
    pub(crate) fn ll_nn(&self) -> (Vec<E>, Vec<E>) {
        self.v.ll_nn()
    }
}

/// Proves the link. The caller has sent the two values of cl, and built tree from p.
pub fn prove(tr: &mut Prover, p: &Prepared, tree: Tree, cl: &InClaim) -> Out {
    let Tree { gp, v } = tree;
    let (v, form) = (&v, v.form);
    let (w, lcl, wo) = (&wires(form), form.log_c() + 1, form.wire_order());
    let np = 1usize << wo.len();
    let nc = 1usize << lcl;
    // Steps 1 and 2: one claim over the product rows, and the dense tree over the factors' positions in each
    // class.
    let om = tr.challenge();
    let lc = ProductTrees::dense(
        6,
        LOG_F + lcl,
        lcl,
        w.iter().map(|x| (x.1 + (x.0 << LOG_F)) as u32).collect(),
        |k, u| v.fv[8 * k + u],
    )
    .prove_dense(tr, &dense_root(cl, om));
    let (r, one) = ([&lc.row[..], &lc.pos[LOG_F..]].concat(), E8::splat(E::ONE));
    let (er, ec) = (e8s(&eq_table(&r[..6])), eq_table(&r[6..]));
    let by_slot = |value: &(dyn Fn(usize, usize) -> E8 + Sync),
                   weight: &(dyn Fn(usize, usize) -> E + Sync)| {
        let slot = |s: usize| {
            let mut acc = [Acc8::new(); 8];
            for (i, x) in w.iter().enumerate().filter(|x| x.1.1 == s) {
                let e = E8::splat(weight(s, x.0));
                for (k, a) in acc.iter_mut().enumerate() {
                    a.add_prod(value(i, k).add(one), e)
                }
            }
            acc.map(|a| a.reduce())
        };
        (0..NPOS).into_par_iter().map(slot).collect::<Vec<[E8; 8]>>()
    };
    let dot8 = |x: &[E8; 8], e: &[E8]| {
        let mut t = Acc8::new();
        x.iter().zip(e).for_each(|(x, e)| t.add_prod(*x, *e));
        t.reduce().hsum()
    };
    // Step 3: fv_o for each position o, the sum over its factors of their values plus one, times the weight
    // of their class.
    let y: Vec<E> = by_slot(&|i, k| v.fv[8 * i + k], &|_, c| ec[c]).iter().map(|x| dot8(x, &er)).collect();
    tr.write_all(&y);
    // Steps 4 and 5: the twist, sum_o gw_o sum_(l, cs) eq(sqrt^ex(o)(r), (l, cs)) (PL(l, plane(cs, o)) + 1),
    // first over l, then over cs and the half, then over the positions, and on through omega's planes.
    let (g, h) = (tr.challenge(), tr.challenge());
    let cs = twist_coeffs(g, h);
    let lad: Vec<[E; NE]> = r.par_iter().map(|x| ladder(*x)).collect();
    let at = |e: usize, k: core::ops::Range<usize>| -> Vec<E> { lad[k].iter().map(|l| l[e]).collect() };
    let ece: Vec<Vec<E>> = (0..NE).into_par_iter().map(|e| eq_table(&at(e, 6..6 + lcl))).collect();
    let root = |v: &Vals, p: usize, k: usize| E8::load_aos(&v.roots[64 * p + 8 * k..][..8]);
    let mut b: Vec<Vec<E>> = by_slot(&|i, k| root(v, w[i].2, k), &|s, c| ece[ex(s)][c])
        .iter()
        .map(|x| x.iter().flat_map(|t| t.to_array()).collect())
        .collect();
    let mut a: Vec<Vec<E>> =
        (0..NPOS).into_par_iter().map(|s| eq_table_scaled(&at(ex(s), 0..6), cs[s])).collect();
    let mut pu = plain_rounds(tr, &mut a, &mut b);
    pu.reverse();
    let eu = e8s(&eq_table(&pu));
    let planes = |v: &Vals| -> Vec<E> {
        let each = (0..v.roots.len() / 64).into_par_iter().with_min_len(16);
        each.map(|p| dot8(&core::array::from_fn(|k| root(v, p, k).add(one)), &eu)).collect()
    };
    let mut pv = planes(v);
    let rev = |c: usize| c.reverse_bits() >> (usize::BITS as usize - lcl);
    let mut b = vec![vec![E::ZERO; nc]; NPOS];
    for &(c, s, p) in w {
        b[s][rev(c)] = pv[p]
    }
    let mut a: Vec<Vec<E>> =
        (0..NPOS).into_par_iter().map(|s| (0..nc).map(|c| ece[ex(s)][rev(c)] * a[s][0]).collect()).collect();
    let pc = plain_rounds(tr, &mut a, &mut b);
    let pad =
        |t: &[Vec<E>]| [(0..1usize << LOG_F).map(|s| t.get(s).map_or(E::ZERO, |x| x[0])).collect::<Vec<E>>()];
    let (mut a, mut b) = (pad(&a), pad(&b));
    let mut sp = plain_rounds(tr, &mut a, &mut b);
    sp.reverse();
    let (wv, es) = (a[0][0], eq_table(&sp));
    let (pc, half) = pc.split_at(form.log_c());
    for y in half {
        pv = (0..np).map(|p| pv[p] + *y * (pv[p] + pv[np + p])).collect()
    }
    let (ec, mut aw) = (eq_table(pc), vec![E::ZERO; np]);
    for &(c, s, p) in &w[..w.len() / 2] {
        aw[p] += ec[c] * es[s]
    }
    let src: Vec<usize> =
        (0..np).map(|x| (0..wo.len()).map(|i| (x >> (wo.len() - 1 - i) & 1) << wo[i]).sum()).collect();
    let (mut a, mut b) = (
        [src.iter().map(|p| aw[*p] * wv).collect::<Vec<E>>()],
        [src.iter().map(|p| pv[*p]).collect::<Vec<E>>()],
    );
    let pp = arrange(&plain_rounds(tr, &mut a, &mut b), &wo);
    let root = b[0][0] + E::ONE;
    let av = mle(&aw, &pp);
    tr.write_all(&[root, av]);
    tr.sponge().boundary();
    let sh = p.shape;
    let (wl, lw) = (sh.wl(), sh.log_words());
    // Step 6: the trees from their root claim, then the bottom.
    let nib = gp.prove(tr, &root_claim(&pu, &pp, half, root));
    let ord = bot_order(sh);
    let (bc, tc) = from_bot(
        sh,
        if ord.is_sorted() {
            bottom::prove_table(tr, &p.bits(), &p.g, &nib)
        } else {
            let src: Vec<usize> = (0..1usize << lw)
                .map(|v| ord.iter().enumerate().map(|(i, k)| (v >> i & 1) << k).sum())
                .collect();
            let map: Vec<u32> = src.iter().map(|v| p.map[*v]).collect();
            let mut g = Vec::with_capacity(p.g.len());
            for v in &src {
                g.extend_from_slice(&p.g[64 * v..][..64])
            }
            bottom::prove_table(tr, &Bits { map: &map, ..p.bits() }, &g, &to_bot(sh, &nib))
        },
    );
    // Step 7: the bit claim split between the plane block, O2 and lane 31.
    let (bits, wlow, side) = (p.bits(), &bc.word[..wl], bc.word[sh.side()]);
    let (ek, es, eh, eb) = (
        eq_table(&wlow[..sh.n - 6]),
        eq_table(&bc.word[wl..sh.side()]),
        eq_table(&bc.word[sh.half()..]),
        eq_table(&bc.bit),
    );
    let nk = ek.len();
    // The sum over the words present of their weight times their value at the claim's row and bit.
    let share = |words: &mut dyn Iterator<Item = (usize, E)>| -> E {
        let (cols, ew): (Vec<&[u64]>, Vec<E>) = words.filter_map(|(v, w)| Some((bits.word(v)?, w))).unzip();
        let z = crate::boolean::partial::contract(&cols, &[&bc.row]).pop().unwrap();
        z.par_chunks(64).zip(&ew).with_min_len(4).map(|(x, w)| dot(x, &eb) * *w).sum()
    };
    let vk = share(
        &mut (0..eh.len())
            .flat_map(|h| (0..SEGS_K).flat_map(move |s| (0..nk).map(move |k| (h, s, k))))
            .map(|(h, s, k)| (k + ((s + (1 << LOG_SEG)) << wl) + (h << sh.half()), ek[k] * es[s] * eh[h])),
    );
    let dw = if sh.any {
        side_weights(sh, wlow, &bc.word[sh.side()..sh.half()], bc.word[sh.half()])
    } else {
        [(E::ONE + side) * eq0(&wlow[sh.n - 4..]), side * eq0(&wlow[sh.n - 6..]), E::ZERO]
    };
    // One side's share comes from the claim's value, and is read off the data only where its factor is zero.
    let d0 = dw[0];
    let vl = if d0.is_zero() || sh.any {
        let el = eq_table(&wlow[..sh.n - 4]);
        share(
            &mut (0..es.len() * el.len())
                .map(|i| (i % el.len(), i / el.len()))
                .map(|(g, s)| (g + (s << wl), el[g] * es[s])),
        )
    } else {
        (bc.value + dw[1] * vk) * d0.inv()
    };
    let va = sh.any.then(|| {
        if dw[2].is_zero() {
            let at = [&bc.word[..=sh.side()], &[E::ONE, E::ZERO]].concat();
            eval_bit_claim(&bits, &bc.row, &at, &bc.bit)
        } else {
            (bc.value + dw[0] * vl + dw[1] * vk) * dw[2].inv()
        }
    });
    tr.write_all(&[vl, vk].into_iter().chain(va).collect::<Vec<_>>());
    tr.sponge().boundary();
    // Step 8: the table claim, dv / prod dn_k = sum_p eq(tp', p) prod_b (1 + rb_b lf(4 p + b)), by rounds of
    // degree 4 with eq factored out.
    let tp = merge_eq(sh, &tc.tau, &tc.r).0;
    let (mut ps, n) = (vec![], 64usize << wl);
    let mut f: [Vec<E>; 4] = core::array::from_fn(|b| {
        let leaf = |x: usize| p.g[((x / (n / 4) * n) << LOG_SEG) + 4 * (x % (n / 4)) + b];
        let lanes = |k: usize| E8::load_aos(&core::array::from_fn::<E, 8, _>(|i| leaf(8 * k + i)));
        blocks(1 << (tp.len() - 3), |k| lanes(k).mul(E8::splat(tc.rs[b])).add(one))
    });
    let mut wt = par_eq_table(&tp);
    for _ in 0..tp.len() {
        wt = drop_lowest(&wt);
        tr.write_all(&group_sums(&f, &wt));
        let r = tr.challenge();
        ps.push(r);
        fold_all(&mut f, r)
    }
    tr.write_all(&(0..4).map(|b| (f[b][0] + E::ONE) * tc.rs[b].inv()).collect::<Vec<_>>());
    let nu = tr.challenges(2);
    // The claims on the bases Gb and Kb, and with unregistered keys Ab.
    let mut o = out(sh, &bc, vl, vk, &nu, &ps, E::ZERO, E::ZERO);
    (o.g_value, o.gk_value) = (mle(&p.g_base, &o.g_pt), mle(&p.k_base, &o.gk_pt));
    o.a = va.map(|value| lane_claim(sh, &bc, value));
    o.ga = sh.any.then(|| {
        let at = [&nu[..], &ps[..4 + wl]].concat();
        let v = mle(&p.a_base, &at);
        ([at, vec![E::ZERO]].concat(), v)
    });
    tr.write_all(&[o.g_value, o.gk_value].into_iter().chain(o.ga.iter().map(|x| x.1)).collect::<Vec<_>>());
    o
}
/// The claim on lane 31 from step 6's bit claim.
fn lane_claim(sh: Shape, bc: &BitClaim, value: E) -> BitClaim {
    let [row, word, bit] = lane_points(sh, &bc.row, &bc.word, &bc.bit);
    BitClaim { row, word, bit, value }
}
