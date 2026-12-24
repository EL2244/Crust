//! Accumulation of weight claims (Section E), as prover, verifier and circuit.
//! Rows of the registry are (block, selector, bit, word) and columns are (block, word, slot, id), lowest variable
//! first.
use crate::{conj::*, merge::Forge, twist::*, verify::squarings};
use prover::{block::*, circuit::*, field::*, recursion::*, verify::*};
use rayon::prelude::*;

/// Elements in an accumulator (x, lambda, x'; y).
pub fn len(d: Dims) -> usize {
    2 * d.nb + 36 + d.ib
}

pub enum Kind {
    /// sel on the selectors; the plain part has the point xq on the selectors and the weights coef on the slots of
    /// circuit id
    Hint { zone: Option<usize>, sel: [Fv; 3], xq: Vec<Fv>, coef: Vec<Fv>, id: Vec<Fv>, glue: Mv, m_hat: Vec<[F; 64]> },
    /// points on the selectors and on (slot, id)
    Acc { xs: Vec<Fv>, cs: Vec<Fv> },
}
pub struct Claim {
    pub kind: Kind,
    pub xb: Vec<Fv>,
    pub xiw: Vec<Fv>,
    pub lam: Vec<Fv>,
    pub cb: Vec<Fv>,
    pub cw: Vec<Fv>,
    pub y: Fv,
    pub copy: usize,
}
impl Claim {
    pub fn acc(p: &[Fv], d: Dims, copy: usize) -> Claim {
        let n = d.nb;
        let s = |a: usize, l: usize| p[a..a + l].to_vec();
        Claim {
            kind: Kind::Acc { xs: s(n, 2), cs: s(2 * n + 30, 5 + d.ib) },
            xb: s(0, n),
            xiw: s(n + 2, 14),
            lam: s(n + 16, 6),
            cb: s(n + 22, n),
            cw: s(2 * n + 22, 8),
            y: p[len(d) - 1].clone(),
            copy,
        }
    }
}
fn eq(r: &[F]) -> Vec<F> {
    eq_table(r, F::ONE)
}
fn tab(r: &[Fv]) -> Vec<F> {
    eq(&vals(r))
}
fn eq0(r: &[F]) -> F {
    r.iter().fold(F::ONE, |s, x| s * (F::ONE + *x))
}
fn add2(a: [F; 2], b: [F; 2]) -> [F; 2] {
    [a[0] + b[0], a[1] + b[1]]
}

/// The prover's tables for one claim before the rounds.
struct Tables {
    sel: [F; 4],
    ew: Vec<F>,
    /// <m-hat_j, v_wd>
    k: [F; 64],
    /// the plain part: row weights and M(v), index selector + 4 block
    er: Vec<F>,
    mv: Vec<F>,
    /// the table B
    b: [F; 64],
}
fn tables(r: &Registry, x: &Claim) -> Tables {
    let (xb, cb, iw) = (vals(&x.xb), vals(&x.cb), vals(&x.xiw));
    let mut mv = vec![F::ZERO; 4 << xb.len()];
    match &x.kind {
        Kind::Hint { zone, sel, xq, coef, glue, m_hat, .. } => {
            let ew = tab(&x.cw);
            let (k, f) = (contract(m_hat, &ew), block_factor(&xb, *zone, &cb));
            glue.expand(&vals(coef), &mut mv);
            Tables {
                sel: [sel[0].v, sel[1].v, sel[2].v, F::ZERO],
                ew,
                k,
                er: eq(&[vals(xq), xb].concat()),
                mv,
                b: std::array::from_fn(|j| k[j] * f[j]),
            }
        }
        Kind::Acc { xs, cs } => {
            let (s, es, ew) = (tab(xs), tab(cs), tab(&x.cw));
            for (id, v) in rights(r, cs.len() - 5, &ew, &eq(&cb)).iter().skip(1) {
                v.expand(&es[NS * id..], &mut mv);
            }
            let ew: Vec<F> = ew.iter().map(|e| *e * es[0]).collect();
            let er = eq_table(&[vals(xs), xb.clone()].concat(), eq0(&iw));
            let (k, f) = (contract(&m_hat([s[0], s[1], s[2]], &iw[..6], &iw[6..]), &ew), block_factor(&xb, None, &cb));
            let mut b: [F; 64] = std::array::from_fn(|j| k[j] * f[j]);
            b[0] += dot(&er, &mv);
            Tables { sel: s.try_into().unwrap(), ew, k, er, mv, b }
        }
    }
}
/// Evaluates P for an accumulator.
pub fn decide(r: &Registry, d: Dims, acc: &[u64]) -> bool {
    if acc.len() != 3 * len(d) {
        return false;
    }
    let c = Cx::native();
    let x = Claim::acc(&acc.chunks(3).map(|w| c.cf(F([w[0], w[1], w[2]]))).collect::<Vec<_>>(), d, 0);
    dot(&phi(&vals(&x.lam)), &tables(r, &x).b) == x.y.v
}

/// The polynomial sum_j pre_j prod_b a_b(Y_b) (1 + s_bj + Y_b), where a_b is linear with the values a_b.0 at 0 and
/// a_b.1 at 1.
struct Products {
    pre: [F; 64],
    s: Vec<[F; 64]>,
    a: Vec<(F, F)>,
    suffix: Vec<[F; 64]>,
}
impl Products {
    fn new(pre: [F; 64], s: Vec<[F; 64]>, a: Vec<(F, F)>) -> Products {
        let mut suffix = vec![[F::ONE; 64]; a.len()];
        for b in (1..a.len()).rev() {
            suffix[b - 1] = std::array::from_fn(|j| suffix[b][j] * (a[b].0 + (a[b].0 + a[b].1) * s[b][j]));
        }
        Products { pre, s, a, suffix }
    }
    fn message(&self, b: usize) -> [F; 2] {
        let w: Vec<F> = (0..64).map(|j| self.pre[j] * self.suffix[b][j]).collect();
        let t = w.iter().fold(F::ZERO, |s, x| s + *x);
        [self.a[b].0 * (t + dot(&w, &self.s[b])), (self.a[b].0 + self.a[b].1) * t]
    }
    fn bind(&mut self, b: usize, r: F) {
        let a = self.a[b].0 + r * (self.a[b].0 + self.a[b].1);
        for j in 0..64 {
            self.pre[j] = self.pre[j] * a * (self.s[b][j] + r + F::ONE);
        }
    }
}
fn padded(v: &[Fv], n: usize) -> Vec<F> {
    let mut v = vals(v);
    v.resize(n, F::ZERO);
    v
}

/// Plain rounds on n variables, for sums of products and for pairs of tables, with coefficients k, in which the
/// variable has the given stride.
fn block_rounds(
    c: &mut Cx,
    tr: &mut Tr,
    t: &mut Fv,
    pr: &mut [Products],
    ps: &mut [(Vec<F>, Vec<F>)],
    k: &[F],
    stride: usize,
    n: usize,
    out: &mut Vec<Kv>,
) -> Vec<Fv> {
    (0..n)
        .map(|b| {
            for p in ps.iter_mut() {
                if p.0.len() == stride {
                    p.0.resize(2 * stride, F::ZERO);
                    p.1.resize(2 * stride, F::ZERO);
                }
            }
            let m = ps
                .par_iter()
                .zip(k)
                .map(|(p, k)| {
                    let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
                    for (u, v) in p.0.chunks(2 * stride).zip(p.1.chunks(2 * stride)) {
                        for i in 0..stride {
                            s0.acc(u[i].wide(&v[i]));
                            s2.acc((u[i] + u[stride + i]).wide(&(v[i] + v[stride + i])));
                        }
                    }
                    [s0.red() * *k, s2.red() * *k]
                })
                .chain(pr.par_iter().map(|p| p.message(b)))
                .reduce(|| [F::ZERO; 2], add2);
            let r = round(c, tr, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, t);
            out.extend_from_slice(&tr.st[..3]);
            let f = |v: &mut Vec<F>| {
                let h = v.len() / 2;
                for i in 0..h {
                    let j = 2 * i - i % stride;
                    v[i] = v[j] + r.v * (v[j] + v[j + stride]);
                }
                v.truncate(h);
            };
            ps.par_iter_mut().for_each(|p| {
                f(&mut p.0);
                f(&mut p.1);
            });
            pr.par_iter_mut().for_each(|p| p.bind(b, r.v));
            r
        })
        .collect()
}

/// Six batched skew rounds. Up rounds take the twists of object o from its claim, and down rounds share tau.
fn skew_rounds(
    c: &mut Cx,
    tr: &mut Tr,
    t: &mut Fv,
    cl: &[Claim],
    g: &mut [Fv],
    tw: &mut [Twisted],
    tau: Option<&[Fv]>,
    off: F,
    out: &mut Vec<Kv>,
) -> Vec<Fv> {
    (0..6)
        .map(|b| {
            let h = if tau.is_some() { 1 << b } else { 32 >> b };
            let gb: Vec<Fv> = cl
                .iter()
                .zip(&*g)
                .map(|(x, g)| {
                    c.copy(x.copy, |c| match tau {
                        None => {
                            let u = c.mul(g, &x.lam[5 - b]);
                            squarings(c, &u, h)
                        }
                        Some(tau) => {
                            let gb = c.elem(frob(g.v * tau[b].v, -(h as i32)) + off);
                            let u = squarings(c, &gb, h - 1);
                            c.dot_eq(&[(&u, &u), (g, &tau[b])], &Fv::default());
                            gb
                        }
                    })
                })
                .collect();
            let [y, z] = tw
                .par_iter()
                .enumerate()
                .map(|(o, x)| {
                    let (t0, t1) = x.halves();
                    [gb[o].v * t1, g[o].v * t1 + gb[o].v * t0]
                })
                .reduce(|| [F::ZERO; 2], add2);
            // an up round sends sigma^-h(Y) in place of Y
            let sent = if tau.is_some() { y } else { frob(y, -(h as i32)) };
            let m = tr.elems(c, &mut Rd { p: &[sent.0, z.0].concat(), i: 0 }, 2);
            let l = tr.chal();
            out.extend_from_slice(&tr.st[..3]);
            let s = squarings(c, &m[0], h);
            let (sy, y) = if tau.is_some() { (&s, &m[0]) } else { (&m[0], &s) };
            let u = c.mul_add(&l, y, &m[1]);
            *t = c.mul_add(&l, &u, &t.add(sy));
            for ((x, g), gb) in cl.iter().zip(g.iter_mut()).zip(&gb) {
                *g = c.copy(x.copy, |c| c.mul_add(&l, gb, g));
            }
            tw.par_iter_mut().for_each(|x| x.fold(l.v));
            l
        })
        .collect()
}

/// Returns the new accumulator. Without a registry it only lays out the circuit. An honest prover has the default fg.
pub fn accumulate(c: &mut Cx, reg: Option<&Registry>, dm: Dims, tr: &mut Tr, cl: &[Claim], fg: Forge) -> Vec<Kv> {
    let (nb, ib, z) = (dm.nb, dm.ib, Fv::default());
    let live = if reg.is_some() { cl } else { &cl[..0] };
    let (mut x_out, mut lam_out, mut col_out, mut skip) = (vec![], vec![], vec![], vec![]);
    // step 1; each copy of the child's verifier holds its own powers of gamma
    let pw = powers(c, &tr.chal(), cl.len() - 1);
    let mut t = c.dot(cl.iter().map(|x| &x.y).zip(&pw), &z);
    let g0: Vec<Fv> = cl
        .iter()
        .zip(&pw)
        .map(|(x, p)| {
            let e = c.copy(x.copy, |c| c.elem(p.v + F::k(fg.power as u64)));
            c.eq(&e, p);
            e
        })
        .collect();
    let mut g = g0.clone();
    let mut tb: Vec<Tables> = live.par_iter().map(|x| tables(reg.unwrap(), x)).collect();
    // step 2
    let mut tw: Vec<Twisted> = live.iter().zip(&tb).map(|(x, y)| Twisted::up(&vals(&x.lam), &y.b)).collect();
    let mut tau = skew_rounds(c, tr, &mut t, cl, &mut g, &mut tw, None, F::ZERO, &mut skip);
    tau.reverse();
    let ps_tau = psi(&DOWN, &vals(&tau));
    // step 3: blocks
    let hint = |x: &Claim| matches!(x.kind, Kind::Hint { .. });
    let conj: Vec<Vec<[F; 64]>> =
        live.iter().map(|x| padded(&x.cb, nb).into_iter().map(conjugates).collect()).collect();
    let mut pr: Vec<Products> = (0..live.len())
        .into_par_iter()
        .flat_map_iter(|o| {
            let xb = padded(&live[o].xb, nb);
            let pre = std::array::from_fn(|j| g[o].v * ps_tau[j] * frob(tb[o].k[j], j as i32));
            let mut v = vec![Products::new(pre, conj[o].clone(), xb.iter().map(|x| (*x + F::ONE, *x)).collect())];
            if let Kind::Hint { zone: Some(k0), .. } = live[o].kind {
                v.push(Products::new(
                    pre,
                    conj[o].clone(),
                    xb.iter().enumerate().map(|(b, x)| (*x + F::ONE, if b < k0 { *x } else { F::ZERO })).collect(),
                ));
            }
            v
        })
        .collect();
    let k: Vec<F> = (0..live.len()).map(|o| if hint(&live[o]) { g0[o].v } else { g[o].v }).collect();
    let mut ps: Vec<_> = tb.iter_mut().map(|y| (std::mem::take(&mut y.er), std::mem::take(&mut y.mv))).collect();
    let xb = block_rounds(c, tr, &mut t, &mut pr, &mut ps, &k, 4, nb, &mut x_out);
    let xbv = vals(&xb);
    for (p, k) in ps.iter_mut().zip(k) {
        for e in p.0.iter_mut() {
            *e = *e * k;
        }
    }
    // step 3: selectors, then bits and words, on one block
    let one: Vec<(F, Vec<F>, [Vec<F>; 3])> = (0..live.len())
        .into_par_iter()
        .map(|o| {
            let x = &live[o];
            let mut lam = ps_tau.clone();
            for b in 0..nb {
                for j in 0..64 {
                    lam[j] = lam[j] * (conj[o][b][j] + xbv[b] + F::ONE);
                }
            }
            let map = frobenius_sum(&lam, false);
            let mut zc = vec![F::ZERO; 1 << 14];
            for i in 0..64 {
                for w in 0..J_AUX {
                    zc[256 * i + w] = apply_map(&map, tb[o].ew[w].mulk(dual_basis()[i]));
                }
            }
            let m = std::array::from_fn(|k| {
                let mut v = vec![F::ZERO; 1 << 14];
                apply_matrix(k, &zc, |i, w, s| v[i + 64 * w] = s);
                v
            });
            let zone = if let Kind::Hint { zone, .. } = x.kind { zone } else { None };
            (g[o].v * block_factor(&vals(&x.xb), zone, &xbv)[0], tab(&x.xiw), m)
        })
        .collect();
    for (o, (u, e, m)) in one.iter().enumerate() {
        ps.push((
            tb[o].sel.iter().map(|s| *s * *u).collect(),
            vec![dot(e, &m[0]), dot(e, &m[1]), dot(e, &m[2]), F::ZERO],
        ));
    }
    let xs = rounds(c, tr, &mut t, &mut ps, 2, &mut x_out);
    let es = tab(&xs);
    let n = live.len();
    let plain: Vec<F> = (0..n).map(|o| ps[o].1[0]).collect();
    let hints = (0..n).filter(|o| hint(&live[*o])).fold(F::ZERO, |s, o| s + ps[o].0[0] * ps[o].1[0]);
    ps = one
        .into_par_iter()
        .enumerate()
        .map(|(o, (_, e, m))| {
            let u = ps[n + o].0[0];
            let k = es[..3].iter().map(|s| *s * u).collect::<Vec<_>>();
            let mut d = vec![F::ZERO; 1 << 14];
            for i in 0..64 * RW {
                let mut s = m[0][i].wide(&k[0]);
                s.acc(m[1][i].wide(&k[1]));
                s.acc(m[2][i].wide(&k[2]));
                d[i] = s.red();
            }
            if !hint(&live[o]) {
                d[0] += u * plain[o];
            }
            (e, d)
        })
        .collect();
    if n > 0 {
        ps.push((vec![hints], vec![F::ONE]));
    }
    let xiw = rounds(c, tr, &mut t, &mut ps, 14, &mut x_out);
    // the extensions of u and u' at x
    let (e4, e0) = (eq_tab(c, &xs, 4), eq_at(c, &xiw, 0));
    let mut tails = std::collections::HashMap::new();
    for x in cl {
        let mut want = vec![(x.xb.len(), nb)];
        if let Kind::Hint { zone: Some(k0), .. } = x.kind {
            want.push((k0, x.xb.len()));
        }
        for r in want {
            if !tails.contains_key(&r) {
                let e = eq_at(c, &xb[r.0..r.1], 0);
                tails.insert(r, e);
            }
        }
    }
    let mut gp = vec![];
    for (o, x) in cl.iter().enumerate() {
        c.copy(x.copy, |c| {
            let nu = x.xb.len();
            let f = eq_pad(c, &x.xb, &xb[..nu]);
            let tail: Vec<Fv> = (nu < nb).then(|| tails[&(nu, nb)].clone()).into_iter().collect();
            let mut u = eq_pad(c, &x.xiw, &xiw);
            u.push(g[o].clone());
            match &x.kind {
                Kind::Acc { xs: p, .. } => {
                    u.extend(f);
                    u.extend(tail);
                    u.extend(eq_pad(c, p, &xs));
                    gp.push(Fv::default());
                }
                Kind::Hint { zone, sel, xq, .. } => {
                    let k0 = zone.unwrap_or(nu);
                    let low = prod(c, &[&f[..k0], &tail].concat());
                    let mut v = eq_pad(c, xq, &xs);
                    v.extend([g0[o].clone(), e0.clone(), low.clone()]);
                    if k0 < nu {
                        let (high, zx) = (prod(c, &f[k0..]), eq_at(c, &x.xb[k0..], 0));
                        u.push(c.mul_add(&zx, &tails[&(k0, nu)], &high));
                        v.push(high);
                    }
                    u.push(low);
                    u.push(c.dot(sel.iter().zip(&e4), &z));
                    gp.push(prod(c, &v));
                }
            }
            g[o] = prod(c, &u);
        });
    }
    // step 4
    let iw = vals(&xiw);
    let mx = if n > 0 { m_hat([es[0], es[1], es[2]], &iw[..6], &iw[6..]) } else { vec![] };
    let kx: Vec<[F; 64]> = tb.par_iter().map(|y| contract(&mx, &y.ew)).collect();
    tw = (0..n)
        .map(|o| {
            let f = block_factor(&xbv, None, &vals(&live[o].cb));
            let mut b: Vec<F> = (0..64).map(|j| kx[o][j] * f[j]).collect();
            if !hint(&live[o]) {
                b[0] += eq0(&iw) * plain[o];
            }
            Twisted::down(&vals(&tau), &b)
        })
        .collect();
    let lam = skew_rounds(c, tr, &mut t, cl, &mut g, &mut tw, Some(&tau), F::k(fg.root as u64), &mut lam_out);
    let ph = phi(&vals(&lam));
    // step 5. For each claim, sw holds the weights of Upsilon's term on (slot, id).
    let sw: Vec<Vec<F>> = (0..n)
        .map(|o| match &live[o].kind {
            Kind::Acc { cs, .. } => eq_table(&vals(cs), g[o].v),
            Kind::Hint { coef, id, .. } => {
                let mut s: Vec<F> =
                    eq_table(&vals(id), gp[o].v).iter().flat_map(|e| coef.iter().map(move |k| k.v * *e)).collect();
                s[0] += g[o].v;
                s
            }
        })
        .collect();
    let inv: Vec<[F; 64]> = xbv.iter().map(|x| inverse_conjugates(*x)).collect();
    pr = (0..n)
        .into_par_iter()
        .map(|o| {
            Products::new(
                std::array::from_fn(|j| g[o].v * ph[j] * kx[o][j]),
                inv.clone(),
                padded(&live[o].cb, nb).iter().map(|x| (*x + F::ONE, *x)).collect(),
            )
        })
        .collect();
    // eq(x)^T N as lists of entries (global, repeated), with the low row factors of each circuit
    let (mut lm, mut rl): (Vec<[Vec<(u32, F)>; 2]>, Vec<Vec<F>>) = (vec![], vec![]);
    let ew: Vec<Vec<F>> = live.iter().map(|x| tab(&x.cw)).collect();
    if let Some(r) = reg {
        let (er, e0) = (eq(&[vals(&xs), xbv.clone()].concat()), eq0(&iw));
        let mg: Vec<_> = (0..1 << ib).map(|id| marg(&er, r.c[id].as_ref().map_or(nb + 2, |c| c.kb))).collect();
        lm = (0..NS << ib)
            .into_par_iter()
            .map(|s| {
                let mut o = [vec![], vec![]];
                if let Some(ci) = &r.c[s / NS] {
                    left(ci, s % NS, e0, &er, &mg[s / NS].0, |v, loc, u| o[loc as usize].push((v, u)));
                }
                o
            })
            .collect();
        rl = mg.into_iter().map(|m| m.1).collect();
    }
    ps = (0..n)
        .into_par_iter()
        .map(|o| {
            let eb = tab(&live[o].cb);
            let mut nn = vec![Wide::zero(); eb.len()];
            for (id, es) in sw[o].chunks(NS).enumerate() {
                let mut nl = vec![];
                for (s, e) in es.iter().enumerate() {
                    let y = &lm[id * NS + s];
                    if e.is_zero() || y[0].len() + y[1].len() == 0 {
                        continue;
                    }
                    let ej: Vec<F> = ew[o].iter().map(|y| *y * *e).collect();
                    for y in &y[0] {
                        nn[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255]));
                    }
                    if !y[1].is_empty() {
                        let kb = rl[id].len().trailing_zeros();
                        nl.resize(nn.len() >> kb, Wide::zero());
                        for y in &y[1] {
                            nl[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255]));
                        }
                    }
                }
                for (a, u) in nn.chunks_mut(rl[id].len()).zip(&nl) {
                    let u = u.red();
                    for (a, e) in a.iter_mut().zip(&rl[id]) {
                        a.acc(u.wide(e));
                    }
                }
            }
            (eb, nn.iter().map(|w| w.red()).collect())
        })
        .collect();
    let br = block_rounds(c, tr, &mut t, &mut pr, &mut ps, &vec![F::ONE; n], 1, nb, &mut col_out);
    let eb = tab(&br);
    let mut pm: Vec<Vec<F>> = lm
        .par_iter()
        .enumerate()
        .map(|(s, o)| {
            let mut w = vec![Wide::zero(); 256];
            for y in &o[0] {
                w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8]));
            }
            if !o[1].is_empty() {
                let kb = rl[s / NS].len().trailing_zeros() as usize;
                let eh = eq_table(&vals(&br[kb..]), dot(&tab(&br[..kb]), &rl[s / NS]));
                for y in &o[1] {
                    w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb]));
                }
            }
            w.iter().map(|x| x.red()).collect()
        })
        .collect();
    if n > 0 {
        let f = block_factor(&xbv, None, &vals(&br));
        let k: Vec<F> = (0..64).map(|j| ph[j] * f[j]).collect();
        for (a, m) in pm[0].iter_mut().zip(&mx) {
            *a = dot(m, &k);
        }
    }
    ps = (0..n)
        .into_par_iter()
        .map(|o| {
            let mut nn = vec![F::ZERO; 256];
            for (e, m) in sw[o].iter().zip(&pm) {
                if !e.is_zero() {
                    for j in 0..256 {
                        nn[j] += *e * m[j];
                    }
                }
            }
            (ew[o].iter().map(|y| *y * ps[o].0[0]).collect(), nn)
        })
        .collect();
    let wr = rounds(c, tr, &mut t, &mut ps, 8, &mut col_out);
    if n > 0 {
        let mut v = vec![F::ZERO; NS << ib];
        for (s, p) in sw.iter().zip(&ps) {
            for (a, e) in v.iter_mut().zip(s) {
                *a += *e * p.0[0];
            }
        }
        let e = tab(&wr);
        ps = vec![(v, pm.iter().map(|m| dot(m, &e)).collect())];
    }
    let sr = rounds(c, tr, &mut t, &mut ps, 5 + ib, &mut col_out);
    // the extension of Upsilon at x'
    let e32 = eq_tab(c, &sr[..5], NS);
    let e00 = {
        let u = eq_at(c, &sr[5..], 0);
        c.mul(&u, &e32[0])
    };
    let mut ups = Fv::default();
    for (o, x) in cl.iter().enumerate() {
        let u = c.copy(x.copy, |c| {
            let mut f = eq_pad(c, &x.cb, &br);
            f.extend(eq_pad(c, &x.cw, &wr));
            match &x.kind {
                Kind::Acc { cs, .. } => {
                    f.extend(eq_pad(c, cs, &sr));
                    f.push(g[o].clone());
                }
                Kind::Hint { coef, id, .. } => {
                    let mut v = eq_pad(c, id, &sr[5..]);
                    v.push(c.dot(coef.iter().zip(&e32), &z));
                    let v = prod(c, &v);
                    f.push(c.dot([(&g[o], &e00), (&gp[o], &v)], &z));
                }
            }
            prod(c, &f)
        });
        ups.acc(&u);
    }
    let y = if fg.solve { t.v * ups.v.inv() } else { ps.first().map_or(F::ZERO, |p| p.1[0]) }.0.map(|w| c.word(w));
    c.enforce(&ups, &Fv::pack(&y), &t);
    [x_out, lam_out, col_out, y.to_vec()].concat()
}
