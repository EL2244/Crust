//! Row carry: prover, verifier, decider, export. The trace is a synthetic matrix with three linear claims.
use crate::{
    field::*,
    hash::*,
    pcs::*,
    poly::*,
    stmt::{Rel::*, *},
};
#[derive(Clone)]
pub struct Obj<F> {
    pub h: Handle<F>,
    pub com: Com<F>,
    pub st: Stmt<F>,
    pub pf: Vec<Dg>,
    pub lists: Vec<Option<Vec<F>>>,
    pub zeta: F,
}
/// Prover options. `reuse` is an optimization for the honest prover; the other fields let the attack tests cheat.
pub struct Cheat<'a, F> {
    pub bad_trace: bool,
    pub sc: bool,
    pub fix_a: bool,
    /// Compute the codeword of a Copy, Union or one-element Insert point by point from the children's exact codewords.
    /// For an honest step this is the same word that a fresh encoding gives.
    pub reuse: bool,
    /// (folded child word, residual weight, residual claim) -> g^1; then changes to the output word W2 and to the pins
    pub g1: Option<&'a dyn Fn(&[F], &[F], F) -> Vec<F>>,
    pub w2: Option<&'a dyn Fn(&mut Vec<F>)>,
    pub pins: Option<&'a dyn Fn(F, &mut Vec<F>)>,
}
impl<F> Default for Cheat<'_, F> {
    fn default() -> Self {
        Cheat { bad_trace: false, sc: false, fix_a: false, reuse: false, g1: None, w2: None, pins: None }
    }
}
type Term<F> = (Pt<F>, Pt<F>, F); // row factors, column factors, value
fn sel<F: Fld>(i: usize, n: usize) -> Pt<F> {
    (0..n).map(|b| if i >> b & 1 == 1 { None } else { Some(F::ZERO) }).collect()
}
fn mu<F>(st: &Stmt<F>) -> (usize, usize) {
    (st.ch.iter().map(|c| lg(c.ty.len())).max().unwrap_or(0), lg(st.ch.len()))
}
/// Synthetic PIOP output: T[0] = digest of x; rows 0..3 sum to zero; one sent evaluation.
fn t_terms<F: Fld>(p: &Par, x: F, r: F, v: F) -> Vec<Term<F>> {
    let s = some(&spt(r, p.c0.lk + p.lm0));
    let mut q = sel(0, p.lm0);
    q[0] = Some(F::ONE);
    q[1] = Some(F::ONE);
    vec![
        (sel(0, p.lm0), sel(0, p.c0.lk), x),
        (q, s[..p.c0.lk].to_vec(), F::ZERO),
        (s[p.c0.lk..].to_vec(), s[..p.c0.lk].to_vec(), v),
    ]
}
fn n_terms<F: Fld>(p: &Par, st: &Stmt<F>) -> Vec<Term<F>> {
    let ((m, mc), lk) = (mu(st), p.c1.lk);
    st.ch
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let mut r = some(&c.rho[lk..]);
            r.resize(m, Some(F::ZERO));
            r.extend(sel(i, mc));
            (r, some(&c.rho[..lk]), c.v)
        })
        .chain(st.e.iter().map(|e| (sel(e.0.0 << m | e.0.1, m + mc), some(&spt(e.1, lk)), e.2)))
        .collect()
}
fn pows<F: Fld>(g: F, n: usize) -> Vec<F> {
    let mut v = vec![F::ONE, g];
    for i in 2..n {
        v.push(v[i - 1] * g);
    }
    v.truncate(n);
    v
}
fn batch<F: Fld>(v: impl DoubleEndedIterator<Item = F>, g: F) -> F {
    v.rev().reduce(|s, x| s * g + x).unwrap_or(F::ZERO)
}
fn sent<F>(p: &Par, st: &Stmt<F>) -> usize {
    st.rels.iter().filter(|r| matches!(r, Split(..)) || p.weak.unabsorbed && matches!(r, Diff(..))).count()
}
fn nclaims<F>(st: &Stmt<F>) -> usize {
    1 + st
        .rels
        .iter()
        .map(|r| match r {
            Split(..) => 2,
            Union(..) | Diff(..) | Insert(..) | Copy(..) => 1,
            _ => 0,
        })
        .sum::<usize>()
}
fn psi<F: Fld>(p: &Par, st: &Stmt<F>, ty: &[Ty], z: F, pins: &[F]) -> Res<()> {
    let off = st.off(p);
    let at = |o: &usize| off + o + ty[..off + o].iter().filter(|t| **t == Ty::Half).count();
    let lin = |a: &F, s: &bool| *a * z + if *s { F::tr_one() } else { F::ZERO };
    for r in &st.rels {
        need(
            match r {
                Base(o, s, _) => pins[at(o)] == s.iter().map(|t| z + *t).reduce(|a, b| a * b).unwrap_or(F::ONE),
                Part1(o, h, a, s) => {
                    let (u, q) = (pins[at(h)], pins[at(h) + 1]);
                    pins[at(o)] == u * (u + q) + lin(a, s) * (q * q)
                }
                Part2(o, u, h, a, s) => {
                    let u = pins[at(u)];
                    u * u + u + lin(a, s) == pins[at(o)] * pins[at(h)]
                }
                _ => true,
            },
            "psi",
        )?;
    }
    Ok(())
}
/// Claims at the points of D1: values, constant row weights, and rows with a per-point weight.
struct Qc<F> {
    v: Vec<F>,
    cw: Vec<(usize, F)>,
    var: Vec<(usize, F)>,
    wt: Vec<Vec<F>>,
}
fn qclaims<F: Fld>(
    p: &Par,
    st: &Stmt<F>,
    rb: &[F],
    xs: &[u64],
    lv: &[Vec<Vec<F>>],
    a: &[F],
    d: &[F],
    fo: bool,
    re: bool,
) -> Res<Qc<F>> {
    let ((m, _), off, ns) = (mu(st), st.off(p), sent(p, st));
    let n = ((st.ch.len() - 1) << m) + st.ch.last().unwrap().ty.len();
    let cf = if fo { coefs(rb, n) } else { vec![F::ZERO; n] };
    let mut q = Qc { v: vec![], cw: if fo { vec![(off - 1, F::ONE)] } else { vec![] }, var: vec![], wt: vec![] };
    for (j, &x) in xs.iter().enumerate() {
        let (mut c, mut v, mut wt, mut cw, mut var) = (cf.clone(), F::ZERO, vec![], vec![], vec![]);
        let (mut dn, mut an) = (d[1..].iter().copied(), a[j * ns..].iter().copied());
        let w = |r: &Ref| lv[r.0][j][r.1];
        let ix = |r: &Ref| r.0 << m | r.1;
        for r in st.rels.iter().filter(|_| re) {
            if let Equal(l, r) = r {
                need(w(l) == w(r), "equal")?;
            }
            if matches!(r, Equal(..) | Base(..) | Part1(..) | Part2(..)) {
                continue;
            }
            let e = dn.next().unwrap();
            match r {
                Union(o, l, r) => {
                    cw.push((off + o, e));
                    c[ix(r)] += e * w(l)
                }
                Diff(o, l, r) if p.weak.unabsorbed => {
                    let u = an.next().unwrap();
                    need(u * w(r) == w(l), "sent value")?;
                    cw.push((off + o, e));
                    v += e * u
                }
                Diff(o, l, r) => {
                    var.push((off + o, e));
                    wt.push(w(r));
                    c[ix(l)] += e
                }
                Insert(o, l, s) => {
                    cw.push((off + o, e));
                    c[ix(l)] += s.iter().fold(e, |y, t| y * (F::dom(x) + *t))
                }
                Copy(o, l) => {
                    cw.push((off + o, e));
                    c[ix(l)] += e
                }
                Split(o, o1, l) => {
                    let (u, e1) = (an.next().unwrap(), dn.next().unwrap());
                    cw.push((off + o, e));
                    v += e * u;
                    var.push((off + o1, e1));
                    wt.push(u);
                    c[ix(l)] += e1
                }
                _ => {}
            }
        }
        for (i, l) in lv.iter().enumerate() {
            let s = (i == 0 && c[0] == F::ONE) as usize;
            if s == 1 {
                v += l[j][0];
            }
            v += F::dot(&c[(i << m) + s..], &l[j][s..]);
        }
        q.v.push(v);
        q.wt.push(wt);
        if j == 0 {
            q.cw.extend(cw);
            q.var = var;
        }
    }
    Ok(q)
}
/// Claims off the domains: (sparse row weights, column factors) and their batched value.
fn statics<F: Fld>(
    p: &Par,
    st: &Stmt<F>,
    ty: &[Ty],
    ra: Vec<(F, Pt<F>)>,
    rb: Vec<(F, Pt<F>)>,
    cl: [F; 2],
    z: F,
    pins: &[F],
    d: &[F],
) -> (Vec<(Vec<(usize, F)>, Pt<F>)>, F) {
    let (lk, off) = (p.c1.lk, st.off(p));
    let mut t: Vec<(Vec<(usize, F)>, Pt<F>)> = ra
        .into_iter()
        .map(|(c, q)| (tensor(&q[lk..], c).into_iter().enumerate().collect(), q[..lk].to_vec()))
        .collect();
    t.extend(rb.into_iter().map(|(c, q)| (vec![(off - 1, c * d[1])], q)));
    let (mut u, mut i) = ([vec![], vec![], vec![]], 2);
    for (r, y) in ty.iter().enumerate() {
        for s in if *y == Ty::Half { 1..3 } else { 0..1 } {
            u[s].push((r, d[i]));
            i += 1;
        }
    }
    let zp = some(&spt(z, lk));
    for (s, u) in u.into_iter().enumerate() {
        let mut q = zp.clone();
        if s > 0 {
            q[lk - 1] = sel(s - 1, 1)[0];
        }
        if !u.is_empty() {
            t.push((u, q));
        }
    }
    for e in &st.ey {
        t.push((vec![(off + e.0, d[i])], some(&spt(e.1, lk))));
        i += 1;
    }
    (t, batch(cl.iter().chain(pins).copied().chain(st.ey.iter().map(|e| e.2)), d[1]))
}
fn shape<F>(p: &Par, st: &Stmt<F>) -> Vec<(usize, usize)> {
    let mut s = vec![(p.c0.t, p.c0.ln())];
    if !st.ch.is_empty() {
        for _ in 0..1 + p.weak.indep as usize {
            s.push((p.c1.t, p.c1.ln()));
        }
    }
    s
}

pub fn verify<F: Fld>(p: &Par, st: &Stmt<F>, pf: &[Dg]) -> Res<Handle<F>> {
    let ty = st.types(p)?;
    let mut tr = st.start(p, pf.to_vec());
    let ((m, mc), lk) = (mu(st), p.c1.lk);
    let x = tr.cf();
    let rt0 = tr.recv()?;
    let r = tr.cf();
    let v = tr.recvf(1)?[0];
    let tm = [t_terms(p, x, r, v), n_terms(p, st)];
    let g = tr.cf();
    let mut cl = [0, 1].map(|s| batch(tm[s].iter().map(|t| t.2), g));
    let nv = [p.lm0, m + mc];
    let mut rr = nv.map(|n| vec![F::ZERO; n]);
    for i in 0..nv[0].max(nv[1]) {
        let ms = [tr.recvf(2 * (i < nv[0]) as usize)?, tr.recvf(2 * (i < nv[1]) as usize)?];
        let r = tr.cf();
        for s in 0..2 {
            if i < nv[s] {
                cl[s] = next(cl[s], &ms[s], r);
                rr[s][nv[s] - 1 - i] = r;
            }
        }
    }
    let gp = pows(g, tm[1].len().max(3));
    let [ra, rb] = [0, 1]
        .map(|s| tm[s].iter().zip(&gp).map(|(t, c)| (wfold(&t.0, &rr[s], Some(*c)), t.1.clone())).collect::<Vec<_>>());
    let root = tr.recv()?;
    let z = tr.cf();
    let pins = tr.recvf(ty.len() + ty.iter().filter(|t| **t == Ty::Half).count())?;
    psi(p, st, &ty, z, &pins)?;
    let xs = tr.strata(p.g, false, &shape(p, st))?;
    let l0: Vec<Vec<F>> = tr.opened(&rt0, p.c0.ln(), 1 << p.lm0, p.c0.cap(), &xs[0])?;
    let mut lv = vec![];
    for x in &xs[1..] {
        lv.push(
            st.ch.iter().map(|c| tr.opened(&c.root, p.c1.ln(), c.ty.len(), p.c1.cap(), x)).collect::<Res<Vec<_>>>()?,
        );
    }
    let na = p.c1.t * sent(p, st);
    let a = if p.weak.unabsorbed { (0..na).map(|_| tr.hintf()).collect::<Res<Vec<F>>>()? } else { tr.recvf(na)? };
    let d = pows(tr.cf(), 1 + nclaims(st).max(2 + pins.len() + st.ey.len()));
    let gg = *d.last().unwrap();
    let q = lv
        .iter()
        .enumerate()
        .map(|(i, l)| qclaims(p, st, &rr[1], &xs[i + 1], l, &a, &d, i == 0, i + 1 == lv.len()))
        .collect::<Res<Vec<_>>>()?;
    let (s, sv) = statics(p, st, &ty, ra, rb, cl, z, &pins, &d);
    let ca = coefs(&rr[0], 1 << p.lm0);
    let mut c = batch(
        [sv].into_iter()
            .chain(l0.iter().map(|l| l[0] + F::dot(&ca[1..], &l[1..])))
            .chain(q.iter().flat_map(|q| q.v.iter().copied())),
        gg,
    );
    let mm = lg(ty.len());
    let mut rho = vec![F::ZERO; lk + mm];
    for i in (0..lk + mm).rev() {
        let h = tr.recvf(2)?;
        rho[i] = tr.cf();
        c = next(c, &h, rho[i]);
    }
    tr.done()?;
    let sl = coefs(&rho[lk..], 1 << mm);
    let rw = |u: &[(usize, F)]| u.iter().fold(F::ZERO, |s, x| s + x.1 * sl[(1 << mm) - 1 - x.0]);
    let mut w = F::ZERO;
    for (i, q) in q.iter().enumerate().rev() {
        let (rc, dv) = (rw(&q.cw), q.var.iter().map(|x| rw(&[*x])).collect::<Vec<_>>());
        let k = dv.is_empty();
        let h = batch(
            xs[i + 1]
                .iter()
                .zip(&q.wt)
                .map(|(x, t)| wfold(&dpt(*x, lk), &rho, if k { None } else { Some(rc + F::dot(&dv, t)) })),
            gg,
        );
        w = if i + 1 < lv.len() { w * gg.pow(p.c1.t as u64) } else { w } + if k { h * rc } else { h };
    }
    if !q.is_empty() {
        w = w * gg.pow(p.c0.t as u64);
    }
    w = gg * (w + sl[(1 << mm) - p.na()] * batch(xs[0].iter().map(|x| wfold(&dpt(*x, p.c0.lk), &rho, None)), gg));
    for (u, t) in &s {
        w += wfold(t, &rho, Some(rw(u)));
    }
    need(w != F::ZERO, "zero weight")?;
    Ok(Handle { root, rho, v: c * w.inv(), depth: st.depth, ty })
}

/// [row][term] arrays of values and weights for a sumcheck over row variables.
fn grid<F: Fld>(ys: &[Vec<F>], us: &[Vec<F>], n: usize) -> [Vec<F>; 2] {
    [ys, us].map(|a| (0..a.len() << n).map(|i| a[i % a.len()].get(i / a.len()).copied().unwrap_or(F::ZERO)).collect())
}
fn evals<F: Fld>(rows: &[&[F]], q: &Pt<F>) -> Vec<F> {
    let t = tensor(q, F::ONE);
    let n = deg(&t).map_or(0, |d| d + 1);
    rows.iter().map(|r| F::dot(r, &t[..n])).collect()
}
fn comb<F: Fld>(rows: &[&[F]], r: &[F], k: usize) -> Vec<F> {
    let mut g = rows[0].to_vec();
    for (c, v) in coefs(r, rows.len()).iter().zip(rows).skip(1) {
        for (x, y) in g.iter_mut().zip(*v) {
            *x += *c * *y;
        }
    }
    g.resize(k, F::ZERO);
    g
}
/// Round message; a cheating prover moves the error polynomial's two roots to 2 and 3.
fn msg<F: Fld>(a: &[Vec<F>; 2], cl: F, cheat: bool) -> [F; 2] {
    let mut m = round(&a[0], &a[1]);
    if cheat {
        let e = cl + F::dot(&a[0], &a[1]);
        m[0] += e * F::k(6);
        m[1] += e;
    }
    m
}
pub fn trace<F: Fld>(p: &Par, seed: u64) -> Vec<Vec<F>> {
    let mut r = Rng::new(seed);
    (0..1 << p.lm0).map(|_| r.fs(1 << p.c0.lk)).collect()
}
// Wall-clock phases of the last prove on this thread: trace, fold, encode W2, hash W2, pins and openings, final
// sumcheck.
thread_local! { pub static PH: std::cell::Cell<[f64; 6]> = const { std::cell::Cell::new([0.; 6]) }; }

pub fn prove<F: Fld>(
    p: &Par,
    st: Stmt<F>,
    ch: &[&Obj<F>],
    mut t: Vec<Vec<F>>,
    y: Vec<Vec<F>>,
    lists: Vec<Option<Vec<F>>>,
    ct: &Cheat<F>,
) -> Res<Obj<F>> {
    let (mut ph, mut t0) = (vec![], std::time::Instant::now());
    let mut lap = || {
        ph.push(t0.elapsed().as_secs_f64() * 1e3);
        t0 = std::time::Instant::now();
    };
    let ty = st.types(p)?;
    let mut tr = st.start(p, vec![]);
    let ((m, mc), lk, k) = (mu(&st), p.c1.lk, p.k());
    let x = tr.cf();
    t[0][0] = x;
    t[3] = (0..t[0].len()).map(|i| t[0][i] + t[1][i] + t[2][i]).collect();
    if ct.bad_trace {
        t[3][1] += F::ONE;
    }
    let c0 = Com::new(t, p.c0);
    tr.send(c0.tree.root);
    let r = tr.cf();
    let mut tt = t_terms(p, x, r, F::ZERO);
    let tr_rows = refs(&c0.m);
    let ye = evals(&tr_rows, &tt[2].1);
    tt[2].2 = F::dot(&ye, &tensor(&tt[2].0, F::ONE));
    tr.sendf(&[tt[2].2]);
    let ya = vec![evals(&tr_rows, &tt[0].1), ye.clone(), ye];
    lap();
    let mut nr: Vec<&[F]> = vec![];
    for (i, c) in ch.iter().enumerate() {
        nr.resize(i << m, &[]);
        nr.extend(refs(&c.com.m));
    }
    let tm = [tt, n_terms(p, &st)];
    let ys = [ya, tm[1].iter().map(|t| evals(&nr, &t.1)).collect()];
    let g = tr.cf();
    let mut cl = [0, 1].map(|s| batch(tm[s].iter().map(|t| t.2), g));
    let nv = [p.lm0, m + mc];
    let mut rr = nv.map(|n| vec![F::ZERO; n]);
    let gp = pows(g, tm[1].len().max(3));
    let mut gr =
        [0, 1].map(|s| grid(&ys[s], &tm[s].iter().zip(&gp).map(|(t, c)| tensor(&t.0, *c)).collect::<Vec<_>>(), nv[s]));
    for i in 0..nv[0].max(nv[1]) {
        let ms = [0, 1].map(|s| {
            if i < nv[s] {
                let h = msg(&gr[s], cl[s], ct.sc);
                tr.sendf(&h);
                h
            } else {
                [F::ZERO; 2]
            }
        });
        let r = tr.cf();
        for s in 0..2 {
            if i < nv[s] {
                cl[s] = next(cl[s], &ms[s], r);
                rr[s][nv[s] - 1 - i] = r;
                fold(&mut gr[s][0], r);
                foldw(&mut gr[s][1], r);
            }
        }
    }
    let [ra, rb] = [0, 1].map(|s| tm[s].iter().zip(&gr[s][1]).map(|(t, c)| (*c, t.1.clone())).collect::<Vec<_>>());
    let mut mm: Vec<Vec<F>> = comb(&tr_rows, &rr[0], 1 << p.c0.lk).chunks(k).map(|r| r.to_vec()).collect();
    if !ch.is_empty() {
        mm.push(if let Some(f) = ct.g1 {
            let c = coefs(&rr[1], 1 << nv[1]);
            let mut w = vec![F::ZERO; k];
            for (c, q) in &rb {
                for (x, y) in w.iter_mut().zip(tensor(q, *c)) {
                    *x += y;
                }
            }
            f(
                &(0..1 << p.c1.ln())
                    .map(|x| {
                        ch.iter().enumerate().fold(F::ZERO, |s, (i, o)| {
                            let n = o.com.m.len();
                            s + F::dot(&c[i << m..], &o.com.w[x * n..(x + 1) * n])
                        })
                    })
                    .collect::<Vec<_>>(),
                &w,
                cl[1],
            )
        } else {
            comb(&nr, &rr[1], k)
        });
    }
    mm.extend(y);
    let (rows, n) = (refs(&mm), mm.len());
    lap();
    let mut dr: Vec<Option<Box<dyn Fn(usize) -> F + Sync>>> = (0..n).map(|_| None).collect();
    let cw = |r: &Ref| {
        let (w, n, i) = (&ch[r.0].com.w, ch[r.0].com.m.len(), r.1);
        move |x: usize| w[x * n + i]
    };
    for r in st.rels.iter().filter(|_| ct.reuse) {
        match r {
            Copy(o, l) => dr[st.off(p) + o] = Some(Box::new(cw(l))),
            Union(o, l, r) => {
                let (l, r) = (cw(l), cw(r));
                dr[st.off(p) + o] = Some(Box::new(move |x| l(x) * r(x)))
            }
            Insert(o, l, s) if s.len() == 1 => {
                let (l, t) = (cw(l), s[0]);
                dr[st.off(p) + o] = Some(Box::new(move |x| l(x) * (F::dom(x as u64) + t)))
            }
            _ => {}
        }
    }
    let enc = encode_with(&rows, p.c1.b, &dr);
    drop(dr);
    lap();
    let alt = ct.w2.map(|f| {
        let mut w = enc.clone();
        f(&mut w);
        w
    });
    let tree = Tree::new(alt.as_ref().unwrap_or(&enc), n, p.c1.cap());
    lap();
    tr.send(tree.root);
    let z = tr.cf();
    let zs = spt(z, lk);
    let zt = tensor(&some(&zs[..lk - 1]), F::ONE);
    let hv = [0, k / 2].map(|o| rows.iter().map(|r| F::dot(&r[o..], &zt)).collect::<Vec<F>>());
    let full: Vec<F> = (0..n).map(|i| hv[0][i] + zs[lk - 1] * hv[1][i]).collect();
    let mut pins: Vec<F> =
        (0..n).flat_map(|i| if ty[i] == Ty::Half { vec![hv[0][i], hv[1][i]] } else { vec![full[i]] }).collect();
    if let Some(f) = ct.pins {
        f(z, &mut pins);
    }
    tr.sendf(&pins);
    let xs = tr.strata(p.g, true, &shape(p, &st))?;
    c0.tree.open(&c0.w, &xs[0], &mut tr);
    let at = |w: &[F], n: usize, x: &u64| w[*x as usize * n..(*x as usize + 1) * n].to_vec();
    let lv: Vec<Vec<Vec<Vec<F>>>> = xs[1..]
        .iter()
        .map(|x| {
            ch.iter()
                .map(|c| {
                    c.com.tree.open(&c.com.w, x, &mut tr);
                    x.iter().map(|x| at(&c.com.w, c.com.m.len(), x)).collect()
                })
                .collect()
        })
        .collect();
    let (mut a, mut free) = (vec![], None);
    if let Some(l) = lv.last() {
        for (j, x) in xs.last().unwrap().iter().enumerate() {
            for r in &st.rels {
                match r {
                    Split(o, ..) => {
                        free = Some(a.len());
                        a.push(enc[*x as usize * n + st.off(p) + o])
                    }
                    Diff(_, u, v) if p.weak.unabsorbed => {
                        if l[v.0][j][v.1] == F::ZERO {
                            free = Some(a.len());
                        }
                        a.push(l[u.0][j][u.1] * l[v.0][j][v.1].inv())
                    }
                    _ => {}
                }
            }
        }
    }
    let ap = tr.pf.len();
    if p.weak.unabsorbed {
        tr.pf.extend(a.iter().map(|x| x.to_w()))
    } else {
        tr.sendf(&a)
    }
    lap();
    let d = pows(tr.cf(), 1 + nclaims(&st).max(2 + pins.len() + st.ey.len()));
    let (gg, ml) = (*d.last().unwrap(), lg(n));
    let nres = ra.len() + rb.len();
    let (s, sv) = statics(p, &st, &ty, ra, rb, cl, z, &pins, &d);
    let ca = coefs(&rr[0], 1 << p.lm0);
    let nz = s.len() - st.ey.len();
    let mut ys: Vec<Vec<F>> = vec![];
    for (i, t) in s.iter().enumerate() {
        let y = if i == 2 {
            ys[1].clone()
        } else if i >= nres && i < nz {
            [&full, &hv[0], &hv[1]][i - nres].clone()
        } else {
            evals(&rows, &t.1)
        };
        ys.push(y);
    }
    ys.extend(
        xs.iter().flatten().map(|x| if *x >> p.c1.ln() == 0 { at(&enc, n, x) } else { evals(&rows, &dpt(*x, lk)) }),
    );
    let dense = |u: &mut dyn Iterator<Item = (usize, F)>| {
        let mut v = vec![F::ZERO; n];
        for (i, c) in u {
            v[i] += c;
        }
        v
    };
    let build = |a: &[F]| -> Res<(F, [Vec<F>; 2])> {
        let (mut c, mut pw) = (sv, F::ONE);
        let mut us: Vec<Vec<F>> = s.iter().map(|t| dense(&mut t.0.iter().copied())).collect();
        for x in &xs[0] {
            pw = pw * gg;
            c += pw * F::dot(&ca, &at(&c0.w, ca.len(), x));
            us.push(tensor(&dpt(*x >> lk, p.c0.lk - lk), pw));
        }
        for (i, l) in lv.iter().enumerate() {
            let q = qclaims(p, &st, &rr[1], &xs[i + 1], l, a, &d, i == 0, i + 1 == lv.len())?;
            for (v, wt) in q.v.iter().zip(&q.wt) {
                pw = pw * gg;
                c += pw * *v;
                us.push(dense(
                    &mut q
                        .cw
                        .iter()
                        .map(|x| (x.0, x.1 * pw))
                        .chain(q.var.iter().zip(wt).map(|(x, w)| (x.0, x.1 * *w * pw))),
                ));
            }
        }
        Ok((c, grid(&ys, &us, ml)))
    };
    if let (true, Some(j)) = (ct.fix_a, free) {
        let er = |a: &[F]| build(a).map(|(c, g)| c + F::dot(&g[0], &g[1]));
        let e0 = er(&a)?;
        a[j] += F::ONE;
        let e1 = er(&a)?;
        a[j] += e1 * (e0 + e1).inv();
        tr.pf[ap + j] = a[j].to_w();
    }
    let (mut c, mut gr) = build(&a)?;
    let mut rho = vec![F::ZERO; lk + ml];
    for i in (0..lk + ml).rev() {
        if i + 1 == lk {
            let mut w = vec![F::ZERO; k];
            let cs = &mut gr[1];
            cs[1] = cs[1] + cs[2];
            for (i, (t, c)) in s.iter().zip(cs.iter()).enumerate() {
                if i == 0 {
                    w[0] += *c
                } else if i != 2 {
                    for (x, y) in w.iter_mut().zip(tensor(&t.1, *c)) {
                        *x += y;
                    }
                }
            }
            dom_weights(&mut xs.iter().flatten().copied().zip(cs[s.len()..].iter().copied()).collect(), &mut w);
            gr = [comb(&rows, &rho[lk..], k), w];
        }
        let h = msg(&gr, c, ct.sc);
        tr.sendf(&h);
        rho[i] = tr.cf();
        c = next(c, &h, rho[i]);
        fold(&mut gr[0], rho[i]);
        foldw(&mut gr[1], rho[i]);
    }
    lap();
    PH.with(|c| c.set(std::array::from_fn(|i| ph[i])));
    Ok(Obj {
        h: Handle { root: tree.root, rho, v: c * gr[1][0].inv(), depth: st.depth, ty },
        com: Com { m: mm, w: alt.unwrap_or(enc), tree },
        st,
        pf: tr.pf,
        lists,
        zeta: z,
    })
}

/// Native decider for R_acc with exact encoding; returns the rebuilt commitment.
pub fn decide<F: Fld>(p: &Par, h: &Handle<F>, m: Vec<Vec<F>>) -> Res<Com<F>> {
    need(m.len() == h.ty.len() && m.iter().all(|r| r.len() == p.k()), "shape")?;
    need(mle(&comb(&refs(&m), &h.rho[p.c1.lk..], p.k()), &h.rho[..p.c1.lk]) == h.v, "acc claim")?;
    let c = Com::new(m, p.c1);
    need(c.tree.root == h.root, "root")?;
    Ok(c)
}

/// Closing proof. Public: (d, c, y). Witness of the closing circuit: handle, salt, tail proof.
pub fn close_z<F: Fld>(p: &Par, c: &Dg, d: &Dg) -> F {
    F::from_w(h3(
        tweak(T_CLOSE, 1, 0),
        &Z,
        if p.weak.close_noc { &Z } else { c },
        if p.weak.close_nod { &Z } else { d },
    ))
}
pub fn close_c(root: &Dg, salt: &[Dg; 2]) -> Dg {
    leaf(T_CLOSE, 0, 1, &[*root, salt[0], salt[1]])
}
/// The domain separator is a hash of the parameters' Debug text, so transcripts are specific to this crate.
fn close_start<F: Fld>(p: &Par, h: &Handle<F>, ex: &[(usize, F, F)], pf: Vec<Dg>) -> (Tr, Vec<(F, Pt<F>)>, F) {
    let id = format!("close{:?}{:?}{}", p, ex.iter().map(|e| e.0).collect::<Vec<_>>(), h.ty.len());
    let mut tr = Tr::new(unsafe { std::mem::transmute(*blake3::hash(id.as_bytes()).as_bytes()) }, pf);
    tr.abs(h.root);
    tr.absf(&h.rho);
    tr.absf(&[h.v]);
    for e in ex {
        tr.absf(&[e.1, e.2]);
    }
    let g = pows(tr.cf(), ex.len() + 1);
    let (mut t, mut c) = (vec![(F::ONE, some(&h.rho))], h.v);
    for (e, g) in ex.iter().zip(&g[1..]) {
        let mut q = some(&spt(e.1, p.c1.lk));
        q.extend(sel(e.0, lg(h.ty.len())));
        t.push((*g, q));
        c += *g * e.2;
    }
    (tr, t, c)
}
/// ex = (row, d, y) for every exported set.
pub fn close_prove<F: Fld>(p: &Par, o: &Obj<F>, ex: &[(usize, Dg, F)], salt: &[Dg; 2]) -> Vec<Dg> {
    let c = close_c(&o.h.root, salt);
    let (mut tr, t, _) =
        close_start(p, &o.h, &ex.iter().map(|e| (e.0, close_z(p, &c, &e.1), e.2)).collect::<Vec<_>>(), vec![]);
    tail_prove(&mut tr, &o.com, p.c1, &t, &p.tail);
    tr.pf
}
/// The part that runs inside the closing circuit (beside verify() of the last step).
pub fn close_inner<F: Fld>(
    p: &Par,
    h: &Handle<F>,
    ex: &[(usize, Dg, F)],
    c: &Dg,
    salt: &[Dg; 2],
    pf: &[Dg],
) -> Res<()> {
    for e in ex {
        need(p.weak.close_slot || matches!(h.ty.get(e.0), Some(Ty::Set | Ty::Uniq(..))), "type: export")?;
    }
    if !ex.is_empty() {
        need(close_c(&h.root, salt) == *c, "c")?;
    }
    let (mut tr, t, v) =
        close_start(p, h, &ex.iter().map(|e| (e.0, close_z(p, c, &e.1), e.2)).collect::<Vec<_>>(), pf.to_vec());
    tail_verify(&mut tr, h.root, h.ty.len(), p.c1, &t, v, &p.tail)?;
    tr.done()
}
/// The final verifier's native part: (d, y) from the public list.
pub fn close_outer<F: Fld>(p: &Par, s: &[F], c: &Dg) -> Res<(Dg, F)> {
    need(s.len() < p.k(), "size")?;
    let d = list_hash(s);
    let z: F = close_z(p, c, &d);
    let mut y = [F::ONE; 4];
    for q in s.chunks(4) {
        for (y, t) in y.iter_mut().zip(q) {
            *y = *y * (z + *t);
        }
    }
    Ok((d, y[0] * y[1] * y[2] * y[3]))
}
