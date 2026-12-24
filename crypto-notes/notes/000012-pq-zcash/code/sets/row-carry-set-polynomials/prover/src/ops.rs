//! Honest witnesses, hand-off between provers, and the native loop that plays the recursion.
use crate::{
    field::*,
    hash::*,
    poly::*,
    carry::*,
    stmt::{Rel::*, *},
};
pub fn stmt<F: Fld>(ch: &[&Obj<F>], ny: usize, rels: Vec<Rel<F>>) -> Stmt<F> {
    Stmt {
        depth: 1 + ch.iter().map(|c| c.h.depth).max().unwrap_or(0),
        ch: ch.iter().map(|c| c.h.clone()).collect(),
        ny,
        rels,
        e: vec![],
        ey: vec![],
    }
}
/// l / r for r | l, on a coset without zeros of r (cosets outside D1 are always available).
pub fn divide<F: Fld>(l: &[F], r: &[F]) -> Res<Vec<F>> {
    let lk = l.len().ilog2() as usize;
    let dr = deg(r).ok_or("division by zero")?;
    for c in 0..l.len() as u64 {
        let mut d = r.to_vec();
        ntt(&mut d, lk, c << lk);
        if d.contains(&F::ZERO) {
            continue;
        }
        batch_inv(&mut d);
        let mut n = l.to_vec();
        ntt(&mut n, lk, c << lk);
        for (x, y) in n.iter_mut().zip(d) {
            *x = *x * y;
        }
        intt(&mut n, lk, c << lk);
        need(deg(&n).map(|d| d + dr) == deg(l), "not a divisor")?;
        return Ok(n);
    }
    Err("no coset")
}
pub fn minus<F: Fld>(a: &[F], b: &[F]) -> Option<Vec<F>> {
    let mut m = std::collections::HashMap::new();
    for x in b {
        *m.entry(x.to_w()).or_insert(0) += 1;
    }
    let o: Vec<F> = a
        .iter()
        .filter(|x| match m.get_mut(&x.to_w()) {
            Some(c) if *c > 0 => {
                *c -= 1;
                false
            }
            _ => true,
        })
        .copied()
        .collect();
    (o.len() + b.len() == a.len()).then_some(o)
}
pub fn side<F: Fld>(s: bool) -> F {
    if s { F::tr_one() } else { F::ZERO }
}
/// (I, J) with I^2 + I + aX + c = J f, for distinct roots (quadratic time).
pub fn two_hints<F: Fld>(s: &[F], a: F, c: F, k: usize) -> Res<(Vec<F>, Vec<F>)> {
    need(!s.iter().any(|t| (a * *t + c).tr()), "wrong side")?;
    let u = lagrange(s, &s.iter().map(|t| (a * *t + c).as_root()).collect::<Vec<_>>(), k);
    let e = encode(&[&u], 1);
    let mut h = divide(
        &interp(2 * k, |x| {
            let v = e[x as usize];
            v * v + v + a * F::dom(x) + c
        }),
        &from_roots(s, 2 * k),
    )?;
    h.truncate(k);
    Ok((u, h))
}
/// Rows of Y and their lists; first = the lists chosen for the first output of each Split.
pub fn witness<F: Fld>(
    p: &Par,
    st: &Stmt<F>,
    ch: &[&Obj<F>],
    first: &[Vec<F>],
) -> Res<(Vec<Vec<F>>, Vec<Option<Vec<F>>>)> {
    let k = p.k();
    let (mut y, mut ls, mut fi) = (vec![vec![F::ZERO; k]; st.ny], vec![None; st.ny], first.iter());
    let row = |r: &Ref| &ch[r.0].com.m[r.1];
    let w = |r: &Ref, x: u64| ch[r.0].com.w[x as usize * ch[r.0].com.m.len() + r.1];
    let li = |r: &Ref| ch[r.0].lists[r.1].as_ref().ok_or("no list");
    let cat = |a: &[F], b: &[F]| need(a.len() + b.len() < k, "overflow").map(|_| Some([a, b].concat()));
    let times = |l: &Ref, f: &[F]| {
        let mut e = f.to_vec();
        ntt(&mut e, p.c1.lk, 0);
        interp(k, |x| w(l, x) * e[x as usize])
    };
    for r in &st.rels {
        match r {
            Base(o, s, _) => {
                y[*o] = from_roots(s, k);
                ls[*o] = Some(s.clone())
            }
            Union(o, l, r) => {
                ls[*o] = cat(li(l)?, li(r)?)?;
                y[*o] = interp(k, |x| w(l, x) * w(r, x))
            }
            Diff(o, l, r) => {
                ls[*o] = minus(li(l)?, li(r)?);
                let mut d: Vec<F> = (0..k as u64).map(|x| w(r, x)).collect();
                need(ls[*o].is_some(), "not a subset")?;
                y[*o] = if d.contains(&F::ZERO) {
                    divide(row(l), row(r))?
                } else {
                    batch_inv(&mut d);
                    interp(k, |x| w(l, x) * d[x as usize])
                }
            }
            Insert(o, l, s) => {
                ls[*o] = cat(li(l)?, s)?;
                y[*o] = times(l, &from_roots(s, k))
            }
            Copy(o, l) => {
                y[*o] = row(l).clone();
                ls[*o] = Some(li(l)?.clone())
            }
            Equal(..) => {}
            Split(a, b, l) => {
                let s = fi.next().ok_or("no split")?;
                y[*a] = from_roots(s, k);
                y[*b] = divide(row(l), &y[*a])?;
                ls[*b] = minus(li(l)?, s);
                ls[*a] = Some(s.clone())
            }
            Part1(o, h, a, s) => {
                let l = ls[*o].as_ref().ok_or("no list")?;
                y[*h] = norm_hint(l, y[*o][l.len()], *a, side(*s), k).ok_or("wrong side")?
            }
            Part2(o, u, h, a, s) => {
                let l = ls[*o].as_ref().ok_or("no list")?;
                let c = y[*o][l.len()].inv();
                let q = two_hints(l, *a, side(*s), k)?;
                y[*u] = q.0;
                y[*h] = q.1.iter().map(|x| *x * c).collect()
            }
        }
    }
    Ok((y, vec![None; st.off(p)].into_iter().chain(ls).collect()))
}
/// The honest prover. `reuse` only selects a faster way to compute the same codewords (see `Cheat`).
pub fn step<F: Fld>(p: &Par, st: Stmt<F>, ch: &[&Obj<F>], first: &[Vec<F>], seed: u64) -> Res<Obj<F>> {
    st.types(p)?;
    let (y, l) = witness(p, &st, ch, first)?;
    prove(p, st, ch, trace(p, seed), y, l, &Cheat { reuse: true, ..Default::default() })
}
/// What travels: set rows as lists (monic), norm hints rebuilt, dead rows zero, the rest as coefficients.
#[derive(Clone)]
pub struct Wire<F> {
    pub st: Stmt<F>,
    pub pf: Vec<Dg>,
    pub rows: Vec<Vec<F>>,
}
impl<F: Fld> Wire<F> {
    pub fn new(o: &Obj<F>) -> Self {
        Wire {
            st: o.st.clone(),
            pf: o.pf.clone(),
            rows: o
                .h
                .ty
                .iter()
                .enumerate()
                .map(|(i, t)| match t {
                    Ty::Set | Ty::Uniq(..) => o.lists[i].clone().unwrap_or_default(),
                    Ty::Half | Ty::Dead => vec![],
                    _ => o.com.m[i].clone(),
                })
                .collect(),
        }
    }
    pub fn bytes(&self) -> usize {
        self.st.bytes() + 32 * (self.pf.len() + self.rows.iter().map(|r| r.len()).sum::<usize>())
    }
}
pub fn takeover<F: Fld>(p: &Par, w: Wire<F>) -> Res<Obj<F>> {
    let h = verify(p, &w.st, &w.pf)?;
    let (k, off) = (p.k(), w.st.off(p));
    need(w.rows.len() == h.ty.len(), "shape")?;
    let (mut m, mut lists) = (vec![], vec![]);
    for (r, t) in w.rows.into_iter().zip(&h.ty) {
        match t {
            Ty::Set | Ty::Uniq(..) => {
                need(r.len() < k, "size")?;
                m.push(from_roots(&r, k));
                lists.push(Some(r))
            }
            Ty::Half | Ty::Dead => {
                m.push(vec![F::ZERO; k]);
                lists.push(None)
            }
            _ => {
                m.push(r);
                lists.push(None)
            }
        }
    }
    for r in &w.st.rels {
        if let Part1(o, i, a, s) = r {
            m[off + i] =
                norm_hint(lists[off + o].as_ref().ok_or("no list")?, F::ONE, *a, side(*s), k).ok_or("wrong side")?;
        }
    }
    Ok(Obj { com: decide(p, &h, m)?, h, st: w.st, pf: w.pf, lists, zeta: F::ZERO })
}
/// What the recursion enforces: every proof verifies and every child handle is the output of an earlier accepted proof.
/// Returns the last handle.
/// Also plays consensus on Uniq imports: one list per index, no element under two indices.
pub fn check_dag<F: Fld>(p: &Par, nodes: &[&Obj<F>]) -> Res<Handle<F>> {
    let mut hs: Vec<Handle<F>> = vec![];
    let (mut idx, mut own) = (std::collections::HashMap::new(), std::collections::HashMap::new());
    for n in nodes {
        for r in &n.st.rels {
            if let (Base(_, s, Some(i)), false) = (r, p.weak.dup) {
                need(
                    *idx.entry(*i).or_insert(s) == s && s.iter().all(|t| *own.entry(t.to_w()).or_insert(*i) == *i),
                    "repeat",
                )?;
            }
        }
        need(n.st.ch.iter().all(|c| hs.contains(c)), "unknown child")?;
        hs.push(verify(p, &n.st, &n.pf)?);
    }
    hs.pop().ok_or("empty")
}
pub fn accept<F: Fld>(p: &Par, nodes: &[&Obj<F>]) -> Res<()> {
    decide(p, &check_dag(p, nodes)?, nodes.last().unwrap().com.m.clone()).map(|_| ())
}
/// Export the row against the public list s and run both halves of the verifier.
pub fn export<F: Fld>(p: &Par, o: &Obj<F>, row: usize, s: &[F], salt: &[Dg; 2]) -> Res<()> {
    let c = close_c(&o.h.root, salt);
    let (d, y) = close_outer(p, s, &c)?;
    let ex = [(row, d, y)];
    close_inner(p, &verify(p, &o.st, &o.pf)?, &ex, &c, salt, &close_prove(p, o, &ex, salt))
}
