//! Chooses when each binding is evaluated.  All terms have values, so the choice bears on the time only: arguments and fields are
//! evaluated first; a binding is evaluated where it is needed, and is delayed if it may not be needed at all.
use crate::{
    olean::Map,
    prim,
    simp::Simp,
    term::{T::*, *},
};
use std::{collections::BTreeSet, rc::Rc};
pub type Set = Rc<BTreeSet<u32>>;
pub const FORCE: u8 = 254;
pub const DELAY: u8 = 253;
#[derive(Default)]
pub struct Free(Map<*const T, (R, Set)>, Map<(*const T, u32), bool>);
impl Free {
    pub fn of(&mut self, t: &R) -> Set {
        if let Var(v) = **t {
            return Rc::new([v].into());
        }
        if let Some(s) = self.0.get(&Rc::as_ptr(t)) {
            return s.1.clone();
        }
        let mut s = BTreeSet::new();
        let mut add = |me: &mut Free, t: &R, xs: &[u32]| {
            let u = me.of(t);
            s.extend(u.iter().filter(|v| !xs.contains(v)))
        };
        match &**t {
            Lam(xs, b) => add(self, b, xs),
            Let(x, r, b) => {
                add(self, r, &[]);
                add(self, b, &[*x])
            }
            Rec(fs, b) => {
                let n: Vec<u32> = fs.iter().map(|f| f.0).collect();
                for f in fs {
                    add(self, &f.2, &[&n[..], &f.1].concat());
                }
                add(self, b, &n)
            }
            Case(_, c, alts) => {
                add(self, c, &[]);
                for a in alts {
                    add(self, &a.1, &a.0);
                }
            }
            _ => kids(t, &mut |k| add(self, k, &[])),
        }
        let s = Rc::new(s);
        self.0.insert(Rc::as_ptr(t), (t.clone(), s.clone()));
        s
    }
    pub fn joins(&mut self, t: &R, f: u32, n: usize) -> bool {
        if let Some(&b) = self.1.get(&(Rc::as_ptr(t), f)) {
            return b;
        }
        self.of(t);
        let b = self.called(t, f, n, true);
        if !matches!(**t, Var(_)) {
            self.1.insert((Rc::as_ptr(t), f), b);
        }
        b
    }
    /// Is f only called, with n arguments (and, if tail is asked for, as the last action)?
    pub fn called(&mut self, t: &R, f: u32, n: usize, tail: bool) -> bool {
        if !self.of(t).contains(&f) {
            return true;
        }
        let inner = |me: &mut Free, t: &R| if tail { !me.of(t).contains(&f) } else { me.called(t, f, n, false) };
        match &**t {
            Var(_) => false,
            App(g, a) if matches!(**g, Var(v) if v == f) => a.len() == n && a.iter().all(|x| inner(self, x)),
            Let(j, r, b) => {
                (match &**r {
                    Lam(xs, c) if tail && self.joins(b, *j, xs.len()) => self.called(c, f, n, true),
                    _ => inner(self, r),
                }) && self.called(b, f, n, tail)
            }
            Rec(fs, b) => fs.iter().all(|g| inner(self, &g.2)) && self.called(b, f, n, tail),
            Case(_, s, alts) => inner(self, s) && alts.iter().all(|a| self.called(&a.1, f, n, tail)),
            _ => {
                let mut ok = true;
                kids(t, &mut |k| ok = ok && inner(self, k));
                ok
            }
        }
    }
}
type Lets = Vec<(u32, R)>;
pub struct Place<'a> {
    pub s: &'a mut Simp,
    pub free: Free,
    pub lazy: &'a mut BTreeSet<u32>,
    need: Map<*const T, (R, Set)>,
    joins: Map<u32, Set>,
}
impl<'a> Place<'a> {
    pub fn new(s: &'a mut Simp, lazy: &'a mut BTreeSet<u32>) -> Self {
        Place { s, free: Free::default(), lazy, need: Map::default(), joins: Map::default() }
    }
    /// The variables that are certainly evaluated with t.
    fn demand(&mut self, t: &R) -> Set {
        if let Some(s) = self.need.get(&Rc::as_ptr(t)) {
            return s.1.clone();
        }
        let mut s = BTreeSet::new();
        match &**t {
            Var(v) => {
                s.insert(*v);
                if let Some(j) = self.joins.get(v) {
                    s.extend(j.iter());
                }
            }
            Lam(..) => {}
            Ctor(i, ..) if self.s.tm.ind(*i).kind == Kind::Lazy => {}
            Let(x, r, b) => {
                if let Lam(xs, c) = &**r {
                    if self.free.joins(b, *x, xs.len()) {
                        let d = self.demand(c);
                        self.joins.insert(*x, d);
                    }
                }
                let d = self.demand(b);
                s.extend(d.iter());
                if s.remove(x) {
                    s.extend(self.demand(r).iter());
                }
            }
            Rec(_, b) => return self.demand(b),
            Case(_, c, alts) => {
                let mut first = true;
                for a in alts.iter().filter(|a| !is_bot(&a.1)) {
                    let d = self.demand(&a.1);
                    if first {
                        s = (*d).clone()
                    } else {
                        s.retain(|v| d.contains(v))
                    }
                    first = false;
                }
                s.extend(self.demand(c).iter())
            }
            _ => kids(t, &mut |k| s.extend(self.demand(k).iter())),
        }
        let s = Rc::new(s);
        self.need.insert(Rc::as_ptr(t), (t.clone(), s.clone()));
        s
    }
    fn cheap(&mut self, t: &T) -> bool {
        match t {
            Var(v) => !self.lazy.contains(v),
            Val(_) | Lam(..) => true,
            Ctor(_, _, a) => a.iter().all(|x| self.cheap(x)),
            Proj(i, _, s) => self.s.tm.ind(*i).kind != Kind::Lazy && self.cheap(s),
            Prim(p, a) => (*p <= prim::INEG && ![prim::POW, prim::SHL, prim::GCD].contains(p) || *p == prim::SIZE) && a.iter().all(|x| self.cheap(x)),
            _ => false,
        }
    }
    /// Of the waiting bindings, those that are bound here, as t or several of the parts need them, and those that go into each part.
    fn share(&mut self, wait: Lets, now: &BTreeSet<u32>, parts: &[R], whole: &R, copy: bool) -> (Lets, Vec<Lets>) {
        let mut now = now.clone();
        let mut uses: Vec<BTreeSet<u32>> = parts.iter().map(|p| (*self.free.of(p)).clone()).collect();
        let (mut here, mut inside, mut need) = (vec![], vec![vec![]; parts.len()], (*self.demand(whole)).clone());
        for (x, r) in wait.into_iter().rev() {
            let n = uses.iter().filter(|u| u.contains(&x)).count();
            let fv = self.free.of(&r);
            if need.contains(&x) {
                need.extend(self.demand(&r).iter());
            }
            if now.contains(&x) || n > 1 && (need.contains(&x) || !copy || size(&r, 12) > 12 || binds(&r)) {
                now.extend(fv.iter());
                here.push((x, r));
            } else {
                for (u, l) in uses.iter_mut().zip(&mut inside) {
                    if u.contains(&x) {
                        u.extend(fv.iter());
                        l.push((x, r.clone()));
                    }
                }
            }
        }
        here.reverse();
        inside.iter_mut().for_each(|l| l.reverse());
        // what only one of the right sides needs goes into it
        let mut out: Vec<(u32, R, Lets)> = vec![];
        let mut later: Map<u32, usize> = Map::default();
        let rest = self.free.of(whole);
        let deep: BTreeSet<u32> = uses.iter().flatten().copied().collect();
        for (x, r) in here.into_iter().rev() {
            let fv = self.free.of(&r);
            match later.get(&x) {
                Some(&i) if i != usize::MAX && !rest.contains(&x) && !deep.contains(&x) && !matches!(*out[i].1, Lam(..)) => {
                    for &v in fv.iter() {
                        let e = later.entry(v).or_insert(i);
                        if *e != i {
                            *e = usize::MAX
                        }
                    }
                    out[i].2.push((x, r))
                }
                _ => {
                    let i = out.len();
                    for &v in fv.iter() {
                        let e = later.entry(v).or_insert(i);
                        if *e != i {
                            *e = usize::MAX
                        }
                    }
                    out.push((x, r, vec![]))
                }
            }
        }
        let here = out
            .into_iter()
            .rev()
            .map(|(x, r, mut l)| {
                l.reverse();
                let delay = !need.contains(&x) && !(l.is_empty() && self.cheap(&r));
                let r = self.go(&r, l);
                if delay {
                    self.lazy.insert(x);
                    (x, rc(Prim(DELAY, vec![r])))
                } else {
                    (x, r)
                }
            })
            .collect();
        (here, inside)
    }
    fn atom(&mut self, t: &R, force: bool, ls: &mut Lets) -> R {
        let r = match &**t {
            Var(v) if force && self.lazy.contains(v) => rc(Prim(FORCE, vec![t.clone()])),
            Var(_) | Val(_) => return t.clone(),
            _ => self.go(t, vec![]),
        };
        let x = self.s.tm.fresh();
        ls.push((x, if !force && !self.cheap(t) { rc(Prim(DELAY, vec![r])) } else { r }));
        rc(Var(x))
    }
    pub fn go(&mut self, t: &R, mut wait: Lets) -> R {
        let mut t = t.clone();
        while let Let(x, r, b) = &*t.clone() {
            if let Lam(xs, c) = &**r {
                if self.free.joins(b, *x, xs.len()) {
                    // a point at which branches join
                    let (mut here, mut inside) = self.share(wait, &BTreeSet::new(), &[c.clone(), b.clone()], &t, false);
                    let (b, c) = (self.go(b, inside.pop().unwrap()), self.go(c, inside.pop().unwrap()));
                    here.push((*x, rc(Lam(xs.clone(), c))));
                    return lets(here, b);
                }
            }
            wait.push((*x, r.clone()));
            t = b.clone();
        }
        match &*t {
            Rec(fs, b) => {
                let now = fs.iter().flat_map(|f| self.free.of(&f.2).iter().copied().collect::<Vec<_>>()).collect();
                let (here, mut inside) = self.share(wait, &now, &[b.clone()], &t, false);
                let fs = fs.iter().map(|f| (f.0, f.1.clone(), self.go(&f.2, vec![]))).collect();
                let b = self.go(b, inside.pop().unwrap());
                lets(here, rc(Rec(fs, b)))
            }
            Case(i, s, alts) => {
                let now = self.free.of(s);
                let parts: Vec<R> = alts.iter().map(|a| a.1.clone()).collect();
                let (mut here, inside) = self.share(wait, &now, &parts, &t, true);
                let s = match &**s {
                    Prim(p, a) if prim::compares(*p) => rc(Prim(*p, a.iter().map(|x| self.atom(x, true, &mut here)).collect())),
                    _ => self.atom(s, true, &mut here),
                };
                let alts = alts.iter().zip(inside).map(|(a, l)| (a.0.clone(), self.go(&a.1, l))).collect();
                lets(here, rc(Case(*i, s, alts)))
            }
            _ => {
                let now = self.free.of(&t);
                let (mut here, _) = self.share(wait, &now, &[], &t, false);
                let mut all = |me: &mut Self, a: &[R], force: bool| -> Vec<R> {
                    // fields of variables are read first, so that the variables can go early
                    let mut r: Vec<Option<R>> =
                        a.iter().map(|x| if matches!(&**x, Proj(..)) && me.cheap(x) { Some(me.atom(x, force, &mut here)) } else { None }).collect();
                    a.iter().zip(&mut r).map(|(x, r)| r.take().unwrap_or_else(|| me.atom(x, force, &mut here))).collect()
                };
                let r = match &*t {
                    Var(v) if self.lazy.contains(v) => rc(Prim(FORCE, vec![t.clone()])),
                    App(f, a) => {
                        let a = all(self, a, true);
                        rc(App(all(self, &[f.clone()], true).remove(0), a))
                    }
                    Lam(xs, b) => rc(Lam(xs.clone(), self.go(b, vec![]))),
                    Ctor(i, c, a) => {
                        let strict = self.s.tm.ind(*i).kind != Kind::Lazy;
                        rc(Ctor(*i, *c, all(self, a, strict)))
                    }
                    Prim(p, a) => rc(Prim(*p, all(self, a, true))),
                    Call(f, a) => rc(Call(*f, all(self, a, true))),
                    Proj(i, j, s) => {
                        let p = rc(Proj(*i, *j, all(self, &[s.clone()], true).remove(0)));
                        if self.s.tm.ind(*i).kind == Kind::Lazy {
                            let x = self.s.tm.fresh();
                            here.push((x, p));
                            rc(Prim(FORCE, vars(&[x])))
                        } else {
                            p
                        }
                    }
                    _ => t.clone(),
                };
                lets(here, r)
            }
        }
    }
}
/// Local functions are known by their variables, so they are not copied.
fn binds(t: &T) -> bool {
    let mut r = matches!(t, Lam(..) | Rec(..));
    kids(t, &mut |k| r = r || binds(k));
    r
}
fn lets(l: Lets, b: R) -> R { l.into_iter().rev().fold(b, |b, (x, r)| rc(Let(x, r, b))) }
