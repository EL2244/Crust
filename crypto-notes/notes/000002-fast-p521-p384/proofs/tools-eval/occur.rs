//! How often each variable is used; drops unused bindings and takes functions that are not recursive out of their groups.
use crate::{
    olean::Map,
    term::{T::*, *},
};
use std::rc::Rc;
pub const DEAD: u8 = 0;
pub const ONCE: u8 = 1;
pub const BRANCHES: u8 = 2;
pub const IN_LAM: u8 = 3;
pub const MANY: u8 = 4;
type Uses = Map<u32, (u8, u8)>; // how often, and the least number of arguments
#[derive(Default)]
pub struct Occ(pub Vec<u8>);
fn merge(mut a: Uses, mut b: Uses, both: bool) -> Uses {
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    for (v, y) in b {
        a.entry(v).and_modify(|x| *x = (if !both && x.0 <= BRANCHES && y.0 <= BRANCHES { BRANCHES } else { MANY }, x.1.min(y.1))).or_insert(y);
    }
    a
}
fn under(mut u: Uses) -> Uses {
    for x in u.values_mut() {
        x.0 = if x.0 == ONCE || x.0 == IN_LAM { IN_LAM } else { MANY };
    }
    u
}
impl Occ {
    pub fn get(&self, v: u32) -> u8 { self.0.get(v as usize).copied().unwrap_or(MANY) }
    pub fn set(&mut self, v: u32, x: u8) {
        if self.0.len() <= v as usize {
            self.0.resize(v as usize * 2 + 16, MANY);
        }
        self.0[v as usize] = x;
    }
    fn bind(&mut self, xs: &[u32], u: &mut Uses) {
        for &x in xs {
            let o = u.remove(&x).map_or(DEAD, |p| p.0);
            self.set(x, o);
        }
    }
    pub fn run(&mut self, t: &R) -> R { self.go(t).0 }
    fn all(&mut self, a: &[R], mut u: Uses) -> (Vec<R>, Uses) {
        let a = a
            .iter()
            .map(|x| {
                let (x, w) = self.go(x);
                u = merge(std::mem::take(&mut u), w, true);
                x
            })
            .collect();
        (a, u)
    }
    fn go(&mut self, t: &R) -> (R, Uses) {
        match &**t {
            Var(v) => (t.clone(), [(*v, (ONCE, 0))].into_iter().collect()),
            Val(_) | Const(_) => (t.clone(), Uses::default()),
            App(f, a) => {
                let (g, mut u) = self.go(f);
                if let Var(v) = **f {
                    u.insert(v, (ONCE, a.len() as u8));
                }
                let (a, u) = self.all(a, u);
                (rc(App(g, a)), u)
            }
            Lam(xs, b) => {
                let (b, mut u) = self.go(b);
                self.bind(xs, &mut u);
                (rc(Lam(xs.clone(), b)), under(u))
            }
            Let(..) => {
                let (mut chain, mut b) = (vec![], t);
                while let Let(x, r, c) = &**b {
                    chain.push((*x, r));
                    b = c;
                }
                let (mut b, mut u) = self.go(b);
                for (x, r) in chain.into_iter().rev() {
                    let Some((o, n)) = u.remove(&x) else { continue };
                    self.set(x, o);
                    let r = &if let Lam(..) = **r { eta(r.clone(), n as usize) } else { r.clone() };
                    let (r, w) = match &**r {
                        Lam(xs, c) if o <= BRANCHES && n as usize >= xs.len() => {
                            let (c, mut w) = self.go(c);
                            self.bind(xs, &mut w);
                            (rc(Lam(xs.clone(), c)), w)
                        } // called once at most
                        _ => self.go(r),
                    };
                    u = merge(u, w, true);
                    b = rc(Let(x, r, b));
                }
                (b, u)
            }
            Rec(fs, b) => {
                if let Some(i) = fs.iter().position(|f| !fs.iter().any(|g| mentions(&g.2, f.0))) {
                    let mut rest = fs.clone();
                    let f = rest.remove(i);
                    let b = rc(Let(f.0, lam(f.1, f.2), b.clone()));
                    return self.go(&if rest.is_empty() { b } else { rc(Rec(rest, b)) });
                }
                if let Some(i) = fs.iter().position(|f| !fs.iter().any(|g| mentions(&f.2, g.0))) {
                    let mut rest = fs.clone();
                    let f = rest.remove(i);
                    return self.go(&rc(Let(f.0, lam(f.1, f.2), rc(Rec(rest, b.clone())))));
                }
                if let [(r, xs, c)] = &fs[..] {
                    // a function that is entered at one place: the parameters that it passes on unchanged are bound there
                    fn calls(t: &R, r: u32, f: &mut dyn FnMut(&[R])) {
                        match &**t {
                            App(g, a) if matches!(**g, Var(v) if v == r) => {
                                f(a);
                                a.iter().for_each(|x| calls(x, r, f))
                            }
                            Var(v) if *v == r => f(&[]),
                            _ => kids(t, &mut |k| calls(k, r, f)),
                        }
                    }
                    fn change(t: &R, r: u32, f: &dyn Fn(Vec<R>) -> R) -> R {
                        match &**t {
                            App(g, a) if matches!(**g, Var(v) if v == r) => f(a.iter().map(|x| change(x, r, f)).collect()),
                            _ => rebuilt(t, &mut |k| change(k, r, f)),
                        }
                    }
                    let (mut fixed, mut n) = (vec![true; xs.len()], 0);
                    calls(c, *r, &mut |a| (0..xs.len()).for_each(|i| fixed[i] &= a.len() == xs.len() && matches!(*a[i], Var(v) if v == xs[i])));
                    calls(b, *r, &mut |a| n += if a.len() == xs.len() { 1 } else { 2 });
                    if n == 1 && fixed.contains(&true) && fixed.contains(&false) {
                        let moving = |a: Vec<R>| app(rc(Var(*r)), a.into_iter().zip(&fixed).filter(|p| !p.1).map(|p| p.0).collect());
                        let f = (*r, xs.iter().zip(&fixed).filter(|p| !p.1).map(|p| *p.0).collect::<Vec<_>>(), change(c, *r, &moving));
                        return self.go(&change(b, *r, &|a| {
                            let inner = rc(Rec(vec![f.clone()], moving(a.clone())));
                            xs.iter().zip(a).zip(&fixed).filter(|p| *p.1).fold(inner, |t, ((&x, a), _)| rc(Let(x, a, t)))
                        }));
                    }
                }
                let (b, mut u) = self.go(b);
                if !fs.iter().any(|f| u.contains_key(&f.0)) {
                    return (b, u);
                }
                let fs: Funs = fs
                    .iter()
                    .map(|f| {
                        let (c, mut w) = self.go(&f.2);
                        self.bind(&f.1, &mut w);
                        u = merge(std::mem::take(&mut u), under(w), true);
                        (f.0, f.1.clone(), c)
                    })
                    .collect();
                for f in &fs {
                    u.remove(&f.0);
                }
                (rc(Rec(fs, b)), u)
            }
            Ctor(i, k, a) => {
                let (a, u) = self.all(a, Uses::default());
                (rc(Ctor(*i, *k, a)), u)
            }
            Prim(p, a) => {
                let (a, u) = self.all(a, Uses::default());
                (rc(Prim(*p, a)), u)
            }
            Call(f, a) => {
                let (a, u) = self.all(a, Uses::default());
                (rc(Call(*f, a)), u)
            }
            Proj(i, k, s) => {
                let (s, u) = self.go(s);
                (rc(Proj(*i, *k, s)), u)
            }
            Case(i, s, alts) => {
                let mut u = Uses::default();
                let alts = alts
                    .iter()
                    .map(|(xs, b)| {
                        let (b, mut w) = self.go(b);
                        self.bind(xs, &mut w);
                        u = merge(std::mem::take(&mut u), w, false);
                        (xs.clone(), b)
                    })
                    .collect();
                let (s, w) = self.go(s);
                (rc(Case(*i, s, alts)), merge(u, w, true))
            }
        }
    }
}
/// A call with the same variables as arguments that is made twice on one path gets a name.
type Calls = Map<Vec<u64>, R>;
fn key(t: &T) -> Option<Vec<u64>> {
    let App(f, a) = t else { return None };
    let word = |x: &R| match **x {
        Var(v) => Some((v as u64) << 2),
        Const(c) => Some((c as u64) << 2 | 2),
        Val(v) if v & 1 == 1 => Some(v as u64),
        Val(_) if is_bot(x) => Some(0),
        _ => None,
    };
    std::iter::once(f).chain(a).map(word).collect()
}
fn replace(t: &R, k: &[u64], v: u32) -> R {
    match &**t {
        _ if key(t).as_deref() == Some(k) => rc(Var(v)),
        Lam(..) => t.clone(),
        Rec(f, b) => rc(Rec(f.clone(), replace(b, k, v))),
        _ => rebuilt(t, &mut |x| replace(x, k, v)),
    }
}
pub fn common(t: &R) -> (R, Calls) {
    let without = |mut c: Calls, xs: &[u32]| {
        c.retain(|k, _| !k.iter().any(|w| xs.iter().any(|&x| *w == (x as u64) << 2)));
        c
    };
    let (mut all, mut twice, mut n) = (Calls::default(), vec![], 0);
    let mut branches = Calls::default();
    let mut r = rebuilt(t, &mut |x| {
        let (x, c) = common(x);
        n += 1;
        match &**t {
            Lam(..) => {}
            Rec(f, _) if n <= f.len() => {}
            Rec(f, _) => all = without(c, &f.iter().map(|f| f.0).collect::<Vec<_>>()),
            Case(_, _, alts) if n > 1 => branches.extend(without(c, &alts[n - 2].0)),
            _ => {
                let mut c = if let (Let(y, ..), 2) = (&**t, n) { without(c, &[*y]) } else { c };
                if c.len() > all.len() {
                    std::mem::swap(&mut c, &mut all);
                }
                twice.extend(c.into_iter().filter_map(|(k, e)| all.insert(k.clone(), e.clone()).map(|_| (k, e))));
            }
        }
        x
    });
    twice.extend(branches.into_iter().filter_map(|(k, e)| all.insert(k.clone(), e.clone()).map(|_| (k, e))));
    for (k, e) in twice {
        let v = fresh();
        r = rc(Let(v, e, replace(&r, &k, v)));
    }
    if let Some(k) = key(t) {
        all.insert(k, t.clone());
    }
    (r, all)
}
/// A map from variables that is extended without changing the old one.
pub enum Node<X> {
    Leaf(u32, X),
    Fork([PMap<X>; 8]),
}
pub struct PMap<X>(Option<Rc<Node<X>>>);
impl<X> Clone for PMap<X> {
    fn clone(&self) -> Self { PMap(self.0.clone()) }
}
impl<X> Default for PMap<X> {
    fn default() -> Self { PMap(None) }
}
impl<X: Clone> PMap<X> {
    pub fn get(&self, k: u32) -> Option<&X> {
        let (mut m, mut s) = (self, 0);
        loop {
            match m.0.as_deref()? {
                Node::Leaf(j, x) => return if *j == k { Some(x) } else { None },
                Node::Fork(a) => {
                    m = &a[(k >> s & 7) as usize];
                    s += 3
                }
            }
        }
    }
    pub fn with(&self, k: u32, x: X) -> Self { self.put(k, x, 0) }
    fn put(&self, k: u32, x: X, s: u32) -> Self {
        PMap(Some(Rc::new(match self.0.as_deref() {
            Some(Node::Leaf(j, _)) if *j != k => {
                let mut a: [PMap<X>; 8] = Default::default();
                a[(j >> s & 7) as usize] = self.clone();
                let i = (k >> s & 7) as usize;
                a[i] = a[i].put(k, x, s + 3);
                Node::Fork(a)
            }
            Some(Node::Fork(a)) => {
                let mut a = a.clone();
                let i = (k >> s & 7) as usize;
                a[i] = a[i].put(k, x, s + 3);
                Node::Fork(a)
            }
            _ => Node::Leaf(k, x),
        })))
    }
}
