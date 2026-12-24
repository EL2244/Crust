//! Partial evaluation: unfolds definitions, reduces what can be reduced under binders, and makes a function of its own of each
//! way in which a local recursive function is used.  Every step is an equation of the type theory, read without types.
use crate::{
    heap::*,
    num,
    occur::*,
    olean::Map,
    prim,
    term::{T::*, *},
};
use std::{
    cell::{Cell, RefCell},
    rc::Rc,
};
#[derive(Clone)]
pub enum SV {
    Out(R),
    Susp(R, Env),
    Fun(Rc<Group>, usize),
}
use SV::*;
pub type Env = PMap<SV>;
pub struct Group {
    node: R,
    env: Env,
    known: Known,
    made: RefCell<Vec<(usize, Vec<u32>, u32)>>,
    out: RefCell<Funs>,
    cheap: Vec<Cell<bool>>,
    share: Vec<Cell<Option<u32>>>,
}
#[derive(Clone, Default)]
struct Known {
    of: PMap<R>,
    recent: Vec<(u32, R)>,
} // values of variables: constructors of atoms, literals, small functions
enum K {
    Stop,
    Ap(Vec<SV>, RK),
    Pr(u32, u32, RK),
    Cs(R, Env, RK),
}
type RK = Rc<K>;
use K::*;
enum Wrap {
    Let(u32, R),
    Rec(Funs),
}
#[derive(Clone)]
pub struct Template {
    pub t: R,
    pub arity: usize,
    pub size: usize,
    always: bool,
    value: bool,
}
#[derive(Default)]
pub struct Simp {
    pub tm: Terms,
    pub occ: Occ,
    known: Known,
    pub templates: Map<u32, Option<Template>>,
    raw: Map<u32, R>,
    depth: usize,
    work: usize,
    pub data: Map<u32, bool>,
}
fn atom(t: &T) -> bool { matches!(t, Var(_) | Val(_) | Const(_)) }
fn wrap(ws: Vec<Wrap>, t: R) -> R {
    if is_bot(&t) {
        return t;
    }
    ws.into_iter().rev().fold(t, |b, w| match w {
        Wrap::Let(x, r) => rc(Let(x, r, b)),
        Wrap::Rec(f) => rc(Rec(f, b)),
    })
}
fn sv(t: &R, env: &Env) -> SV {
    match &**t {
        Var(v) => env.get(*v).cloned().unwrap_or(Out(t.clone())),
        Val(_) | Const(_) => Out(t.clone()),
        _ => Susp(t.clone(), env.clone()),
    }
}
/// The size of a term with what its variables stand for.
fn weight(t: &T, env: &Env, limit: usize) -> usize {
    if let Var(v) = t {
        if let Some(Susp(u, e)) = env.get(*v) {
            return weight(u, e, limit);
        }
    }
    let mut n = 1;
    kids(t, &mut |k| {
        if n <= limit {
            n += weight(k, env, limit - n)
        }
    });
    n
}
fn stop() -> RK { Rc::new(Stop) }
fn ap(a: Vec<SV>, k: RK) -> RK {
    if a.is_empty() {
        k
    } else {
        Rc::new(Ap(a, k))
    }
}
/// The arguments at the head of a context, at most n, and what is left.
fn args(k: &RK, n: usize) -> (Vec<SV>, RK) {
    let (mut a, mut k) = (vec![], k.clone());
    while let Ap(b, r) = &*k.clone() {
        let m = n - a.len();
        if b.len() > m {
            a.extend_from_slice(&b[..m]);
            return (a, ap(b[m..].to_vec(), r.clone()));
        }
        a.extend_from_slice(b);
        k = r.clone();
    }
    (a, k)
}
const DYN: u32 = 0;
const GONE: u32 = 1;
const FIRST: u32 = 2;
const SPLIT: u32 = 4;

impl Simp {
    pub fn passes(&mut self, t: R) -> R {
        let saved = (std::mem::take(&mut self.known), self.depth, self.work);
        (self.depth, self.work) = (0, 0);
        let mut t = self.occ.run(&t);
        for _ in 0..3 {
            let s = self.simp(&t, &Env::default(), &stop());
            t = self.occ.run(&common(&s).0);
        }
        (self.known, self.depth, self.work) = saved;
        t
    }
    /// The meaning of a constant; the parameters that a recursive one passes on unchanged are taken out of the recursion.
    pub fn raw(&mut self, c: u32) -> R {
        if let Some(t) = self.raw.get(&c) {
            return t.clone();
        }
        let mut t = self.tm.meaning(c);
        if let Lam(xs, b) = &*t.clone() {
            fn scan(t: &T, c: u32, xs: &[u32], fixed: &mut Vec<bool>, seen: &mut bool) {
                match t {
                    App(f, a) if matches!(**f, Const(d) if d == c) => {
                        *seen = true;
                        for i in 0..xs.len() {
                            fixed[i] &= a.get(i).map_or(false, |a| is_bot(a) || matches!(**a, Var(v) if v == xs[i]));
                        }
                        a.iter().for_each(|a| scan(a, c, xs, fixed, seen))
                    }
                    Const(d) if *d == c => {
                        *seen = true;
                        fixed.fill(false)
                    }
                    _ => kids(t, &mut |k| scan(k, c, xs, fixed, seen)),
                }
            }
            let (mut fixed, mut seen) = (vec![true; xs.len()], false);
            scan(b, c, xs, &mut fixed, &mut seen);
            if seen {
                let gone = self.tm.sig_of(c, &[]); // where "no value" is passed, the parameter is a type or a proof, or else it is not fixed
                fn bots(t: &T, c: u32, fixed: &mut Vec<bool>, gone: &[bool]) {
                    if let App(f, a) = t {
                        if matches!(**f, Const(d) if d == c) {
                            for i in 0..fixed.len().min(a.len()) {
                                if is_bot(&a[i]) && gone.get(i) != Some(&true) {
                                    fixed[i] = false;
                                }
                            }
                        }
                    }
                    kids(t, &mut |k| bots(k, c, fixed, gone))
                }
                bots(b, c, &mut fixed, &gone.gone);
                let (r, ys) = (self.tm.fresh(), self.tm.freshes(xs.len()));
                let moving = |v: &[u32]| -> Vec<u32> { v.iter().zip(&fixed).filter(|p| !p.1).map(|p| *p.0).collect() };
                if !moving(xs).is_empty() {
                    let zs = self.tm.freshes(xs.len());
                    let me = lam(zs.clone(), app(rc(Var(r)), vars(&moving(&zs))));
                    fn subst(t: &R, c: u32, me: &R) -> R {
                        if matches!(**t, Const(d) if d == c) {
                            me.clone()
                        } else {
                            rebuilt(t, &mut |x| subst(x, c, me))
                        }
                    }
                    let outer: Vec<u32> = (0..xs.len()).map(|i| if fixed[i] { xs[i] } else { ys[i] }).collect();
                    t = lam(outer, rc(Rec(vec![(r, moving(xs), subst(b, c, &me))], app(rc(Var(r)), vars(&moving(&ys))))));
                }
            }
        }
        self.raw.insert(c, t.clone());
        t
    }
    /// The simplified meaning of a constant, if it may be unfolded at its uses.
    pub fn template(&mut self, c: u32) -> Option<Template> {
        if let Some(t) = self.templates.get(&c) {
            return t.clone();
        }
        self.templates.insert(c, None);
        if crate::run::is_data(self, c) {
            return None;
        }
        let raw = self.raw(c);
        let step = self.tm.name_of(c).ends_with("._f"); // the step of a structural recursion, used by its function only
        if size(&raw, 8000) > if step { 8000 } else { 1500 } {
            return None;
        }
        let always = match self.tm.source[c as usize] {
            Source::Named(o) => {
                step || crate::olean::tag(o) >= 4 || prim::find(&self.tm.name_of(c)).is_some() || self.tm.name_of(c).contains(".brecOn")
            }
            _ => false,
        };
        let t = if always { self.occ.run(&raw) } else { self.passes(raw) };
        let (arity, body) = match &*t {
            Lam(x, b) => (x.len(), b.clone()),
            _ => (0, t.clone()),
        };
        let value = self.is_value(&body);
        let r = Some(Template { arity, size: size(&t, 5000), always, value, t });
        self.templates.insert(c, r.clone());
        r
    }
    pub fn arity(&mut self, c: u32) -> usize {
        match self.template(c) {
            Some(t) => t.arity,
            None => {
                if crate::run::is_data(self, c) {
                    0
                } else if let Lam(x, _) = &*self.raw(c) {
                    x.len()
                } else {
                    0
                }
            }
        }
    }
    /// Costs no more than an allocation.
    fn is_value(&mut self, t: &T) -> bool {
        match t {
            Var(_) | Val(_) | Const(_) | Lam(..) => true,
            Ctor(_, _, a) => a.iter().all(|x| self.is_value(x)),
            Proj(i, _, s) => self.tm.ind(*i).kind != Kind::Lazy && self.is_value(s),
            App(f, a) => {
                if let Const(c) = **f {
                    (a.len() < self.arity(c) || self.template(c).map_or(false, |t| t.value && t.arity == a.len()))
                        && a.iter().all(|x| self.is_value(x))
                } else {
                    false
                }
            }
            _ => false,
        }
    }
    /// A closed function or instance, or no value: a function is specialised for such an argument.
    pub fn fixed(&mut self, t: &R, fr: &mut crate::place::Free) -> bool {
        is_bot(t)
            || fr.of(t).is_empty()
                && size(t, 200) <= 200
                && (self.interesting(&sv(t, &Env::default())) == 2
                    || matches!(&**t, Ctor(_, _, a) if a.iter().any(|x| matches!(**x, Lam(..)))) && self.is_value(t))
    }
    fn cheap(&mut self, t: &R, env: &Env, n: usize) -> bool {
        match &**t {
            Lam(x, b) => x.len() > n || self.cheap(b, env, n - x.len()),
            Ctor(i, ..) => self.tm.ind(*i).kind == Kind::Lazy,
            Val(_) => true,
            Var(_) => match sv(t, env) {
                Susp(t, e) => self.cheap(&t, &e, n),
                Out(_) => n == 0,
                _ => false,
            },
            App(f, a) => self.cheap(f, env, n + a.len()),
            Case(_, s, alts) => atom(s) && alts.iter().all(|a| self.cheap(&a.1, env, n)),
            Let(_, r, b) => self.is_value(r) && self.cheap(b, env, n),
            _ => false,
        }
    }
    /// A function, or a function that waits for more arguments.
    fn workless(&mut self, t: &R, env: &Env, n: usize) -> bool {
        match &**t {
            Lam(x, _) => x.len() > n,
            Var(_) => match sv(t, env) {
                Susp(t, e) => self.workless(&t, &e, n),
                Out(t) => n == 0 || matches!(*t, Const(c) if self.arity(c) > n),
                Fun(g, i) => n == 0 || g.cheap[i].get(),
            },
            Val(_) => true,
            Const(c) => n == 0 || self.arity(*c) > n,
            App(f, a) => self.workless(f, env, n + a.len()) && a.iter().all(|x| self.workless(x, env, 0)) || n == 0 && self.dupable(t, env),
            _ => n == 0 && self.dupable(t, env),
        }
    }
    /// Ends with the constructor of PProd in every case.
    fn pairs(&mut self, t: &R, env: &Env, n: usize) -> bool {
        match &**t {
            Lam(x, b) => x.len() <= n && self.pairs(b, env, n - x.len()),
            Ctor(i, ..) => n == 0 && self.tm.ind(*i).kind == Kind::Lazy,
            Var(_) => matches!(sv(t, env), Susp(t, e) if self.pairs(&t, &e, n)),
            App(f, a) => self.pairs(f, env, n + a.len()),
            Case(_, _, alts) => alts.iter().all(|a| self.pairs(&a.1, env, n)),
            Let(_, _, b) => self.pairs(b, env, n),
            _ => false,
        }
    }
    /// May be copied to each of its uses.
    fn dupable(&mut self, t: &R, env: &Env) -> bool {
        match &**t {
            Var(_) => {
                if let Susp(t, e) = sv(t, env) {
                    self.dupable(&t, &e)
                } else {
                    true
                }
            }
            Val(_) | Const(_) => true,
            Lam(..) => weight(t, env, 12) <= 12,
            Ctor(i, _, a) => {
                self.tm.ind(*i).kind == Kind::Lazy || matches!(self.tm.ind(*i).kind, Kind::Nat) && a.iter().all(|x| self.dupable(x, env))
            }
            Proj(i, 1, s) if self.tm.ind(*i).kind == Kind::Lazy => self.dupable(s, env),
            App(f, a) => {
                a.iter().all(|x| self.dupable(x, env) || matches!(**x, Lam(..)) && weight(x, env, 60) <= 60)
                    && match sv(f, env) {
                        Fun(g, i) => g.cheap[i].get(),
                        Out(f) => {
                            matches!(*f, Const(c) if a.len() < self.arity(c) || self.template(c).map_or(false, |t| t.value && t.arity == a.len()))
                        }
                        _ => false,
                    }
            }
            _ => false,
        }
    }
    fn interesting(&mut self, a: &SV) -> u8 {
        match a {
            Fun(..) => 2,
            Susp(t, e) => {
                if matches!(**t, Lam(..)) || matches!(**t, App(..)) && self.dupable(t, e) {
                    2
                } else {
                    matches!(**t, Ctor(..)) as u8
                }
            }
            Out(t) => match &**t {
                Const(c) => {
                    if self.arity(*c) > 0 || self.template(*c).map_or(false, |t| t.value && !matches!(*t.t, Val(_))) {
                        2
                    } else {
                        0
                    }
                }
                Var(v) => self.known.of.get(*v).map_or(0, |k| if matches!(**k, Lam(..) | App(..)) { 2 } else { 1 }),
                Val(v) => !is(*v, BOT) as u8,
                _ => 0,
            },
        }
    }
    fn out(&mut self, a: &SV) -> R {
        match a {
            Out(t) => self.rebuild(t.clone(), &stop()),
            Susp(t, e) => self.simp(t, e, &stop()),
            Fun(g, i) => self.call(g, *i, &stop()),
        }
    }
    fn peel(&mut self, mut r: R, ws: &mut Vec<Wrap>) -> R {
        let mut core = &r;
        while let Let(_, _, b) | Rec(_, b) = &**core {
            core = b;
        }
        if !(matches!(**core, Ctor(..)) || self.is_value(&core.clone())) {
            return r;
        }
        loop {
            r = match &*r {
                Let(x, a, b) => {
                    self.learn(*x, a);
                    ws.push(Wrap::Let(*x, a.clone()));
                    b.clone()
                }
                Rec(f, b) => {
                    ws.push(Wrap::Rec(f.clone()));
                    b.clone()
                }
                _ => return r,
            }
        }
    }
    fn learn(&mut self, x: u32, r: &R) {
        let r = match &**r {
            Ctor(i, _, a) if a.iter().all(|a| atom(a)) && self.tm.ind(*i).kind != Kind::Lazy => r.clone(),
            App(_, a) if a.iter().all(|a| atom(a)) && self.is_value(r) => r.clone(),
            Lam(..) if size(r, 24) <= 24 => self.occ.run(r),
            _ => return,
        };
        self.known.of = self.known.of.with(x, r);
    }
    /// Names a result, and the fields of a constructor.
    fn name(&mut self, r: R, ws: &mut Vec<Wrap>) -> R {
        let mut r = self.peel(r, ws);
        if atom(&r) {
            return r;
        }
        if let Ctor(i, k, a) = &*r {
            if self.tm.ind(*i).kind != Kind::Lazy {
                r = rc(Ctor(*i, *k, a.iter().map(|a| self.name(a.clone(), ws)).collect()));
            }
        }
        let x = self.tm.fresh();
        self.learn(x, &r);
        ws.push(Wrap::Let(x, r));
        rc(Var(x))
    }
    fn bind(&mut self, x: u32, a: SV, o: u8, env: &mut Env, ws: &mut Vec<Wrap>) {
        if o == DEAD {
            return;
        }
        if let Susp(t, e) = &a {
            if let App(f, _) = &**t {
                if let Fun(g, i) = sv(f, e) {
                    let Rec(fs, _) = &*g.node else { panic!() };
                    let whole = matches!(&**t, App(_, a) if a.len() == fs[i].1.len()) && self.pairs(&fs[i].2, &g.env, 0);
                    if let (Some(p), true) = (g.share[i].get(), whole && o != ONCE && self.dupable(t, e)) {
                        let r = self.simp(&rc(Proj(p, 0, t.clone())), e, &stop());
                        let r = self.name(r, ws); // the result of a recursive call is computed once
                        *env = env.with(x, Susp(rc(Ctor(p, 0, vec![r, rc(Proj(p, 1, t.clone()))])), e.clone()));
                        return;
                    }
                }
            }
        }
        let a = match &a {
            Susp(t, e) if !(o == ONCE || o == IN_LAM && self.workless(t, e, 0) || o == BRANCHES && weight(t, e, 10) <= 10 || self.dupable(t, e)) => {
                let r = self.simp(t, e, &stop());
                Out(self.name(r, ws))
            }
            _ => a,
        };
        *env = env.with(x, a);
    }
    fn fresh_into(&mut self, xs: &[u32], env: &mut Env) -> Vec<u32> {
        xs.iter()
            .map(|&x| {
                let y = self.tm.fresh();
                *env = env.with(x, Out(rc(Var(y))));
                y
            })
            .collect()
    }

    fn simp(&mut self, t: &R, env: &Env, k: &RK) -> R {
        let saved = self.known.clone();
        let mut ws = vec![];
        let (mut t, mut env, mut k) = (t.clone(), env.clone(), k.clone());
        let r = loop {
            self.work += 1;
            match &*t.clone() {
                Var(_) => match sv(&t, &env) {
                    Out(a) => break self.rebuild(a, &k),
                    Susp(u, e) => {
                        t = u;
                        env = e
                    }
                    Fun(g, i) => break self.call(&g, i, &k),
                },
                Val(_) | Const(_) => break self.rebuild(t, &k),
                App(f, a) => {
                    k = ap(a.iter().map(|x| sv(x, &env)).collect(), k);
                    t = f.clone()
                }
                Lam(xs, b) => {
                    let (a, rest) = args(&k, xs.len());
                    let n = a.len();
                    for (&x, a) in xs.iter().zip(a) {
                        let o = self.occ.get(x);
                        let o = if n == xs.len() || o == DEAD {
                            o
                        } else if o == ONCE {
                            IN_LAM
                        } else if o == BRANCHES {
                            MANY
                        } else {
                            o
                        };
                        self.bind(x, a, o, &mut env, &mut ws);
                    }
                    if n == xs.len() {
                        t = b.clone();
                        k = rest;
                        continue;
                    }
                    let mut ys = self.fresh_into(&xs[n..], &mut env);
                    let b = self.simp(b, &env, &stop());
                    let f = match &*b {
                        Lam(zs, c) => {
                            ys.extend(zs);
                            rc(Lam(ys, c.clone()))
                        }
                        _ if is_bot(&b) => b,
                        _ => rc(Lam(ys, b)),
                    };
                    break self.rebuild(f, &rest);
                }
                Let(x, a, b)
                    if matches!(&**b, Case(_, s, _) if matches!(**s, Var(v) if v == *x))
                        && self.occ.get(*x) != ONCE
                        && matches!(**a, Case(..) | Let(..) | App(..))
                        && !self.dupable(a, &env) =>
                {
                    let Case(i, _, alts) = &**b else { panic!() }; // the subject is looked at first, and named again in the branches
                    let alts = alts
                        .iter()
                        .enumerate()
                        .map(|(c, (xs, b))| {
                            (
                                xs.clone(),
                                if !mentions(b, *x) {
                                    b.clone()
                                } else {
                                    for &y in xs {
                                        self.occ.set(y, MANY);
                                    }
                                    rc(Let(*x, if xs.is_empty() { rc(Val(imm(c as i64))) } else { rc(Ctor(*i, c as u32, vars(xs))) }, b.clone()))
                                },
                            )
                        })
                        .collect();
                    t = rc(Case(*i, a.clone(), alts))
                }
                Let(x, a, b) => {
                    let (a, o) = (sv(a, &env), self.occ.get(*x));
                    self.bind(*x, a, o, &mut env, &mut ws);
                    t = b.clone()
                }
                Rec(fs, b) => {
                    let cheap = fs.iter().map(|f| Cell::new(self.cheap(&f.2, &env, 0))).collect();
                    let g = Rc::new(Group {
                        node: t.clone(),
                        env: env.clone(),
                        known: self.known.clone(),
                        made: Default::default(),
                        out: Default::default(),
                        cheap,
                        share: fs.iter().map(|_| Cell::new(None)).collect(),
                    });
                    for (i, f) in fs.iter().enumerate() {
                        env = env.with(f.0, Fun(g.clone(), i));
                    }
                    let r = self.simp(b, &env, &k);
                    let made = g.out.take();
                    break if made.is_empty() { r } else { rc(Rec(made, r)) };
                }
                Ctor(i, c, a) => match &*k.clone() {
                    Pr(of, j, r) if of == i => {
                        t = a[*j as usize].clone();
                        k = r.clone()
                    }
                    Cs(node, e, r) if matches!(**node, Case(of, ..) if of == *i) => {
                        let Case(_, _, alts) = &**node else { panic!() };
                        let (xs, b) = &alts[*c as usize];
                        let mut e = e.clone();
                        for (&x, a) in xs.iter().zip(a) {
                            let o = self.occ.get(x);
                            self.bind(x, sv(a, &env), o, &mut e, &mut ws);
                        }
                        t = b.clone();
                        env = e;
                        k = r.clone()
                    }
                    _ => {
                        let a: Vec<R> = a.iter().map(|x| self.simp(x, &env, &stop())).collect();
                        let r = match (self.tm.ind(*i).kind, &*a[0]) {
                        (Kind::Nat | Kind::Int, Val(v)) if is(*v, BOT) => a[0].clone(),
                        (Kind::Nat, Val(v)) => rc(Val(num::add(*v, imm(1)))),
                        (Kind::Int, Val(v)) => rc(Val(if *c == 0 { *v } else { num::sub(imm(-1), *v) })),
                        _ => match self.known.recent.iter().find(|p| matches!(&*p.1, Ctor(j, d, b) if i == j && c == d && a.iter().zip(b).all(|p| matches!((&**p.0, &**p.1), (Var(x), Var(y)) if x == y)))) {
                            Some(p) => rc(Var(p.0)), None => rc(Ctor(*i, *c, a)) } };
                        break self.rebuild(r, &k);
                    }
                },
                Proj(i, j, s) => {
                    k = Rc::new(Pr(*i, *j, k));
                    t = s.clone()
                }
                Case(_, s, _) => {
                    k = Rc::new(Cs(t.clone(), env.clone(), k));
                    t = s.clone()
                }
                Prim(p, a) => {
                    let a: Vec<R> = a
                        .iter()
                        .map(|x| {
                            let r = self.simp(x, &env, &stop());
                            self.peel(r, &mut ws)
                        })
                        .collect();
                    let seen: Vec<R> = a
                        .iter()
                        .map(|x| {
                            let s = if let Var(v) = **x { self.known.of.get(v).cloned().unwrap_or(x.clone()) } else { x.clone() };
                            if matches!(*s, Ctor(i, ..) if self.tm.ind(i).kind != Kind::Nat) {
                                rc(Var(0))
                            } else {
                                s
                            }
                        })
                        .collect();
                    break self.rebuild(prim::fold(*p, a, &seen), &k);
                }
                Call(..) => panic!(),
            }
        };
        self.known = saved;
        wrap(ws, r)
    }
    /// Puts a simplified term into its context.
    fn rebuild(&mut self, t: R, k: &RK) -> R {
        if is_bot(&t) {
            return t;
        }
        if let Const(c) = *t {
            if let Some(r) = self.unfold(c, k) {
                return r;
            }
        }
        let known = if let Var(v) = *t { self.known.of.get(v).cloned().unwrap_or(t.clone()) } else { t.clone() };
        match (&**k, &*known) {
            (Stop, Val(_)) => known,
            (Stop, _) => t,
            (Ap(..), Lam(xs, _)) if matches!(*t, Var(_)) && args(k, xs.len()).0.len() == xs.len() => self.simp(&known, &Env::default(), k),
            (Ap(..), App(..)) if matches!(*t, Var(_)) => self.simp(&known, &Env::default(), k),
            (Ap(..), _) => {
                let (a, rest) = args(k, 200);
                let mut a: Vec<R> = a.iter().map(|x| self.out(x)).collect();
                let r = if let App(f, b) = &*t {
                    a.splice(0..0, b.iter().cloned());
                    rc(App(f.clone(), a))
                } else {
                    rc(App(t, a))
                };
                self.rebuild(r, &rest)
            }
            (Pr(i, j, r), Ctor(of, _, a)) if of == i => self.rebuild(a[*j as usize].clone(), r),
            (Pr(i, j, r), _) => self.rebuild(rc(Proj(*i, *j, t)), r),
            (Cs(node, env, r), _) => {
                let Case(i, _, alts) = &**node else { panic!() };
                let kind = self.tm.ind(*i).kind;
                let pick = match &*known {
                    Ctor(of, c, a) if of == i && a.iter().all(|x| atom(x)) => Some((*c as usize, a.clone())),
                    Val(v) if kind == Kind::Nat => Some(if *v == imm(0) { (0, vec![]) } else { (1, vec![rc(Val(num::sub(*v, imm(1))))]) }),
                    Val(v) if kind == Kind::Int => {
                        Some(if num::is_neg(*v) { (1, vec![rc(Val(num::sub(imm(-1), *v)))]) } else { (0, vec![known.clone()]) })
                    }
                    Val(v) if is_imm(*v) => Some((val(*v) as usize, vec![])),
                    _ => None,
                };
                if let Some((c, a)) = pick {
                    let mut e = env.clone();
                    for (&x, a) in alts[c].0.iter().zip(a) {
                        e = e.with(x, Out(a));
                    }
                    return self.simp(&alts[c].1, &e, r);
                }
                let (saved, mut ws) = (self.known.clone(), vec![]);
                let t = if matches!(*t, Prim(..)) { t } else { self.name(t, &mut ws) };
                let r = if alts.iter().filter(|a| !is_bot(&a.1)).count() > 1 { self.dup(r, &mut ws) } else { r.clone() };
                let inner = self.known.clone();
                let alts: Alts = alts
                    .iter()
                    .enumerate()
                    .map(|(c, (xs, b))| {
                        let mut e = env.clone();
                        let ys = self.fresh_into(xs, &mut e);
                        if let Var(v) = *t {
                            let s = if ys.is_empty() { rc(Val(imm(c as i64))) } else { rc(Ctor(*i, c as u32, vars(&ys))) };
                            self.known.of = self.known.of.with(v, s.clone());
                            if !ys.is_empty() {
                                if self.known.recent.len() > 7 {
                                    self.known.recent.remove(0);
                                }
                                self.known.recent.push((v, s));
                            }
                        }
                        let b = self.simp(b, &e, &r);
                        self.known = inner.clone();
                        (ys, b)
                    })
                    .collect();
                self.known = saved;
                if alts.iter().all(|a| is_bot(&a.1)) {
                    return alts[0].1.clone();
                }
                wrap(ws, rc(Case(*i, t, alts)))
            }
        }
    }
    /// A context that may be used in several branches: what is large in it gets a name.
    fn dup(&mut self, k: &RK, ws: &mut Vec<Wrap>) -> RK {
        match &**k {
            Stop => k.clone(),
            Pr(i, j, r) => Rc::new(Pr(*i, *j, self.dup(r, ws))),
            Ap(a, r) => {
                let a = a
                    .iter()
                    .map(|x| match x {
                        Susp(t, e) if !self.dupable(t, e) => {
                            let t = self.simp(t, e, &stop());
                            Out(self.name(t, ws))
                        }
                        _ => x.clone(),
                    })
                    .collect();
                ap(a, self.dup(r, ws))
            }
            Cs(node, env, r) => {
                let Case(i, s, alts) = &**node else { panic!() };
                let r = if alts.iter().filter(|a| !is_bot(&a.1)).count() > 1 { self.dup(r, ws) } else { r.clone() };
                let alts = alts
                    .iter()
                    .map(|(xs, b)| {
                        if is_bot(b) || matches!(*r, Stop) && weight(b, env, 4) <= 4 {
                            return (xs.clone(), b.clone());
                        }
                        let used: Vec<u32> = xs.iter().copied().filter(|&x| self.occ.get(x) != DEAD).collect();
                        let mut e = env.clone();
                        let mut ys = self.fresh_into(&used, &mut e);
                        let body = self.simp(b, &e, &r);
                        if atom(&body) && !matches!(*body, Var(v) if ys.contains(&v)) {
                            return (xs.clone(), body);
                        }
                        let mut a = vars(&used);
                        if ys.is_empty() {
                            ys.push(self.tm.fresh());
                            a.push(self.tm.none());
                        }
                        let j = self.tm.fresh();
                        ws.push(Wrap::Let(j, rc(Lam(ys, body))));
                        (xs.clone(), rc(App(rc(Var(j)), a)))
                    })
                    .collect();
                Rc::new(Cs(rc(Case(*i, s.clone(), alts)), env.clone(), stop()))
            }
        }
    }
    fn unfold(&mut self, c: u32, k: &RK) -> Option<R> {
        let t = self.template(c)?;
        let (a, rest) = args(k, t.arity);
        let go = t.always
            || a.len() == t.arity
                && self.depth < 200
                && if t.arity == 0 || t.value && matches!(*rest, Pr(..)) {
                    match (&*t.t, &**k) {
                        (Ctor(i, c2, f), Cs(..)) if !t.value && self.tm.ind(*i).kind == Kind::Plain => {
                            let p = (0..f.len()).map(|j| rc(Proj(*i, j as u32, rc(Const(c))))).collect();
                            return Some(self.simp(&rc(Ctor(*i, *c2, p)), &Env::default(), k));
                        }
                        (Ctor(_, _, f), Pr(_, j, _)) => self.is_value(&f[*j as usize]),
                        (Val(_) | Const(_), _) => true,
                        (_, Stop) => false,
                        _ => t.value,
                    }
                } else {
                    let w = a.iter().map(|x| self.interesting(x)).max().unwrap();
                    let room = if self.work > 200000 { [8, 8, 30] } else { [24, 60, 500] };
                    t.size <= room[w as usize] + t.arity
                };
        if !go {
            return None;
        }
        self.depth += 1;
        let r = self.simp(&t.t, &Env::default(), k);
        self.depth -= 1;
        Some(r)
    }
    fn shape(&mut self, a: R, deep: usize, key: &mut Vec<u32>, flat: &mut Vec<R>, ws: &mut Vec<Wrap>) {
        let a = self.peel(a, ws);
        let s = if let Var(v) = *a { self.known.of.get(v).cloned().unwrap_or(a.clone()) } else { a.clone() };
        match &*s {
            _ if is_bot(&s) => key.push(GONE),
            Ctor(i, c, f) if deep > 0 && key.len() < 60 && self.tm.ind(*i).split => {
                key.extend([SPLIT, *i, *c, f.len() as u32]);
                for x in f {
                    self.shape(x.clone(), deep - 1, key, flat, ws);
                }
            }
            _ => {
                key.push(DYN);
                flat.push(a)
            }
        }
    }
    fn unshape(&mut self, key: &mut std::slice::Iter<u32>, xs: &mut Vec<u32>, ws: &mut Vec<Wrap>) -> R {
        match *key.next().unwrap() {
            DYN => {
                xs.push(self.tm.fresh());
                rc(Var(*xs.last().unwrap()))
            }
            GONE => self.tm.none(),
            _ => {
                let mut n = || *key.next().unwrap();
                let (i, c, n) = (n(), n(), n());
                let f = (0..n).map(|_| self.unshape(key, xs, ws)).collect();
                self.name(rc(Ctor(i, c, f)), ws)
            }
        }
    }
    /// A use of a local recursive function.
    fn call(&mut self, g: &Rc<Group>, i: usize, k: &RK) -> R {
        let Rec(fs, _) = &*g.node else { panic!() };
        let (_, xs, body) = &fs[i];
        let (a, rest) = args(k, xs.len());
        if a.len() < xs.len() {
            let ys = self.tm.freshes(xs.len() - a.len());
            let all = a.into_iter().chain(vars(&ys).into_iter().map(Out)).collect();
            let b = self.call(g, i, &ap(all, stop()));
            return self.rebuild(rc(Lam(ys, b)), &rest);
        }
        let mut env = g.env.clone();
        for (j, f) in fs.iter().enumerate() {
            env = env.with(f.0, Fun(g.clone(), j));
        }
        let (saved, mut ws) = (self.known.clone(), vec![]);
        let a: Vec<R> = a
            .iter()
            .map(|x| {
                let r = self.out(x);
                self.peel(r, &mut ws)
            })
            .collect();
        if let Case(_, s, _) = &**body {
            if let Some(m) = xs.iter().position(|&x| matches!(**s, Var(v) if v == x)) {
                let m = if let Var(v) = *a[m] { self.known.of.get(v).cloned().unwrap_or(a[m].clone()) } else { a[m].clone() };
                if matches!(*m, Val(v) if v == imm(0)) || matches!(*m, Ctor(..) | Val(_)) && g.cheap[i].get() && matches!(*rest, Pr(_, 1, _)) {
                    for (&x, a) in xs.iter().zip(a) {
                        let a = self.name(a, &mut ws);
                        env = env.with(x, Out(a));
                    }
                    let r = self.simp(body, &env, &rest);
                    self.known = saved;
                    return wrap(ws, r);
                }
            }
        }
        let deep = if g.made.borrow().len() < 6 { 4 } else { 0 };
        let (mut key, mut flat, mut rest) = (vec![], vec![], rest);
        for x in a {
            self.shape(x, deep, &mut key, &mut flat, &mut ws);
        }
        if matches!(*rest, Ap(..)) {
            g.cheap[i].set(true);
        }
        while key.len() < 60 {
            match &*rest.clone() {
                Ap(b, r) => {
                    for x in b {
                        let x = self.out(x);
                        self.shape(x, deep, &mut key, &mut flat, &mut ws);
                    }
                    rest = r.clone()
                }
                Pr(t, j, r) if self.tm.ind(*t).kind == Kind::Lazy => {
                    key.extend([FIRST + j, *t]);
                    rest = r.clone()
                }
                _ => break,
            }
        }
        let old = g.made.borrow().iter().find(|m| m.0 == i && m.1 == key).map(|m| m.2);
        let f = old.unwrap_or_else(|| {
            let f = self.tm.fresh();
            g.made.borrow_mut().push((i, key.clone(), f));
            if let [.., FIRST, p] = key[..] {
                if self.tm.inds.get(&p).map_or(false, |d| d.kind == Kind::Lazy) {
                    g.share[i].set(Some(p));
                }
            }
            let here = std::mem::replace(&mut self.known, g.known.clone());
            let (mut ys, mut inner, mut it, mut frames) = (vec![], vec![], key.iter(), vec![]);
            for &x in xs {
                let a = self.unshape(&mut it, &mut ys, &mut inner);
                env = env.with(x, Out(a));
            }
            while let Some(&s) = it.as_slice().first() {
                if s == FIRST || s == FIRST + 1 {
                    it.next();
                    frames.push(Err((*it.next().unwrap(), s - FIRST)));
                } else {
                    frames.push(Ok(self.unshape(&mut it, &mut ys, &mut inner)));
                }
            }
            let k = frames.into_iter().rev().fold(stop(), |k, f| match f {
                Ok(a) => ap(vec![Out(a)], k),
                Err((t, j)) => Rc::new(Pr(t, j, k)),
            });
            let b = self.simp(body, &env, &k);
            self.known = here;
            if ys.is_empty() {
                ys.push(self.tm.fresh());
            }
            g.out.borrow_mut().push((f, ys, wrap(inner, b)));
            f
        });
        if flat.is_empty() {
            flat.push(self.tm.none());
        }
        let r = self.rebuild(rc(App(rc(Var(f)), flat)), &rest);
        self.known = saved;
        wrap(ws, r)
    }
}
