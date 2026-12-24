//! From the kernel's terms to untyped ones.  Types and proofs become the mark "no value"; a mistake in telling them can only lose a result.
use crate::{heap::*, num, olean::*, prim};
use std::rc::Rc;
pub type R = Rc<T>;
pub type Alts = Vec<(Vec<u32>, R)>;
pub type Funs = Vec<(u32, Vec<u32>, R)>;
pub enum T {
    Var(u32),
    Val(V),
    Const(u32),
    App(R, Vec<R>),
    Lam(Vec<u32>, R),
    Let(u32, R, R),
    Rec(Funs, R),           // local recursive functions
    Ctor(u32, u32, Vec<R>), // type, constructor, the fields that are kept
    Proj(u32, u32, R),
    Case(u32, R, Alts),
    Prim(u8, Vec<R>),
    Call(u32, Vec<R>), // of a function made by the simplifier
}
use T::*;
#[derive(PartialEq, Clone, Copy)]
pub enum Kind {
    Plain,
    Wrap,
    Unit,
    Nat,
    Int,
    Array,
    Lazy,
    Prop,
} // Wrap: one constructor with one field kept, represented by the field
pub struct Ind {
    pub kind: Kind,
    pub keep: Vec<Vec<bool>>,
    pub split: bool,
}
pub struct Sig {
    pub gone: Vec<bool>,
    pub inst: Vec<bool>,
    pub void: Vec<bool>,
} // void[n]: applied to n arguments it is a type or a proof
#[derive(Clone, Copy)]
struct B {
    t: Option<u32>,
    sort: Option<bool>,
} // sort: its type ends in a sort, and that is Prop
enum Class {
    Data,
    Proof,
    Type(bool),
}
pub enum Source {
    Named(O),
    Closed(O),
}
#[derive(Default)]
pub struct Terms {
    pub consts: Map<Name, O>,
    pub late: Map<O, ()>,
    pub spans: Vec<(O, O, String)>,
    pub ids: Map<Name, u32>,
    by_ptr: Map<O, u32>,
    pub source: Vec<Source>,
    pub inds: Map<u32, Rc<Ind>>,
    sigs: Map<(u32, u32), Rc<Sig>>,
    closed: Map<O, (R, usize)>,
    pub why: Vec<String>,
    pub gone: Option<R>,
    group: Vec<(u32, u32)>,
    shared: usize,
    pub used: std::collections::BTreeSet<String>,
    pub rules: Map<String, String>,
    within: String,
}
pub fn rc(t: T) -> R { Rc::new(t) }
pub fn fresh() -> u32 {
    static mut NEXT: u32 = 0;
    unsafe {
        NEXT += 1;
        NEXT
    }
}
/// A function with n parameters at least.
pub fn eta(t: R, n: usize) -> R {
    let (xs, b) = if let Lam(xs, b) = &*t { (xs.clone(), b.clone()) } else { (vec![], t.clone()) };
    if xs.len() >= n || is_bot(&t) {
        return t;
    }
    let ys: Vec<u32> = (xs.len()..n).map(|_| fresh()).collect();
    let b = app(b, vars(&ys));
    rc(Lam([xs, ys].concat(), b))
}
#[derive(Clone)]
struct Clo(Option<(O, Rc<Vec<Clo>>)>);
pub fn app(f: R, a: Vec<R>) -> R {
    if a.is_empty() {
        f
    } else {
        rc(App(f, a))
    }
}
pub fn lam(x: Vec<u32>, b: R) -> R {
    if x.is_empty() {
        b
    } else {
        rc(Lam(x, b))
    }
}
pub fn vars(x: &[u32]) -> Vec<R> { x.iter().map(|&v| rc(Var(v))).collect() }
pub fn is_bot(t: &T) -> bool { matches!(t, Val(v) if is(*v, BOT)) }
pub fn kids(t: &T, f: &mut dyn FnMut(&R)) {
    match t {
        Var(_) | Val(_) | Const(_) => {}
        App(g, a) => {
            f(g);
            a.iter().for_each(f)
        }
        Lam(_, b) | Proj(_, _, b) => f(b),
        Let(_, a, b) => {
            f(a);
            f(b)
        }
        Rec(g, b) => {
            g.iter().for_each(|x| f(&x.2));
            f(b)
        }
        Ctor(_, _, a) | Prim(_, a) | Call(_, a) => a.iter().for_each(f),
        Case(_, s, a) => {
            f(s);
            a.iter().for_each(|x| f(&x.1))
        }
    }
}
/// The same node with other subterms, which are visited in the order of kids.
pub fn rebuilt(t: &R, f: &mut dyn FnMut(&R) -> R) -> R {
    rc(match &**t {
        Var(_) | Val(_) | Const(_) => return t.clone(),
        App(g, a) => App(f(g), a.iter().map(f).collect()),
        Lam(x, b) => Lam(x.clone(), f(b)),
        Let(x, a, b) => Let(*x, f(a), f(b)),
        Rec(g, b) => Rec(g.iter().map(|g| (g.0, g.1.clone(), f(&g.2))).collect(), f(b)),
        Ctor(i, k, a) => Ctor(*i, *k, a.iter().map(f).collect()),
        Prim(p, a) => Prim(*p, a.iter().map(f).collect()),
        Call(g, a) => Call(*g, a.iter().map(f).collect()),
        Proj(i, k, a) => Proj(*i, *k, f(a)),
        Case(i, s, a) => Case(*i, f(s), a.iter().map(|x| (x.0.clone(), f(&x.1))).collect()),
    })
}
pub fn mentions(t: &T, v: u32) -> bool {
    let mut r = matches!(t, Var(x) if *x == v);
    kids(t, &mut |k| r = r || mentions(k, v));
    r
}
/// The number of nodes, up to about a limit.
pub fn size(t: &T, limit: usize) -> usize {
    let mut n = 1;
    kids(t, &mut |k| {
        if n <= limit {
            n += size(k, limit - n)
        }
    });
    n
}
pub fn spine(mut e: O) -> (O, Vec<O>) {
    let mut a = vec![];
    loop {
        match tag(e) {
            5 => {
                a.push(fld(e, 1));
                e = fld(e, 0)
            }
            10 => e = fld(e, 1),
            _ => {
                a.reverse();
                return (e, a);
            }
        }
    }
}
pub fn cv(c: O, i: usize) -> O { fld(fld(fld(c, 0), 0), i) } // name, universe parameters, type
pub fn num_at(c: O, i: usize) -> usize { small(fld(fld(c, 0), i)) }
fn zero(l: O, z: &[(O, bool)]) -> bool {
    match tag(l) {
        0 => true,
        2 => zero(fld(l, 0), z) && zero(fld(l, 1), z),
        3 => zero(fld(l, 1), z),
        4 => z.iter().any(|p| p.1 && same_name(p.0, fld(l, 0))),
        _ => false,
    }
}
fn positive(l: O) -> bool {
    match tag(l) {
        1 => true,
        2 => positive(fld(l, 0)) || positive(fld(l, 1)),
        3 => positive(fld(l, 1)),
        _ => false,
    }
}
/// Equality of types, but for names of variables and annotations.
fn alike(a: O, b: O) -> bool {
    match (tag(a), tag(b)) {
        (10, _) => alike(fld(a, 1), b),
        (_, 10) => alike(a, fld(b, 1)),
        (5, 5) => alike(fld(a, 0), fld(b, 0)) && alike(fld(a, 1), fld(b, 1)),
        (6, 6) | (7, 7) => alike(fld(a, 1), fld(b, 1)) && alike(fld(a, 2), fld(b, 2)),
        _ => same(a, b),
    }
}
fn loose(e: O) -> bool {
    let n = byte(e + 6) as usize;
    (unsafe { *((e + 8 + 8 * n) as *const u64) }) >> 44 != 0
}

impl Terms {
    pub fn fresh(&mut self) -> u32 { fresh() }
    pub fn freshes(&mut self, n: usize) -> Vec<u32> { (0..n).map(|_| self.fresh()).collect() }
    pub fn none(&mut self) -> R {
        if self.gone.is_none() {
            let b = self.stuck("a type or a proof".into());
            self.gone = Some(b);
        }
        self.gone.clone().unwrap()
    }
    pub fn stuck(&mut self, s: String) -> R {
        self.why.push(s);
        rc(Val(bot(self.why.len() - 1)))
    }
    pub fn id(&mut self, n: O) -> u32 {
        if let Some(&i) = self.by_ptr.get(&n) {
            return i;
        }
        let i = match self.ids.get(&Name(n)) {
            Some(&i) => i,
            None => {
                let c = *self.consts.get(&Name(n)).unwrap_or_else(|| panic!("unknown constant {}", name(n)));
                self.source.push(Source::Named(c));
                self.ids.insert(Name(n), self.source.len() as u32 - 1);
                self.source.len() as u32 - 1
            }
        };
        self.by_ptr.insert(n, i);
        i
    }
    pub fn anon(&mut self, e: O) -> u32 {
        self.source.push(Source::Closed(e));
        self.source.len() as u32 - 1
    }
    pub fn info(&self, c: u32) -> O {
        match self.source[c as usize] {
            Source::Named(o) => o,
            _ => panic!(),
        }
    }
    pub fn name_of(&self, c: u32) -> String {
        match self.source[c as usize] {
            Source::Named(o) => name(cv(o, 0)),
            _ => format!("closed{c}"),
        }
    }
    pub fn lookup(&mut self, s: &str) -> Option<u32> {
        let c = *self.consts.get(&Name(s.split('.').fold(1, extend)))?;
        Some(self.id(cv(c, 0)))
    }
    fn zeros(&mut self, head: O, z: &[(O, bool)]) -> (u32, Vec<(O, bool)>) {
        let c = self.id(fld(head, 0));
        (c, list(cv(self.info(c), 1)).into_iter().zip(list(fld(head, 1))).map(|(p, l)| (p, zero(l, z))).collect())
    }
    /// The number of arguments that a type admits, through definitions.
    fn arrows(&mut self, ty: O, depth: usize) -> usize {
        let (mut e, mut env, mut stack, mut n) = (ty, Rc::new(vec![Clo(None); depth]), vec![], 0);
        for _ in 0..200 {
            let mut push = |c: Clo| Rc::make_mut(&mut env).push(c);
            match tag(e) {
                7 => {
                    n += 1;
                    push(Clo(None));
                    e = fld(e, 2)
                }
                6 => {
                    let Some(a) = stack.pop() else { break };
                    push(a);
                    e = fld(e, 2)
                }
                5 => {
                    stack.push(Clo(Some((fld(e, 1), env.clone()))));
                    e = fld(e, 0)
                }
                10 => e = fld(e, 1),
                0 => {
                    let Clo(Some((x, y))) = env[env.len() - 1 - small(fld(e, 0))].clone() else { break };
                    e = x;
                    env = y
                }
                4 => {
                    let c = self.id(fld(e, 0));
                    let c = self.info(c);
                    if tag(c) != 1 {
                        break;
                    }
                    e = fld(fld(c, 0), 1);
                    env = Rc::new(vec![])
                }
                _ => break,
            }
        }
        n
    }
    /// What inhabits a type.
    fn class(&mut self, ty: O, cx: &mut Vec<B>, z: &[(O, bool)], fuel: usize) -> Class {
        let n = cx.len();
        let mut ty = ty;
        let r = loop {
            let (f, a) = spine(ty);
            match tag(f) {
                3 => break Class::Type(zero(fld(f, 0), z)),
                6 | 7 | 8 => {
                    let b = self.binder(fld(f, 1), cx, z);
                    cx.push(b);
                    ty = fld(f, 2 + (tag(f) == 8) as usize)
                }
                0 => break if cx[cx.len() - 1 - small(fld(f, 0))].sort == Some(true) { Class::Proof } else { Class::Data },
                11 => {
                    let i = self.id(fld(f, 0));
                    let c = self.id(fld(fld(fld(self.info(i), 0), 4), 0));
                    let c = self.info(c);
                    let (mut t, mut cy) = (cv(c, 2), vec![]);
                    for _ in 0..num_at(c, 3) + small(fld(f, 1)) {
                        cy.push(B { t: None, sort: None });
                        t = fld(t, 2);
                    }
                    break if let Class::Type(true) = self.class(fld(t, 1), &mut cy, &[], fuel) { Class::Proof } else { Class::Data };
                }
                4 => {
                    let (c, y) = self.zeros(f, z);
                    let c = self.info(c);
                    if !a.is_empty() && ["optParam", "autoParam", "outParam"].contains(&&*name(cv(c, 0))) {
                        ty = a[0];
                        continue;
                    }
                    if let Class::Type(true) = self.class(cv(c, 2), &mut vec![], &y, fuel) {
                        break Class::Proof;
                    }
                    if tag(c) == 1 && fuel > 0 {
                        if let Class::Type(p) = self.class(fld(fld(c, 0), 1), &mut vec![], &y, fuel - 1) {
                            break Class::Type(p);
                        }
                    }
                    break Class::Data;
                }
                _ => break Class::Data,
            }
        };
        cx.truncate(n);
        r
    }
    fn binder(&mut self, ty: O, cx: &mut Vec<B>, z: &[(O, bool)]) -> B {
        match self.class(ty, cx, z, 2) {
            Class::Data => B { t: Some(0), sort: None },
            Class::Proof => B { t: None, sort: None },
            Class::Type(p) => B { t: None, sort: Some(p) },
        }
    }
    pub fn sig(&mut self, head: O) -> (u32, Rc<Sig>) {
        let (c, z) = self.zeros(head, &[]);
        (c, self.sig_of(c, &z))
    }
    pub fn sig_of(&mut self, c: u32, z: &[(O, bool)]) -> Rc<Sig> {
        let key = (c, z.iter().fold(0, |m, p| m << 1 | p.1 as u32));
        if let Some(s) = self.sigs.get(&key) {
            return s.clone();
        }
        let (mut ty, mut cx, mut s) = (cv(self.info(c), 2), vec![], Sig { gone: vec![], inst: vec![], void: vec![] });
        loop {
            while tag(ty) == 10 {
                ty = fld(ty, 1);
            }
            if tag(ty) != 7 {
                break;
            }
            let b = self.binder(fld(ty, 1), &mut cx, z);
            cx.push(b);
            s.gone.push(b.t.is_none());
            s.inst.push(scalar(ty, 8) == 3);
            ty = fld(ty, 2);
        }
        let v = self.binder(ty, &mut cx, z).t.is_none();
        s.void = vec![v; 1];
        let s = Rc::new(s);
        self.sigs.insert(key, s.clone());
        s
    }
    pub fn ind(&mut self, i: u32) -> Rc<Ind> {
        if let Some(d) = self.inds.get(&i) {
            return d.clone();
        }
        let c = self.info(i);
        let np = num_at(c, 1);
        let keep: Vec<Vec<bool>> = list(fld(fld(c, 0), 4))
            .into_iter()
            .map(|k| {
                let k = self.id(k);
                self.sig_of(k, &[]).gone[np..].iter().map(|g| !g).collect()
            })
            .collect();
        let kept = keep.first().map_or(0, |k| k.iter().filter(|&&b| b).count());
        let n = name(cv(c, 0));
        let mut sort = cv(c, 2);
        while tag(sort) == 7 || tag(sort) == 10 {
            sort = fld(sort, if tag(sort) == 7 { 2 } else { 1 });
        }
        assert!(tag(sort) == 3, "the sort of {n} is behind a definition");
        let kind = match &*n {
            "Nat" => Kind::Nat,
            "Int" => Kind::Int,
            "Array" => Kind::Array,
            "PProd" => Kind::Lazy,
            _ if keep.len() == 1 && keep[0].is_empty() => Kind::Unit,
            _ if !positive(fld(sort, 0)) => Kind::Prop, // a proposition, for some universes at least
            _ if keep.len() == 1 && kept == 0 => Kind::Unit,
            _ if keep.len() == 1 && kept == 1 && scalar(fld(c, 0), 0) == 0 => Kind::Wrap,
            _ => Kind::Plain,
        };
        let d = Rc::new(Ind { kind, keep, split: ["PSigma", "PSum", "Prod", "MProd"].contains(&&*n) });
        self.inds.insert(i, d.clone());
        d
    }
    pub fn construct(&mut self, i: u32, k: usize, fields: Vec<R>) -> R {
        let d = self.ind(i);
        let f: Vec<R> = fields.into_iter().zip(&d.keep[k]).filter(|p| *p.1).map(|p| p.0).collect();
        match d.kind {
            Kind::Prop => self.none(),
            Kind::Wrap => f[0].clone(),
            Kind::Array => rc(Prim(prim::OF_LIST, f)),
            _ if f.is_empty() => rc(Val(imm(k as i64))),
            _ => rc(Ctor(i, k as u32, f)),
        }
    }
    pub fn literal(&mut self, e: O) -> V {
        let l = fld(e, 0);
        if tag(l) == 0 {
            num::of_limbs(false, &nat(fld(l, 0)))
        } else {
            let s = bytes(fld(l, 0));
            assert!(std::str::from_utf8(s).is_ok());
            arr_of(s.iter().map(|&b| imm(b as i64)))
        }
    }
    pub fn closed_term(&mut self, e: O) -> R { self.tr0(e, &mut vec![]) }
    fn tr(&mut self, e: O, cx: &mut Vec<B>) -> R {
        if tag(e) != 5 || loose(e) || !self.group.is_empty() {
            return self.tr0(e, cx);
        }
        if let Some((t, n)) = self.closed.get(&e).cloned() {
            // a large closed term that comes again gets a name
            if n > 200 {
                let c = rc(Const(self.anon(e)));
                self.closed.insert(e, (c.clone(), 0));
                return c;
            }
            return t;
        }
        let t = self.tr0(e, &mut vec![]);
        self.closed.insert(e, (t.clone(), size(&t, 200)));
        t
    }
    fn tr0(&mut self, e: O, cx: &mut Vec<B>) -> R {
        match tag(e) {
            0 => match cx[cx.len() - 1 - small(fld(e, 0))].t {
                Some(v) => rc(Var(v)),
                None => self.none(),
            },
            3 | 7 => self.none(),
            6 => {
                let (n, mut e, mut xs) = (cx.len(), e, vec![]);
                while tag(e) == 6 {
                    let mut b = self.binder(fld(e, 1), cx, &[]);
                    let v = self.fresh();
                    b.t = b.t.map(|_| v);
                    xs.push(v);
                    cx.push(b);
                    e = fld(e, 2);
                }
                let b = self.tr(e, cx);
                cx.truncate(n);
                if is_bot(&b) {
                    b
                } else {
                    rc(Lam(xs, b))
                }
            }
            8 => {
                let mut b = self.binder(fld(e, 1), cx, &[]);
                let x = if b.t.is_some() {
                    b.t = Some(self.fresh());
                    let x = self.tr(fld(e, 2), cx);
                    Some(if let Lam(..) = *x { eta(x, self.arrows(fld(e, 1), cx.len())) } else { x })
                } else {
                    None
                };
                cx.push(b);
                let r = self.tr(fld(e, 3), cx);
                cx.pop();
                match x {
                    Some(x) => rc(Let(b.t.unwrap(), x, r)),
                    None => r,
                }
            }
            9 => rc(Val(self.literal(e))),
            10 => self.tr(fld(e, 1), cx),
            11 => {
                let i = self.id(fld(e, 0));
                let (d, k) = (self.ind(i), small(fld(e, 1)));
                if d.kind == Kind::Prop || !d.keep[0][k] {
                    return self.none();
                }
                let s = self.tr(fld(e, 2), cx);
                match d.kind {
                    Kind::Wrap => s,
                    Kind::Array => rc(Prim(prim::TO_LIST, vec![s])),
                    _ => rc(Proj(i, d.keep[0][..k].iter().filter(|&&b| b).count() as u32, s)),
                }
            }
            4 | 5 => {
                let (f, a) = spine(e);
                if tag(f) != 4 {
                    let f = self.tr(f, cx);
                    if is_bot(&f) {
                        return f;
                    }
                    let a = a.iter().map(|&x| self.tr(x, cx)).collect();
                    return app(f, a);
                }
                let (c, s) = self.sig(f);
                let info = self.info(c);
                if s.void[0] || tag(info) == 2 {
                    return self.none();
                }
                if tag(info) == 0 || name(cv(info, 0)) == "Classical.propDecidable" {
                    return self.stuck(format!("axiom {} in {}", name(cv(info, 0)), self.within));
                }
                let mut a: Vec<R> =
                    a.iter().enumerate().map(|(i, &x)| if s.gone.get(i) == Some(&true) { self.none() } else { self.tr(x, cx) }).collect();
                if let Some(g) = self.group.iter().find(|g| g.0 == c) {
                    return app(rc(Var(g.1)), a.split_off(self.shared));
                }
                if tag(info) == 6 && a.len() == s.gone.len() {
                    let i = self.id(fld(fld(info, 0), 1));
                    return self.construct(i, num_at(info, 2), a.split_off(num_at(info, 3)));
                }
                app(rc(Const(c)), a)
            }
            _ => panic!("not a closed term"),
        }
    }
    /// A recursor as a family of local functions, read from the rules of the recursor and of those that it calls.
    fn recursor(&mut self, c: u32) -> R {
        let info = self.info(c);
        let shared = (2..6).filter(|&i| i != 3).map(|i| num_at(info, i)).sum();
        let outer = self.freshes(shared);
        let (mut group, mut funs, mut i) = (vec![(c, self.fresh())], vec![], 0);
        while i < group.len() {
            let r = self.info(group[i].0);
            let xs = self.freshes(num_at(r, 3) + 1);
            let (mut alts, mut ty) = (vec![], None);
            for rule in list(fld(fld(r, 0), 6)) {
                let k = self.id(fld(rule, 0));
                let k = self.info(k);
                let t = self.id(fld(fld(k, 0), 1));
                ty = Some(t);
                let (d, nf, mut rhs) = (self.ind(t), small(fld(rule, 1)), fld(rule, 2));
                let mut todo = vec![rhs]; // the recursors that the rule calls
                while let Some(e) = todo.pop() {
                    match tag(e) {
                        4 => {
                            let n = self.id(fld(e, 0));
                            if tag(self.info(n)) == 7 && !group.iter().any(|g| g.0 == n) {
                                let v = self.fresh();
                                group.push((n, v));
                            }
                        }
                        5 => todo.extend([fld(e, 0), fld(e, 1)]),
                        6 => todo.push(fld(e, 2)),
                        _ => {}
                    }
                }
                let mut result = cv(k, 2);
                while tag(result) == 7 {
                    result = fld(result, 2);
                }
                let indices = spine(result).1.split_off(num_at(k, 3));
                let (mut cx, mut fields) = (vec![], vec![]);
                for j in 0..shared + nf {
                    let mut b = self.binder(fld(rhs, 1), &mut cx, &[]);
                    if j < shared {
                        b.t = b.t.map(|_| outer[j]);
                    } else if !d.keep[num_at(k, 2)][j - shared] {
                        b.t = None;
                    } else if d.kind == Kind::Prop {
                        // the proof is not looked at: a field is a proof or one of the indices
                        b.t = indices.iter().position(|&x| tag(x) == 0 && small(fld(x, 0)) == shared + nf - 1 - j).map(|p| xs[p]);
                    } else {
                        let v = self.fresh();
                        fields.push(v);
                        b.t = Some(v);
                    }
                    cx.push(b);
                    rhs = fld(rhs, 2);
                }
                (self.group, self.shared) = (group.clone(), shared);
                let body = self.tr0(rhs, &mut cx);
                self.group.clear();
                alts.push((fields, body));
            }
            let major = rc(Var(*xs.last().unwrap()));
            let body = match ty.map(|t| (t, self.ind(t).kind)) {
                None => self.stuck("a case that cannot occur".into()),
                Some((_, Kind::Prop)) if alts.len() > 1 => self.none(),
                Some((_, Kind::Prop | Kind::Unit)) => alts[0].1.clone(),
                Some((_, Kind::Wrap)) => rc(Let(alts[0].0[0], major, alts[0].1.clone())),
                Some((_, Kind::Array)) => rc(Let(alts[0].0[0], rc(Prim(prim::TO_LIST, vec![major])), alts[0].1.clone())),
                Some((t, Kind::Lazy)) => (0..2).fold(alts[0].1.clone(), |b, j| rc(Let(alts[0].0[j], rc(Proj(t, j as u32, major.clone())), b))),
                Some((t, _)) => rc(Case(t, major, alts)),
            };
            funs.push((group[i].1, xs, body));
            i += 1;
        }
        let xs = self.freshes(funs[0].1.len());
        let call = app(rc(Var(funs[0].0)), vars(&xs));
        lam([outer, xs].concat(), rc(Rec(funs, call)))
    }
    /// Does a constant, with its proofs, rest on an axiom of a module with compiled evaluations?
    fn assumes(&self, c: O, seen: &mut Map<O, ()>) -> bool {
        if !self.late.contains_key(&c) || seen.insert(c, ()).is_some() {
            return false;
        }
        let mut todo = if (1..4).contains(&tag(c)) { vec![cv(c, 2), fld(fld(c, 0), 1)] } else { vec![cv(c, 2)] };
        if tag(c) == 5 {
            if list(fld(fld(c, 0), 4)).iter().any(|&k| self.assumes(self.consts[&Name(k)], seen)) {
                return true;
            }
        }
        while let Some(e) = todo.pop() {
            if seen.insert(e, ()).is_some() {
                continue;
            }
            match tag(e) {
                4 if self.assumes(self.consts[&Name(fld(e, 0))], seen) => return true,
                5 => todo.extend([fld(e, 0), fld(e, 1)]),
                6 | 7 => todo.extend([fld(e, 1), fld(e, 2)]),
                8 => todo.extend([fld(e, 1), fld(e, 2), fld(e, 3)]),
                10 => todo.push(fld(e, 1)),
                11 => todo.push(fld(e, 2)),
                _ => {}
            }
        }
        tag(c) == 0
    }
    /// The meaning of a constant as a term.
    pub fn meaning(&mut self, c: u32) -> R {
        let info = match self.source[c as usize] {
            Source::Closed(e) => return self.closed_term(e),
            Source::Named(o) => o,
        };
        let (n, s) = (name(cv(info, 0)), self.sig_of(c, &[]));
        self.within = n.clone();
        if let Some(op) = prim::find(&n) {
            self.used.insert(format!("primitive {n}"));
            let xs = self.freshes(s.gone.len());
            let a: Vec<u32> = xs.iter().zip(&s.gone).filter(|p| !p.1).map(|p| *p.0).collect();
            return lam(xs, if op == prim::BITS { rc(Val(imm(64))) } else { rc(Prim(op, vars(&a))) });
        }
        if let Some(thm) = self.rules.get(&n).cloned() {
            return self.by_theorem(c, &thm);
        }
        if n == "WellFounded.extrinsicFix" {
            // both of its branches meet the equation by which opaqueFix is run
            self.used.insert(format!("{n} as opaqueFix"));
            return rc(Const(self.lookup("_private.Init.WFExtrinsicFix.0.WellFounded.opaqueFix").unwrap()));
        }
        match tag(info) {
            1 => {
                assert!(scalar(fld(info, 0), 0) != 0, "unsafe {n}");
                let t = self.closed_term(fld(fld(info, 0), 1));
                eta(t, self.arrows(cv(info, 2), 0))
            }
            3 => {
                // nothing can be proved of an opaque constant but its type: it is given the meaning of a definition of the same type
                if n.contains(".wrapped._@.") {
                    self.used.insert(format!("opaque {n} as its own value"));
                    return self.closed_term(fld(fld(info, 0), 1));
                }
                let home = |c: O| self.spans.iter().find(|s| s.0 <= c && c < s.1).map(|s| &*s.2);
                let code = self
                    .consts
                    .get(&Name(extend(cv(info, 0), "_unsafe_rec")))
                    .filter(|&&d| tag(d) == 1 && scalar(fld(d, 0), 0) == 2 && home(d) == home(info));
                let later = n.strip_prefix("String.Internal.").map(|x| match x {
                    "extract" | "next" | "get" | "atEnd" => format!("String.Pos.Raw.{x}"),
                    "length" | "append" => format!("String.{x}"),
                    _ => format!("{n}Impl"),
                });
                let later =
                    later.and_then(|x| self.consts.get(&Name(x.split('.').fold(1, extend)))).filter(|&&d| home(d).unwrap().starts_with("Init."));
                let Some(&d) = code.or(later) else {
                    return self.stuck(format!("opaque {n}"));
                };
                let d = self.id(cv(d, 0));
                assert!(alike(cv(info, 2), cv(self.info(d), 2)) && same(cv(info, 1), cv(self.info(d), 1)), "another type for {n}");
                assert!(!self.assumes(self.info(d), &mut Map::default()), "the code of {n} rests on a compiled evaluation");
                self.used.insert(format!("opaque {n} as {}", self.name_of(d)));
                rc(Const(d))
            }
            4 => {
                let xs = self.freshes(s.gone.len());
                let v = vars(&xs);
                match scalar(fld(info, 0), 0) {
                    1 => lam(xs, v[2].clone()),
                    2 => lam(xs, app(v[3].clone(), vec![v[5].clone()])),
                    _ => self.none(),
                }
            }
            6 => {
                let xs = self.freshes(s.gone.len());
                let i = self.id(fld(fld(info, 0), 1));
                let b = self.construct(i, num_at(info, 2), vars(&xs[num_at(info, 3)..]));
                lam(xs, b)
            }
            7 => self.recursor(c),
            _ => self.stuck(format!("axiom {n}")),
        }
    }
    /// A theorem of the form ∀ xs, c ys = right side, with distinct variables ys, or c = d, in place of the definition of c.
    fn by_theorem(&mut self, c: u32, thm: &str) -> R {
        let t = self.lookup(thm).unwrap_or_else(|| panic!("no theorem {thm}"));
        let t = self.info(t);
        assert!(tag(t) == 2);
        self.used.insert(format!("theorem {thm}"));
        let (mut ty, mut cx, mut xs) = (cv(t, 2), vec![], vec![]);
        while tag(ty) == 7 {
            let mut b = self.binder(fld(ty, 1), &mut cx, &[]);
            let v = self.fresh();
            b.t = b.t.map(|_| v);
            xs.push(v);
            cx.push(b);
            ty = fld(ty, 2);
        }
        let (eq, a) = spine(ty);
        assert!(tag(eq) == 4 && name(fld(eq, 0)) == "Eq" && a.len() == 3);
        let (f, ys) = spine(a[1]);
        assert!(tag(f) == 4 && self.id(fld(f, 0)) == c && ys.len() == xs.len());
        let levels = list(fld(f, 1));
        assert!(levels.iter().enumerate().all(|(i, &l)| tag(l) == 4 && !levels[..i].iter().any(|&m| same_name(fld(l, 0), fld(m, 0)))));
        let ps: Vec<u32> = ys
            .iter()
            .map(|&y| {
                assert!(tag(y) == 0);
                xs[xs.len() - 1 - small(fld(y, 0))]
            })
            .collect();
        assert!(xs.iter().all(|x| ps.contains(x)));
        let b = self.tr0(a[2], &mut cx);
        lam(ps, b)
    }
}
