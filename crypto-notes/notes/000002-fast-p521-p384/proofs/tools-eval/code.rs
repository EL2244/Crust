//! Instructions for the machine.  A slot owns its value, unless it is lent; the last use moves it, other uses count it once more.
use crate::{
    heap::*,
    olean::Map,
    place::*,
    prim,
    simp::Simp,
    term::{T::*, *},
};
use std::{collections::BTreeSet, fmt::Write, rc::Rc};
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(u8)]
pub enum Op {
    Mov,
    Drop,
    Ret,
    Jump,
    Make,
    Field,
    Look,
    Unpack,
    Switch,
    IfZero,
    IfNeg,
    IfEq,
    IfLe,
    IfLt,
    Call,
    Tail,
    Again,
    Apply,
    TailApply,
    Close,
    Delay,
    Force,
    Once,
    Add,
    Sub,
    Prim2,
    Get,
    Prim,
}
#[derive(Clone, Copy, Debug)]
pub struct Ins {
    pub op: Op,
    pub p: u8,
    pub n: u16,
    pub d: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}
pub enum Src {
    Inst(u32, Vec<Option<R>>),
    Open(R),
    Placed(Vec<u32>, R),
    Done,
}
pub struct Fun {
    pub code: *const Ins,
    pub ops: *const u32,
    pub arity: usize,
    pub frame: usize,
    pub value: V,
    pub src: Src,
    pub name: Rc<str>,
    pub lent: Vec<bool>, // parameters that the caller keeps
    pub calls: u64,
    pub id: usize,
}
type S = BTreeSet<u32>;
enum Dest {
    Ret,
    To(u32, Vec<usize>),
}
#[derive(Default)]
pub struct Gen {
    pub s: Simp,
    pub funs: Vec<Box<Fun>>,
    pub consts: Vec<V>,
    keys: Map<String, u32>,
    lazy: S,
    lifted: Map<u32, (u32, Rc<Vec<u32>>)>,
    pub trace: Option<String>,
    code: Vec<Ins>,
    ops: Vec<u32>,
    slots: Map<u32, u32>,
    top: u32,
    most: u32,
    joins: Map<u32, (Vec<u32>, S, Vec<usize>)>,
    free: Free,
    lent: S, // variables whose values another frame keeps alive
    now: u32,
    name: Rc<str>,
}
fn print(t: &T, names: &mut Map<u32, usize>, o: &mut String) {
    let mut bind = |xs: &[u32], o: &mut String| {
        for x in xs {
            let n = names.get(&0).map_or(0, |n| n + 1);
            names.insert(0, n);
            names.insert(*x, n);
            write!(o, " x{n}").unwrap();
        }
    };
    match t {
        Var(v) => return write!(o, " x{}", names.get(v).map_or(1 << 40 | *v as usize, |n| *n)).unwrap(),
        Val(v) => {
            return if is_imm(*v) || is(*v, BIG) {
                write!(o, " {}", crate::num::show(*v))
            } else if is(*v, BOT) {
                write!(o, " !")
            } else {
                write!(o, " @{v}")
            }
            .unwrap()
        }
        Const(c) => return write!(o, " c{c}").unwrap(),
        App(..) => o.push_str(" (ap"),
        Lam(x, _) => {
            o.push_str(" (fun");
            bind(x, o);
            o.push('.')
        }
        Let(x, ..) => {
            o.push_str("\n(let");
            bind(&[*x], o)
        }
        Rec(f, _) => {
            o.push_str("\n(rec");
            for f in f {
                bind(&[f.0], o);
                bind(&f.1, o);
                o.push(';')
            }
        }
        Ctor(i, k, _) => write!(o, " (make{i}.{k}").unwrap(),
        Proj(i, k, _) => write!(o, " (proj{i}.{k}").unwrap(),
        Case(i, _, a) => {
            write!(o, "\n(case{i}").unwrap();
            for a in a {
                bind(&a.0, o);
                o.push('|')
            }
        }
        Prim(p, _) => write!(o, " ({}", prim::NAMES.get(*p as usize).unwrap_or(&if *p == FORCE { "force" } else { "delay" })).unwrap(),
        Call(f, _) => write!(o, " (f{f}").unwrap(),
    }
    kids(t, &mut |k| print(k, names, o));
    o.push(')')
}
pub fn show(t: &T) -> String {
    let mut o = String::new();
    print(t, &mut Map::default(), &mut o);
    o
}
impl Gen {
    pub fn fun(&mut self, arity: usize, src: Src, name: Rc<str>) -> u32 {
        self.funs.push(Box::new(Fun {
            code: std::ptr::null(),
            ops: std::ptr::null(),
            arity,
            frame: 0,
            value: 0,
            src,
            name,
            lent: vec![],
            calls: 0,
            id: self.funs.len(),
        }));
        self.funs.len() as u32 - 1
    }
    pub fn instance(&mut self, c: u32, a: Vec<Option<R>>) -> u32 {
        let mut key = format!("{c}");
        for x in &a {
            match x {
                None => key.push('_'),
                Some(t) => key += &show(t),
            }
        }
        if let Some(&f) = self.keys.get(&key) {
            return f;
        }
        let f = self.fun(a.iter().filter(|x| x.is_none()).count(), Src::Inst(c, a), self.s.tm.name_of(c).into());
        self.keys.insert(key, f);
        f
    }
    /// Calls of constants go to functions made for their number of arguments and their closed arguments of function type; closed terms are evaluated once.
    fn resolve(&mut self, t: &R, top: bool, fr: &mut Free) -> R {
        if !top && !matches!(**t, Var(_) | Val(_) | Const(_)) && fr.of(t).is_empty() && !matches!(&**t, App(f, _) if matches!(**f, Const(_))) {
            let key = show(t);
            if let Some(&f) = self.keys.get(&key) {
                return rc(Call(f, vec![]));
            }
            let f = self.fun(0, Src::Open(t.clone()), self.name.clone());
            self.keys.insert(key, f);
            return rc(Call(f, vec![]));
        }
        let none = vec![];
        let (c, a) = match &**t {
            Const(c) => (*c, &none),
            App(f, a) if matches!(**f, Const(_)) => {
                let Const(c) = **f else { panic!() };
                (c, a)
            }
            _ => {
                let mut r = |x: &R, top: bool| self.resolve(x, top, fr);
                return rc(match &**t {
                    App(f, a) => App(r(f, top), a.iter().map(|x| r(x, top)).collect()),
                    Lam(x, b) => Lam(x.clone(), r(b, false)),
                    Let(x, a, b) => Let(*x, r(a, top), r(b, top)),
                    Rec(f, b) => Rec(f.iter().map(|f| (f.0, f.1.clone(), r(&f.2, false))).collect(), r(b, top)),
                    Ctor(i, k, a) => Ctor(*i, *k, a.iter().map(|x| r(x, top)).collect()),
                    Prim(p, a) => Prim(*p, a.iter().map(|x| r(x, top)).collect()),
                    Proj(i, k, a) => Proj(*i, *k, r(a, top)),
                    Case(i, s, a) => Case(*i, r(s, top), a.iter().map(|x| (x.0.clone(), r(&x.1, top))).collect()),
                    _ => return t.clone(),
                });
            }
        };
        let n = self.s.arity(c);
        if n == 0 {
            let f = self.instance(c, vec![]);
            return app(rc(Call(f, vec![])), a.iter().map(|x| self.resolve(x, top, fr)).collect());
        }
        if a.len() < n {
            let mut ls = vec![];
            let ys = self.s.tm.freshes(n - a.len());
            let all = a
                .iter()
                .map(|x| {
                    if matches!(**x, Var(_)) || self.s.fixed(x, fr) {
                        x.clone()
                    } else {
                        let v = self.s.tm.fresh();
                        ls.push((v, x.clone()));
                        rc(Var(v))
                    }
                })
                .chain(vars(&ys))
                .collect();
            let e = ls.into_iter().rev().fold(rc(Lam(ys, rc(App(rc(Const(c)), all)))), |b, (x, r)| rc(Let(x, r, b)));
            return self.resolve(&e, top, fr);
        }
        let all = !top && fr.of(t).is_empty();
        let shape: Vec<Option<R>> = a.iter().map(|x| if all || self.s.fixed(x, fr) { Some(x.clone()) } else { None }).collect();
        let rest = a.iter().zip(&shape).filter(|p| p.1.is_none()).map(|p| self.resolve(p.0, top, fr)).collect();
        rc(Call(self.instance(c, shape), rest))
    }
    pub fn compile(&mut self, f: u32) {
        self.name = self.funs[f as usize].name.clone();
        let (xs, t) = match std::mem::replace(&mut self.funs[f as usize].src, Src::Done) {
            Src::Placed(xs, t) => (xs, t),
            src => {
                let (xs, t) = match src {
                    Src::Inst(c, a) => {
                        let head = match self.s.template(c) {
                            Some(t) => t.t,
                            None => self.s.raw(c),
                        };
                        let mut xs = vec![];
                        let a = a
                            .into_iter()
                            .map(|x| {
                                x.unwrap_or_else(|| {
                                    xs.push(self.s.tm.fresh());
                                    rc(Var(*xs.last().unwrap()))
                                })
                            })
                            .collect();
                        (xs, self.s.passes(app(head, a)))
                    }
                    Src::Open(t) => (vec![], t),
                    _ => panic!("a constant that needs its own value: {}", self.name),
                };
                let t = self.resolve(&t, xs.is_empty(), &mut Free::default());
                (xs, Place::new(&mut self.s, &mut self.lazy).go(&t, vec![]))
            }
        };
        if self.trace.as_deref().map_or(false, |n| self.name.contains(n)) {
            eprintln!("f{f} {} {}", self.name, show(&Lam(xs.clone(), t.clone())));
        }
        (self.code, self.ops, self.slots, self.free, self.top) =
            (vec![], vec![], xs.iter().enumerate().map(|p| (*p.1, p.0 as u32)).collect(), Free::default(), xs.len() as u32);
        self.most = self.top;
        self.joins.clear();
        self.lent = xs.iter().zip(&self.funs[f as usize].lent).filter(|p| *p.1).map(|p| *p.0).collect();
        self.now = f;
        let need = self.fv(&t);
        self.drops(&xs.iter().copied().collect(), &need);
        self.gen(&t, &mut Dest::Ret, &S::new());
        let u = &mut self.funs[f as usize];
        u.frame = self.most as usize + 1;
        u.ops = Vec::leak(std::mem::take(&mut self.ops)).as_ptr();
        u.code = Vec::leak(std::mem::take(&mut self.code)).as_ptr();
    }
    fn fv(&mut self, t: &R) -> S {
        let mut s = S::new();
        for &v in self.free.of(t).iter() {
            if let Some(j) = self.joins.get(&v) {
                s.extend(&j.1)
            } else if let Some(l) = self.lifted.get(&v) {
                s.extend(l.1.iter())
            } else {
                s.insert(v);
            }
        }
        s
    }
    fn emit(&mut self, op: Op, p: u8, n: usize, d: u32, a: u32, b: u32, c: u32) -> usize {
        assert!(n < 1 << 16);
        self.code.push(Ins { op, p, n: n as u16, d, a, b, c });
        self.code.len() - 1
    }
    fn slot(&mut self) -> u32 {
        self.top += 1;
        self.most = self.most.max(self.top);
        self.top - 1
    }
    fn drops(&mut self, have: &S, need: &S) {
        for v in have.difference(need) {
            if self.lent.contains(v) {
                continue;
            }
            let s = self.slots[v];
            self.emit(Op::Drop, 0, 0, 0, s, 0, 0);
        }
    }
    fn constant(&mut self, v: V) -> u32 {
        self.consts.push(v);
        (self.consts.len() as u32 - 1) << 2 | 3
    }
    fn operands(&mut self, a: &[R], live: &S) -> Vec<u32> {
        (0..a.len())
            .map(|i| match *a[i] {
                Var(v) => {
                    self.slots[&v] << 2
                        | (live.contains(&v) || self.lent.contains(&v) || a[i + 1..].iter().any(|y| matches!(**y, Var(u) if u == v))) as u32
                }
                Val(v) => self.constant(v),
                _ => panic!("not an atom"),
            })
            .collect()
    }
    fn list(&mut self, a: &[R], live: &S) -> u32 {
        let o = self.operands(a, live);
        self.ops.extend(o);
        (self.ops.len() - a.len()) as u32
    }
    fn end(&mut self, d: &mut Dest, s: u32) {
        match d {
            Dest::Ret => {
                self.emit(Op::Ret, 0, 0, 0, s << 2, 0, 0);
            }
            Dest::To(_, p) => {
                let j = self.emit(Op::Jump, 0, 0, 0, 0, 0, 0);
                p.push(j)
            }
        }
    }
    fn keep(&mut self, xs: &[u32], b: &R) -> (u32, Vec<u32>) {
        // a function of the free variables and xs
        let cap: Vec<u32> = self.fv(&rc(Lam(xs.to_vec(), b.clone()))).into_iter().collect();
        (self.fun(cap.len() + xs.len(), Src::Placed([&cap[..], xs].concat(), b.clone()), self.name.clone()), cap)
    }
    /// Which parameters of local recursive functions are only lent: those that are read and passed on, not stored.  A last call passes on
    /// only what is lent to the caller itself, and no other frame calls the functions.
    fn lend(&mut self, fs: &Funs, cap: &[u32]) -> Vec<Vec<bool>> {
        struct W<'a> {
            g: &'a mut Gen,
            fs: &'a Funs,
            cap: &'a [u32],
            ok: Vec<Vec<bool>>,
            me: (usize, Vec<u32>),
            lent: S,
            read: Vec<(u32, u32)>,
            made: S,
            all: bool,
        }
        impl W<'_> {
            fn owned(&mut self, a: &[R]) {
                for x in a {
                    if let Some(p) = self.me.1.iter().position(|&y| matches!(**x, Var(v) if v == y)) {
                        self.ok[self.me.0][p] = false;
                    }
                }
            }
            fn go(&mut self, t: &R, tail: bool) {
                match &**t {
                    Let(x, r, b) => {
                        match &**r {
                            Proj(_, _, s) if matches!(**s, Var(v) if self.lent.contains(&v)) => drop(self.lent.insert(*x)),
                            Lam(xs, c) if self.g.free.joins(b, *x, xs.len()) => self.go(c, tail),
                            _ => self.go(r, false),
                        }
                        self.go(b, tail)
                    }
                    Case(i, s, alts) => {
                        if let (Var(v), Kind::Plain) = (&**s, self.g.s.tm.ind(*i).kind) {
                            self.read.push((*v, *i));
                            if self.lent.contains(v) {
                                self.lent.extend(alts.iter().flat_map(|a| &a.0));
                            }
                        }
                        alts.iter().for_each(|a| self.go(&a.1, tail))
                    }
                    App(f, a) => match self.fs.iter().position(|g| matches!(**f, Var(v) if v == g.0)) {
                        Some(g) => {
                            for (j, x) in [a.clone(), vars(self.cap)].concat().iter().enumerate() {
                                self.ok[g][j] &= !tail || !matches!(**x, Var(v) if !self.lent.contains(&v));
                                if !self.ok[g][j] {
                                    self.owned(&[x.clone()]);
                                }
                            }
                        }
                        None => {
                            self.all &= !(tail && matches!(**f, Var(v) if self.g.lifted.contains_key(&v)));
                            self.owned(a)
                        }
                    },
                    Rec(gs, b) => {
                        self.all &= !gs.iter().any(|g| self.fs.iter().any(|f| mentions(&g.2, f.0)));
                        self.go(b, tail)
                    }
                    Lam(..) | Prim(DELAY, _) => self.all &= !self.fs.iter().any(|f| mentions(t, f.0)),
                    Prim(p, a) => a.iter().enumerate().filter(|x| prim::takes(*p, x.0)).for_each(|x| self.owned(&[x.1.clone()])),
                    Ctor(i, _, a) => {
                        self.made.insert(*i);
                        self.owned(a)
                    }
                    Call(_, a) => self.owned(a),
                    Var(_) => self.owned(&[t.clone()]),
                    _ => {}
                }
            }
        }
        let ok = fs.iter().map(|f| vec![true; f.1.len() + cap.len()]).collect();
        let mut w = W { g: self, fs, cap, ok, me: (0, vec![]), lent: S::new(), read: vec![], made: S::new(), all: true };
        loop {
            let old = w.ok.clone();
            for (i, f) in fs.iter().enumerate() {
                w.me = (i, [&f.1, cap].concat());
                (w.lent, w.read, w.made) = (w.me.1.iter().zip(&w.ok[i]).filter(|p| *p.1).map(|p| *p.0).collect(), vec![], S::new());
                w.go(&f.2, true);
                let again: Vec<u32> = w.read.iter().filter(|r| w.made.contains(&r.1)).map(|r| r.0).collect();
                w.owned(&vars(&again)); // its cell may be used again
            }
            if !w.all {
                return vec![vec![]; fs.len()];
            }
            if w.ok == old {
                return w.ok;
            }
        }
    }
    fn gen(&mut self, t: &R, d: &mut Dest, live: &S) {
        let top = self.top;
        let with = |a: &S, b: &S| -> S { a.union(b).copied().collect() };
        match &**t {
            Let(..) | Rec(..) => {
                let mut t = t.clone();
                loop {
                    match &*t.clone() {
                        Let(x, r, b) => {
                            let have = with(&self.fv(&t), live);
                            if let Lam(xs, c) = &**r {
                                if self.free.joins(b, *x, xs.len()) {
                                    let fv = self.fv(r);
                                    let ps: Vec<u32> = xs
                                        .iter()
                                        .map(|&y| {
                                            let s = self.slot();
                                            self.slots.insert(y, s);
                                            s
                                        })
                                        .collect();
                                    self.joins.insert(*x, (ps, fv.clone(), vec![]));
                                    let need = with(&self.fv(b), live);
                                    self.drops(&have, &need);
                                    self.gen(b, d, live);
                                    let here = self.code.len() as u32;
                                    for j in self.joins.remove(x).unwrap().2 {
                                        self.code[j].a = here;
                                    }
                                    let need = with(&self.fv(c), live);
                                    self.drops(&with(&with(&fv, live), &xs.iter().copied().collect()), &need);
                                    t = c.clone();
                                    continue;
                                }
                                if self.free.called(b, *x, xs.len(), false) {
                                    let cap: Vec<u32> = self.fv(r).into_iter().collect();
                                    let f = self.fun(cap.len() + xs.len(), Src::Placed([xs, &cap[..]].concat(), c.clone()), self.name.clone());
                                    self.lifted.insert(*x, (f, Rc::new(cap)));
                                    let need = with(&self.fv(b), live);
                                    self.drops(&have, &need);
                                    t = b.clone();
                                    continue;
                                }
                            }
                            let mut after = with(&self.fv(b), live);
                            let used = after.remove(x);
                            let s = self.slot();
                            if let Proj(_, j, o) = &**r {
                                if matches!(**o, Var(v) if self.lent.contains(&v)) {
                                    let o = self.operands(&[o.clone()], live)[0];
                                    self.emit(Op::Look, 0, *j as usize, s, o, 0, 0);
                                    self.slots.insert(*x, s);
                                    self.lent.insert(*x);
                                    t = b.clone();
                                    continue;
                                }
                            }
                            let mut to = Dest::To(s, vec![]);
                            self.gen(r, &mut to, &after);
                            self.lent.remove(x);
                            self.slots.insert(*x, s);
                            let Dest::To(_, mut p) = to else { panic!() };
                            if p.last() == Some(&(self.code.len() - 1)) {
                                p.pop();
                                self.code.pop();
                            }
                            for j in p {
                                self.code[j].a = self.code.len() as u32;
                            }
                            if !used {
                                self.emit(Op::Drop, 0, 0, 0, s, 0, 0);
                            }
                            t = b.clone()
                        }
                        Rec(fs, b) => {
                            let have = with(&self.fv(&t), live);
                            let none = self.s.tm.none();
                            let cap: Rc<Vec<u32>> = Rc::new(self.fv(&rc(Rec(fs.clone(), none))).into_iter().collect());
                            for ((v, xs, c), lent) in fs.iter().zip(self.lend(fs, &cap)) {
                                let f = self.fun(cap.len() + xs.len(), Src::Placed([xs, &cap[..]].concat(), c.clone()), self.name.clone());
                                self.funs[f as usize].lent = lent;
                                self.lifted.insert(*v, (f, cap.clone()));
                            }
                            let need = with(&self.fv(b), live);
                            self.drops(&have, &need);
                            t = b.clone()
                        }
                        _ => {
                            self.gen(&t, d, live);
                            break;
                        }
                    }
                }
            }
            Case(i, s, alts) => {
                let have = with(&self.fv(t), live);
                let kind = self.s.tm.ind(*i).kind;
                let table = self.ops.len();
                self.ops.extend(vec![0; alts.len() + 1]);
                let (bad, z) = match &**s {
                    Prim(p, a) => {
                        assert!(kind == Kind::Plain && alts.len() == 2);
                        let (o, z) = (self.operands(a, &have), self.slot());
                        let op = match *p {
                            prim::BEQ | prim::IEQ => Op::IfEq,
                            prim::BLE | prim::ILE => Op::IfLe,
                            _ => Op::IfLt,
                        };
                        self.emit(op, *p, 0, z, o[0], o[1], table as u32);
                        (z << 2, 0)
                    }
                    Var(v) => {
                        let z = self.slots[v];
                        self.emit(
                            match kind {
                                Kind::Nat => Op::IfZero,
                                Kind::Int => Op::IfNeg,
                                _ => Op::Switch,
                            },
                            0,
                            alts.len(),
                            0,
                            z,
                            0,
                            table as u32,
                        );
                        (z << 2 | 1, z)
                    }
                    _ => panic!(),
                };
                for (k, (xs, b)) in alts.iter().enumerate() {
                    self.ops[table + k] = self.code.len() as u32;
                    let (mut need, top) = (with(&self.fv(b), live), self.top);
                    if let (Kind::Plain, Var(v), 1..=32) = (kind, &**s, xs.len()) {
                        if !need.contains(v) && !self.lent.contains(v) {
                            // the last use of the subject: its fields are moved if it is not shared
                            let (first, mut mask) = (self.top, 0);
                            for (j, x) in xs.iter().enumerate() {
                                if need.remove(x) {
                                    let y = self.slot();
                                    self.slots.insert(*x, y);
                                    mask |= 1 << j;
                                }
                            }
                            self.emit(Op::Unpack, 0, xs.len(), first, z, mask, 0);
                            need.insert(*v);
                            self.drops(&have, &need);
                            self.gen(b, d, live);
                            self.top = top;
                            continue;
                        }
                    }
                    for (j, x) in xs.iter().enumerate() {
                        if need.remove(x) {
                            let y = self.slot();
                            self.slots.insert(*x, y);
                            match (kind, k) {
                                (Kind::Nat, _) => {
                                    let one = self.constant(imm(1));
                                    self.emit(Op::Sub, prim::SUB, 0, y, z << 2 | 1, one, 0)
                                }
                                (Kind::Int, 0) => self.emit(Op::Mov, 0, 0, y, z << 2 | 1, 0, 0),
                                (Kind::Int, _) => {
                                    let m = self.constant(imm(-1));
                                    self.emit(Op::Prim2, prim::ISUB, 0, y, m, z << 2 | 1, 0)
                                }
                                _ if matches!(**s, Var(v) if self.lent.contains(&v)) => {
                                    self.lent.insert(*x);
                                    self.emit(Op::Look, 0, j, y, z << 2 | 1, 0, 0)
                                }
                                _ => self.emit(Op::Field, 0, j, y, z << 2 | 1, 0, 0),
                            };
                        }
                    }
                    self.drops(&have, &need);
                    self.gen(b, d, live);
                    self.top = top;
                }
                self.ops[table + alts.len()] = self.code.len() as u32; // the subject has no value
                match d {
                    Dest::Ret => {
                        self.emit(Op::Ret, 0, 0, 0, bad, 0, 0);
                    }
                    Dest::To(y, _) => {
                        let y = *y;
                        self.emit(Op::Mov, 0, 0, y, bad, 0, 0);
                        self.end(d, y)
                    }
                }
            }
            App(f, a) if matches!(**f, Var(v) if self.joins.contains_key(&v)) => {
                let Var(v) = **f else { panic!() };
                let (ps, fv) = (self.joins[&v].0.clone(), with(&self.joins[&v].1, live));
                let o = self.operands(a, &fv);
                for (p, o) in ps.into_iter().zip(o) {
                    self.emit(Op::Mov, 0, 0, p, o, 0, 0);
                }
                let j = self.emit(Op::Jump, 0, 0, 0, 0, 0, 0);
                self.joins.get_mut(&v).unwrap().2.push(j)
            }
            Var(_) | Val(_) if matches!(d, Dest::Ret) => {
                let o = self.operands(&[t.clone()], live)[0];
                self.emit(Op::Ret, 0, 0, 0, o, 0, 0);
            }
            _ => {
                let tail = matches!(d, Dest::Ret);
                let y = if let Dest::To(y, _) = d { *y } else { self.slot() };
                let call = match &**t {
                    Call(f, a) if !a.is_empty() => Some((*f, a.clone())),
                    App(f, a) => {
                        if let Some(l) = if let Var(v) = **f { self.lifted.get(&v) } else { None } {
                            Some((l.0, [a.clone(), vars(&l.1)].concat()))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some((f, a)) = call {
                    assert!(a.len() == self.funs[f as usize].arity);
                    let lent = self.funs[f as usize].lent.clone(); // what we own and lend is kept over the call
                    let kept: S = a
                        .iter()
                        .zip(&lent)
                        .filter_map(|(x, &l)| if let (Var(v), true) = (&**x, l) { Some(*v) } else { None })
                        .filter(|v| !self.lent.contains(v))
                        .collect();
                    let mut o = self.operands(&a, &with(live, &kept));
                    for (o, _) in o.iter_mut().zip(&lent).filter(|p| *p.1) {
                        *o &= !1;
                    }
                    let (tail, l) = (tail && kept.is_empty(), self.ops.len() as u32);
                    if tail && f == self.now {
                        let moves: Vec<u32> = o.iter().enumerate().filter(|p| *p.1 != (p.0 as u32) << 2).flat_map(|p| [p.0 as u32, *p.1]).collect();
                        self.emit(Op::Again, 0, moves.len() / 2, 0, 0, l, 0);
                        self.ops.extend(moves);
                    } else {
                        self.ops.extend(o);
                        self.emit(if tail { Op::Tail } else { Op::Call }, 0, a.len(), y, f, l, self.top);
                    }
                    if !tail {
                        self.drops(&kept, live);
                        self.end(d, y)
                    }
                    self.top = top;
                    return;
                }
                match &**t {
                    Var(_) | Val(_) => {
                        let o = self.operands(&[t.clone()], live)[0];
                        self.emit(Op::Mov, 0, 0, y, o, 0, 0);
                    }
                    App(f, a) => {
                        let l = self.list(&[a.clone(), vec![f.clone()]].concat(), live);
                        self.emit(if tail { Op::TailApply } else { Op::Apply }, 0, a.len(), y, 0, l, self.top);
                    }
                    Call(f, _) => {
                        self.emit(Op::Once, 0, 0, y, *f, 0, self.top);
                    }
                    Lam(xs, b) => {
                        let (f, cap) = self.keep(xs, b);
                        let l = self.list(&vars(&cap), live);
                        self.emit(Op::Close, 0, cap.len(), y, f, l, 0);
                    }
                    Prim(DELAY, a) => {
                        let (f, cap) = self.keep(&[], &a[0]);
                        let l = self.list(&vars(&cap), live);
                        self.emit(Op::Delay, 0, cap.len(), y, f, l, 0);
                    }
                    Prim(FORCE, a) => {
                        let o = self.operands(a, live);
                        self.emit(Op::Force, 0, 0, y, o[0], 0, self.top);
                    }
                    Prim(p, a) => {
                        let mut o = self.operands(a, live);
                        let n = o.len();
                        while o.len() < 3 {
                            o.push(2);
                        }
                        let mode = (0..n).fold(0, |m, i| m | (prim::takes(*p, i) as usize) << i);
                        self.emit(
                            match *p {
                                prim::ADD | prim::IADD => Op::Add,
                                prim::SUB => Op::Sub,
                                prim::GET => Op::Get,
                                _ if *p <= prim::LOW => Op::Prim2,
                                _ => Op::Prim,
                            },
                            *p,
                            mode,
                            y,
                            o[0],
                            o[1],
                            o[2],
                        );
                    }
                    Proj(_, j, s) => {
                        let o = self.operands(&[s.clone()], live);
                        self.emit(Op::Field, 0, *j as usize, y, o[0], 0, 0);
                    }
                    Ctor(i, k, a) => match (self.s.tm.ind(*i).kind, k) {
                        (Kind::Nat, _) => {
                            let (o, one) = (self.operands(a, live), self.constant(imm(1)));
                            self.emit(Op::Add, prim::ADD, 0, y, o[0], one, 0);
                        }
                        (Kind::Int, 0) => {
                            let o = self.operands(a, live);
                            self.emit(Op::Mov, 0, 0, y, o[0], 0, 0);
                        }
                        (Kind::Int, _) => {
                            let (o, m) = (self.operands(a, live), self.constant(imm(-1)));
                            self.emit(Op::Prim2, prim::ISUB, 0, y, m, o[0], 0);
                        }
                        _ => {
                            assert!(a.len() < 256 && *k < 1 << 16);
                            let l = self.list(a, live);
                            self.emit(Op::Make, 0, a.len(), y, *k, l, 0);
                        }
                    },
                    _ => panic!(),
                }
                self.end(d, y)
            }
        }
        self.top = top;
    }
}
