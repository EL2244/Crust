//! Statement of one row-carry step, row types (the step circuit's checks), and switches for weakened variants.
use crate::{field::*, hash::*, pcs::*};
#[derive(Clone, Debug)]
pub struct Par {
    pub c0: Code,
    pub lm0: usize,
    pub c1: Code,
    pub g: u32,
    pub tail: Tail,
    pub weak: Weak,
}
/// All false = the protocol. Each switch removes one rule.
#[derive(Clone, Copy, Debug, Default)]
pub struct Weak {
    /// Diff by sent quotients; sent values not absorbed
    pub unabsorbed: bool,
    /// no row types
    pub untyped: bool,
    /// constants of the statement not absorbed
    pub unbound: bool,
    /// relation and fold checked at independent positions
    pub indep: bool,
    /// degree bound unchecked
    pub nodeg: bool,
    /// one-hint partition on rows that may hold duplicates
    pub dup: bool,
    /// export: z independent of d / of the tree root; slot type unchecked
    pub close_nod: bool,
    pub close_noc: bool,
    pub close_slot: bool,
}
impl Par {
    pub fn na(&self) -> usize {
        1 << (self.c0.lk - self.c1.lk)
    }
    pub fn k(&self) -> usize {
        1 << self.c1.lk
    }
    /// 2^18-element trace in 16 rows, k = 2^13, b0 = b1 - 2 (D0 inside D1), lam bits in all: lam - g from queries, g
    /// from grinding.
    pub fn real(b1: usize, lam: usize, g: u32) -> Par {
        let q = |b| queries((lam - g as usize) as f64, b);
        Par {
            c0: Code { lk: 14, b: b1 - 2, t: q(b1 - 2) },
            lm0: 4,
            c1: Code { lk: 13, b: b1, t: q(b1) },
            g,
            tail: Tail { lv: vec![(3, b1 + 2, q(b1 + 2)), (3, b1 + 4, q(b1 + 4))], g },
            weak: Weak::default(),
        }
    }
    pub fn toy(lk: usize, b: usize, t: usize) -> Par {
        Par {
            c0: Code { lk: lk + 1, b: b - 1, t: 2 * t },
            lm0: 2,
            c1: Code { lk, b, t },
            g: 0,
            tail: Tail { lv: vec![(1, b + 1, t)], g: 0 },
            weak: Weak::default(),
        }
    }
}
/// Row types. Fold is a block of g^0 or g^1, Set is SET, Aux is HINT, Half is a halved HINT row and Dead is DEAD.
/// Uniq(a, b) is a SET row without repeats, as a one-hint partition needs: it divides the polynomial of the imported
/// lists numbered a to b - 1, among which every element occurs once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Fold,
    Set,
    Uniq(u32, u32),
    Half,
    Aux,
    Dead,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Handle<F> {
    pub root: Dg,
    pub rho: Vec<F>,
    pub v: F,
    pub depth: u32,
    pub ty: Vec<Ty>,
}
/// (child, row of the child's matrix)
pub type Ref = (usize, usize);
/// Output indices count rows of Y.
#[derive(Clone, Debug)]
pub enum Rel<F> {
    Base(usize, Vec<F>, Option<u32>),
    Union(usize, Ref, Ref),
    Diff(usize, Ref, Ref),
    Insert(usize, Ref, Vec<F>),
    Copy(usize, Ref),
    Equal(Ref, Ref),
    Split(usize, usize, Ref),
    /// every root t of the row has Tr(a t) = side: one hint (row, halved row [P|P'], a, side) and two hints (row, I, J,
    /// a, side)
    Part1(usize, usize, F, bool),
    Part2(usize, usize, usize, F, bool),
}
#[derive(Clone, Debug)]
pub struct Stmt<F> {
    pub depth: u32,
    pub ch: Vec<Handle<F>>,
    pub ny: usize,
    pub rels: Vec<Rel<F>>,
    pub e: Vec<(Ref, F, F)>,
    pub ey: Vec<(usize, F, F)>,
}
impl<F: Fld> Stmt<F> {
    pub fn off(&self, p: &Par) -> usize {
        p.na() + !self.ch.is_empty() as usize
    }
    /// Types of all rows of the output matrix; Err if the wiring is not admissible.
    pub fn types(&self, p: &Par) -> Res<Vec<Ty>> {
        use {Rel::*, Ty::*};
        let (k, w) = (p.k() as u64, p.weak);
        need(self.ny < 120 && self.ch.len() < 16, "rows")?;
        let mut ty = vec![Dead; self.ny];
        need(self.ch.iter().map(|c| c.depth).max().unwrap_or(0).checked_add(1) == Some(self.depth), "depth")?;
        for c in &self.ch {
            need((p.na()..128).contains(&c.ty.len()) && c.rho.len() == p.c1.lk + lg(c.ty.len()), "acc shape")?;
        }
        let get = |r: &Ref| self.ch.get(r.0).and_then(|c| c.ty.get(r.1)).copied().ok_or("bad ref");
        let set = |t: Ty| {
            if matches!(t, Set | Uniq(..)) {
                Ok(t)
            } else if w.untyped {
                Ok(Set)
            } else {
                Err("type: not a set")
            }
        };
        let dg = |d: u64| need(w.nodeg || (d as f64) < alpha(p.c1.b) * (k << p.c1.b) as f64, "degree of relation");
        for r in &self.rels {
            let own = |i: &usize| ty.get(*i).copied().ok_or("bad row");
            let out = match r {
                Base(o, s, u) => {
                    need((s.len() as u64) < k, "size")?;
                    if u.is_some() {
                        need(*u != Some(u32::MAX) && s.windows(2).all(|x| x[0].to_w() < x[1].to_w()), "distinct")?;
                    }
                    vec![(o, u.map_or(Set, |i| Uniq(i, i + 1)))]
                }
                Union(o, l, r) => {
                    dg(2 * k - 2)?;
                    vec![(
                        o,
                        match (set(get(l)?)?, set(get(r)?)?) {
                            (Uniq(a, b), Uniq(c, d)) if b == c => Uniq(a, d),
                            _ => Set,
                        },
                    )]
                }
                Diff(o, l, r) => {
                    dg(2 * k - 2)?;
                    set(get(r)?)?;
                    vec![(o, set(get(l)?)?)]
                }
                Insert(o, l, s) => {
                    dg(k - 1 + s.len() as u64)?;
                    set(get(l)?)?;
                    vec![(o, Set)]
                }
                Copy(o, l) => vec![(o, set(get(l)?)?)],
                Equal(l, r) => {
                    set(get(l)?)?;
                    set(get(r)?)?;
                    vec![]
                }
                Split(a, b, l) => {
                    dg(2 * k - 2)?;
                    let t = set(get(l)?)?;
                    vec![(a, t), (b, t)]
                }
                Part1(s, h, a, _) => {
                    need(*a != F::ZERO, "a = 0")?;
                    need(matches!(set(own(s)?)?, Uniq(..)) || w.dup || w.untyped, "type: duplicates")?;
                    vec![(h, Half)]
                }
                Part2(s, u, h, a, _) => {
                    need(*a != F::ZERO, "a = 0")?;
                    set(own(s)?)?;
                    vec![(u, Aux), (h, Aux)]
                }
            };
            for (o, t) in out {
                need(ty.get(*o) == Some(&Dead), "row defined twice")?;
                ty[*o] = t;
            }
        }
        for e in &self.e {
            set(get(&e.0)?)?;
        }
        for e in &self.ey {
            set(ty.get(e.0).copied().ok_or("bad row")?)?;
        }
        Ok(vec![Fold; self.off(p)].into_iter().chain(ty).collect())
    }
    /// Shape and wiring form the circuit id (a constant of the verifier); data are absorbed.
    pub fn start(&self, p: &Par, pf: Vec<Dg>) -> Tr {
        use {Rel::*, Ty::*};
        let (mut d, mut f) = (vec![self.depth as u64], vec![]);
        let mut id = format!(
            "{:?}|{}|{:?}|{:?}",
            p,
            self.ny,
            self.e.iter().map(|e| e.0).collect::<Vec<_>>(),
            self.ey.iter().map(|e| e.0).collect::<Vec<_>>()
        );
        for c in &self.ch {
            d.push(c.depth as u64);
            id += "|";
            for t in &c.ty {
                match t {
                    Uniq(a, b) => {
                        id += "U";
                        d.push((*a as u64) << 32 | *b as u64)
                    }
                    _ => id += &format!("{:?}", t),
                }
            }
        }
        for r in &self.rels {
            id += &match r {
                Base(o, s, u) => {
                    f.extend(s);
                    d.extend(u.map(|x| x as u64));
                    format!("B{o},{},{}", s.len(), u.is_some())
                }
                Insert(o, l, s) => {
                    f.extend(s);
                    format!("I{o},{l:?},{}", s.len())
                }
                Part1(s, h, a, b) => {
                    f.push(*a);
                    format!("P{s},{h},{b}")
                }
                Part2(s, u, h, a, b) => {
                    f.push(*a);
                    format!("A{s},{u},{h},{b}")
                }
                r => format!("{r:?}"),
            }
        }
        for e in &self.e {
            f.extend([e.1, e.2]);
        }
        for e in &self.ey {
            f.extend([e.1, e.2]);
        }
        let mut t = Tr::new(unsafe { std::mem::transmute(*blake3::hash(id.as_bytes()).as_bytes()) }, pf);
        for c in d.chunks(4) {
            t.abs(std::array::from_fn(|i| c.get(i).copied().unwrap_or(0)));
        }
        for c in &self.ch {
            t.abs(c.root);
            t.absf(&c.rho);
            t.absf(&[c.v]);
        }
        if !p.weak.unbound {
            t.absf(&f);
        }
        t
    }
    pub fn bytes(&self) -> usize {
        64 + self.ch.iter().map(|c| 32 * (c.rho.len() + 3)).sum::<usize>()
            + 64 * (self.e.len() + self.ey.len())
            + self
                .rels
                .iter()
                .map(|r| {
                    16 + match r {
                        Rel::Base(_, s, _) | Rel::Insert(_, _, s) => 32 * s.len(),
                        Rel::Part1(..) | Rel::Part2(..) => 32,
                        _ => 0,
                    }
                })
                .sum::<usize>()
    }
}
