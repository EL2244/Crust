//! Polynomial expressions in the cells of a row and the next, compiled to straight-line programs.
use crate::field::*;
use std::cell::RefCell;
use std::ops::*;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Node {
    Main(usize),
    Next(usize),
    Pub(usize),
    Sel(usize),
    Inst(usize),
    Const(F),
    Add(Ex, Ex),
    Sub(Ex, Ex),
    Mul(Ex, Ex),
    Scale(Ex, F),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub struct Ex(u32);
thread_local! { static NODES: RefCell<Vec<Node>> = RefCell::new(vec![]); }
impl Ex {
    pub fn new(n: Node) -> Ex {
        NODES.with_borrow_mut(|v| {
            v.push(n);
            Ex(v.len() as u32 - 1)
        })
    }
    pub fn node(self) -> Node {
        NODES.with_borrow(|v| v[self.0 as usize])
    }
    pub fn constant(self) -> Option<F> {
        if let Node::Const(c) = self.node() { Some(c) } else { None }
    }
}
pub fn main(c: usize) -> Ex {
    Ex::new(Node::Main(c))
}
pub fn next(c: usize) -> Ex {
    Ex::new(Node::Next(c))
}
pub fn public(c: usize) -> Ex {
    Ex::new(Node::Pub(c))
}
pub fn selector(c: usize) -> Ex {
    Ex::new(Node::Sel(c))
}
pub fn instance(c: usize) -> Ex {
    Ex::new(Node::Inst(c))
}
pub fn int(x: i64) -> Ex {
    Ex::lift(F::int(x))
}
impl Add for Ex {
    type Output = Ex;
    fn add(self, o: Ex) -> Ex {
        match (self.constant(), o.constant()) {
            (Some(a), Some(b)) => Ex::lift(a + b),
            (Some(F::ZERO), _) => o,
            (_, Some(F::ZERO)) => self,
            _ => Ex::new(Node::Add(self, o)),
        }
    }
}
impl Sub for Ex {
    type Output = Ex;
    fn sub(self, o: Ex) -> Ex {
        match (self.constant(), o.constant()) {
            (Some(a), Some(b)) => Ex::lift(a - b),
            (_, Some(F::ZERO)) => self,
            _ => Ex::new(Node::Sub(self, o)),
        }
    }
}
impl Mul for Ex {
    type Output = Ex;
    fn mul(self, o: Ex) -> Ex {
        match (self.constant(), o.constant()) {
            (Some(a), _) => o.scale(a),
            (_, Some(b)) => self.scale(b),
            _ => Ex::new(Node::Mul(self, o)),
        }
    }
}
impl Neg for Ex {
    type Output = Ex;
    fn neg(self) -> Ex {
        self.scale(-F::ONE)
    }
}
impl Ring for Ex {
    fn lift(x: F) -> Ex {
        Ex::new(Node::Const(x))
    }
    fn scale(self, x: F) -> Ex {
        match self.constant() {
            Some(a) => Ex::lift(a * x),
            None if x == F::ONE => self,
            None if x == F::ZERO => Ex::lift(x),
            None => Ex::new(Node::Scale(self, x)),
        }
    }
}
/// The nodes under the given expressions, children first.
fn under(roots: &[Ex]) -> Vec<Ex> {
    let mut seen = std::collections::BTreeSet::new();
    let mut todo = roots.to_vec();
    while let Some(e) = todo.pop() {
        if seen.insert(e) {
            match e.node() {
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => todo.extend([a, b]),
                Node::Scale(a, _) => todo.push(a),
                _ => {}
            }
        }
    }
    seen.into_iter().collect()
}
/// The columns, selectors and public values that the expressions mention.
pub fn leaves(roots: &[Ex]) -> Vec<Node> {
    under(roots)
        .into_iter()
        .map(|e| e.node())
        .filter(|n| matches!(n, Node::Main(_) | Node::Next(_) | Node::Pub(_) | Node::Sel(_) | Node::Inst(_)))
        .collect()
}
pub fn reads(roots: &[Ex], c: usize) -> bool {
    leaves(roots).iter().any(|&n| n == Node::Main(c) || n == Node::Next(c))
}
/// A bound on the degree, given the degrees of the leaves.
pub fn degree(e: Ex, leaf: &dyn Fn(Node) -> usize) -> usize {
    let mut d = std::collections::BTreeMap::new();
    for x in under(&[e]) {
        let v = match x.node() {
            Node::Add(a, b) | Node::Sub(a, b) => usize::max(d[&a], d[&b]),
            Node::Mul(a, b) => d[&a] + d[&b],
            Node::Scale(a, _) => d[&a],
            Node::Const(_) | Node::Inst(_) => 0,
            n => leaf(n),
        };
        d.insert(x, v);
    }
    d[&e]
}
pub struct Row<'a, T> {
    pub main: &'a [T],
    pub next: &'a [T],
    pub public: &'a [T],
    pub sel: &'a [T],
    pub inst: &'a [F],
}
pub struct Program {
    steps: Vec<(Node, usize, usize, usize)>,
    outs: Vec<usize>,
    regs: usize,
}
impl Program {
    /// Registers are reused once their values are dead, so that the program runs in the cache.
    pub fn new(roots: &[Ex]) -> Program {
        let order = under(roots);
        let args = |n: Node| match n {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => vec![a, b],
            Node::Scale(a, _) => vec![a],
            _ => vec![],
        };
        let mut last = std::collections::BTreeMap::new();
        for &e in &order {
            for a in args(e.node()) {
                last.insert(a, e);
            }
        }
        for r in roots {
            last.remove(r);
        }
        let (mut reg, mut free, mut regs, mut steps) = (std::collections::BTreeMap::new(), vec![], 0, vec![]);
        for &e in &order {
            let mut a = args(e.node());
            let (x, y) = (a.first().map_or(0, |k| reg[k]), a.get(1).map_or(0, |k| reg[k]));
            a.dedup();
            for k in a {
                if last.get(&k) == Some(&e) {
                    free.push(reg[&k])
                }
            }
            let r = free.pop().unwrap_or_else(|| {
                regs += 1;
                regs - 1
            });
            reg.insert(e, r);
            steps.push((e.node(), r, x, y))
        }
        Program { steps, outs: roots.iter().map(|r| reg[r]).collect(), regs }
    }
    pub fn run<T: Ring>(&self, row: &Row<T>, r: &mut Vec<T>, out: &mut Vec<T>) {
        r.resize(self.regs, T::zero());
        for &(n, o, a, b) in &self.steps {
            r[o] = match n {
                Node::Main(c) => row.main[c],
                Node::Next(c) => row.next[c],
                Node::Pub(c) => row.public[c],
                Node::Sel(c) => row.sel[c],
                Node::Inst(c) => T::lift(row.inst[c]),
                Node::Const(c) => T::lift(c),
                Node::Add(..) => r[a] + r[b],
                Node::Sub(..) => r[a] - r[b],
                Node::Mul(..) => r[a] * r[b],
                Node::Scale(_, c) => r[a].scale(c),
            }
        }
        out.clear();
        out.extend(self.outs.iter().map(|&o| r[o]))
    }
    pub fn eval<T: Ring>(&self, row: &Row<T>) -> Vec<T> {
        let mut out = vec![];
        self.run(row, &mut vec![], &mut out);
        out
    }
    /// Bytes that name the program.
    pub fn describe(&self) -> String {
        format!(
            "{:?}{:?}",
            self.steps
                .iter()
                .map(|s| (
                    match s.0 {
                        Node::Add(..) => Node::Sel(1 << 20),
                        Node::Sub(..) => Node::Sel(2 << 20),
                        Node::Mul(..) => Node::Sel(3 << 20),
                        Node::Scale(_, c) => Node::Scale(Ex(0), c),
                        n => n,
                    },
                    s.1,
                    s.2,
                    s.3
                ))
                .collect::<Vec<_>>(),
            self.outs
        )
    }
}
#[derive(Clone)]
pub struct Term {
    pub bus: usize,
    pub count: Ex,
    pub tuple: Vec<Ex>,
}
impl Term {
    pub fn all(&self) -> Vec<Ex> {
        let mut v = vec![self.count];
        v.extend(&self.tuple);
        v
    }
}
