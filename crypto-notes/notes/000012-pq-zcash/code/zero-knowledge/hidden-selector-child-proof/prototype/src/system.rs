//! Setup of the circuits: single cells, families in pieces, the small registry of the certificate, and merges of cells.
use crate::{approval::*, cell::*, merge::*, registry::*};
use base::*;
use prover::{circuit::*, field::F, prove::*, verify::*};
use std::sync::Arc;

/// The shape of that name in shapes.txt. The variable SHAPES can name another file.
pub fn shape(name: &str) -> Shape {
    let text = std::env::var("SHAPES").map_or(include_str!("../shapes.txt").into(), |f| std::fs::read_to_string(f).unwrap());
    let l = text.lines().find(|l| l.split(' ').next() == Some(name)).expect(name);
    Shape::parse(l.split(' ').nth(1).unwrap())
}

/// The approval circuit, the wrap and their registry.
pub struct Small {
    pub schemes: Schemes,
    pub approval: Circuit,
    pub reg: Registry,
    pub dims: Dims,
    pub counts: [Count; 2],
}
impl Small {
    pub fn new(schemes: Schemes, approval: &Shape, wrap: &Shape) -> Small {
        let mut c = Cx::new(Mode::Setup, approval);
        circuit(&mut c, schemes, &Approvals::default());
        failed();
        let (n, ci) = (c.n.clone(), c.finish().1.unwrap());
        let (mut reg, dims) = (Registry::new(), Dims { ng: approval.ng(), nb: approval.nb, ib: 2 });
        reg.store(APPROVAL, &ci);
        let child = Child::Listed { circuit: ci.clone(), index: vec![APPROVAL], gate: None };
        let m = reg.add(Node { id: WRAP, arity: 1, child, dims }, wrap);
        assert!(wrap.nb <= dims.nb); // (D6): the wrap's matrices lie in the subcube
        reg.seal();
        Small { schemes, approval: ci, reg, dims, counts: [n, m] }
    }
    pub fn polynomial(&self) -> Subcube {
        Subcube { table: self.reg.table.clone(), dims: self.dims, key: self.reg.key }
    }
    pub fn prove(&self, w: &Approvals) -> Option<Proof> {
        let mut c = Cx::new(Mode::Witness, &self.approval.sh);
        circuit(&mut c, self.schemes, w);
        failed();
        Some(Proof { words: prove(&self.approval, &self.approval.vk, c.finish().0, &Z, false)?, stmt: w.statement(), ..Default::default() })
    }
    /// Runs the checks of the member with a child outside the circuit, decides the output claim, and keeps the messages.
    pub fn check(&self, a: &Dg, wrap: Proof) -> Option<Certificate> {
        let (mut c, mut ms) = (Cx::native(), Messages { table: Some(&self.reg.table), ..Default::default() });
        let a = c.cd(a);
        let out: Vec<u64> = check_wrap(&mut c, &self.reg, &a, &wrap, &mut ms).iter().map(|x| x.v()).collect();
        let p = elems(&out);
        need("cert.check", c.ok && self.reg.table.eval(self.dims, &p) == p[self.dims.vars()]).then(|| Certificate { wrap, messages: ms.words, out })
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Member {
    /// the verifiers of the two actions, and the number of checks in each action
    Inline([Schemes; 2], usize),
    Child,
}
use Schemes::*;

/// A single circuit or a family.
pub struct Cell {
    pub members: Vec<Member>,
    pub circuit: Circuit,
    pub counts: Vec<Count>,
    pub small: Option<Arc<Small>>,
    /// blocks outside the repeated part, if the signature checks share one matrix
    pub shared: Option<usize>,
    pub target: Dg,
    middle: Mark,
    /// the pair (0, P(0))
    empty: Vec<u64>,
}
/// The rows of a circuit from mark lo up to mark hi, with the others left empty.
fn rows(ci: &Circuit, lo: &Mark, hi: Option<&Mark>) -> Circuit {
    let mut p = Circuit::empty(&ci.sh);
    for s in 0..NS {
        let at = |m: &Mark| if s < 3 { m.mul } else if s == 3 { m.lin } else { m.dot };
        let family = (S_SEL..=S_Q).contains(&s);
        let keep = |r: usize| if family { *lo == Mark::default() } else { at(lo) <= r && hi.map_or(true, |h| r < at(h)) };
        for r in 0..ci.top[s].ptr.len().min(hi.filter(|_| !family).map_or(!0, at)) {
            if keep(r) {
                p.top[s].ent.extend(ci.top[s].row(r));
            }
            let n = p.top[s].ent.len() as u32;
            p.top[s].ptr.push(n);
        }
    }
    p
}

impl Cell {
    /// One circuit with n checks in each action.
    pub fn single(sh: &Shape, s: Schemes, n: usize, shared: Option<usize>, target: Dg) -> Cell {
        Cell::new(sh, vec![Member::Inline([s; 2], n)], None, shared, target)
    }
    /// The four members of Section H.
    pub fn two_schemes(sh: &Shape, target: Dg) -> Cell {
        Cell::new(sh, (0..4).map(|c| Member::Inline([One(c & 1), One(c >> 1)], 1)).collect(), None, None, target)
    }
    /// The two members of Section I, or, if the approval circuit holds both verifiers, eight members of which the last four are the one with a child.
    pub fn with_child(sh: &Shape, small: Arc<Small>, target: Dg) -> Cell {
        assert!(small.reg.table.at.iter().flatten().all(|c| c.sh.sid() != sh.sid()), "shape field clash"); // the child's calls lie outside the cell's own domain
        let m = match small.schemes {
            One(k) => vec![Member::Inline([One(k); 2], 1), Member::Child],
            Both => (0..8).map(|c| if c < 4 { Member::Inline([One(c & 1), One(c >> 1)], 1) } else { Member::Child }).collect(),
        };
        Cell::new(sh, m, Some(small), None, target)
    }
    /// Runs member number k. Returns the positions of the gate's words, the marks after the common rules and after action 0, and the state handed on.
    pub fn run(&self, c: &mut Cx, k: usize, w: &Wit) -> (Vec<u32>, [Mark; 2], Link) {
        let l = self.members.len().trailing_zeros();
        if l > 0 {
            c.selector(&hint("selector", &(0..l).map(|j| k as u64 >> j & 1).collect::<Vec<_>>()));
        }
        if let (Some(tb), Member::Inline(_, n), true) = (self.shared, self.members[k], c.mode != Mode::Native) {
            c.parallel(tb, 2 * n);
        }
        let pair = if w.cert.out.is_empty() { &self.empty } else { &w.cert.out };
        let gate: Vec<Kv> = pair.iter().chain(&vec![0; pair.len()]).map(|v| c.word(*v)).collect();
        let (ports, link) = common(c, w, &self.target);
        let mut marks = [c.mark(); 2];
        match self.members[k] {
            Member::Inline(s, n) => {
                inline(c, s[0], n, 0, &ports[0], &w.a[0]);
                marks[1] = c.mark();
                if self.middle != Mark::default() {
                    c.skip_to(&self.middle);
                }
                inline(c, s[1], n, n, &ports[1], &w.a[1]);
            }
            Member::Child => {
                let s = self.small.as_ref().unwrap();
                child(c, s.schemes, &s.reg, &ports, &gate[..pair.len()], w)
            }
        }
        (gate.iter().filter_map(|x| Some(x.f().lc().first()?.0)).collect(), marks, link)
    }
    fn new(sh: &Shape, members: Vec<Member>, small: Option<Arc<Small>>, shared: Option<usize>, target: Dg) -> Cell {
        let poly = small.as_ref().map(|s| s.polynomial());
        let empty = poly.as_ref().map_or(vec![], |p| [vec![0; 3 * p.vars()], p.eval(&vec![F::ZERO; p.vars()]).0.to_vec()].concat());
        let mut f = Cell { members, circuit: Circuit::empty(sh), counts: vec![], small, shared, target, middle: Mark::default(), empty };
        let setup = |f: &Cell, k: usize| {
            let mut c = Cx::new(Mode::Setup, sh);
            let r = f.run(&mut c, k, &Wit::default());
            failed();
            (r.0, r.1, c.n.clone(), c.finish().1.unwrap())
        };
        let n = f.members.len();
        if n == 1 {
            let r = setup(&f, 0);
            (f.counts, f.circuit) = (vec![r.2], r.3);
            return f;
        }
        if n >= 4 {
            // the check of action 1 starts at the same place, whichever verifier action 0 has
            let [a, b] = [0, 1].map(|k| setup(&f, k).1[1]);
            let aux2 = if (a.aux2.0, b.aux2.1) <= (b.aux2.0, a.aux2.1) { a.aux2 } else { b.aux2 };
            f.middle = Mark { next: a.next.max(b.next), aux: a.aux.max(b.aux), aux2, alu: a.alu.max(b.alu), mul: a.mul.max(b.mul), dot: a.dot.max(b.dot), lin: a.lin.max(b.lin) };
        }
        let r: Vec<_> = (0..n).map(|k| setup(&f, k)).collect();
        let (com, mid) = (r[0].1[0], f.middle);
        let with = |p: &dyn Fn(usize) -> bool| (0..n).filter(|k| p(*k)).map(|k| 1u16 << k).sum::<u16>() as u8;
        let mut parts = vec![(rows(&r[0].3, &Mark::default(), Some(&com)), with(&|_| true))];
        if n == 2 {
            parts.push((rows(&r[0].3, &com, None), 1));
        } else {
            for b in 0..2 {
                parts.push((rows(&r[b].3, &com, Some(&mid)), with(&|k| k < 4 && k & 1 == b)));
                parts.push((rows(&r[2 * b].3, &mid, None), with(&|k| k < 4 && k >> 1 == b)));
            }
        }
        if f.small.is_some() {
            parts.push((rows(&r[n - 1].3, &com, None), with(&|k| f.members[k] == Member::Child)));
        }
        let (pos, (part, mask)) = (r[0].0.clone(), parts.into_iter().unzip());
        f.counts = r.iter().map(|x| x.2.clone()).collect();
        f.circuit = Circuit::family(r.into_iter().map(|x| x.3).collect()).with_pieces(part, mask);
        if let Some(p) = poly {
            let (k, e): (usize, Vec<[u32; 3]>) = (p.vars(), pos.chunks(3).map(|x| x.try_into().unwrap()).collect());
            f.circuit = f.circuit.with_gate(Gate { r: e[..k].to_vec(), y: e[k], p: e[k + 1..2 * k + 1].to_vec(), u: e[2 * k + 1], poly: Arc::new(p) });
        }
        f
    }
    /// Evaluates the constraints of member k without proving. Err names those that fail.
    pub fn check(&self, k: usize, w: &Wit) -> Result<(), Vec<&'static str>> {
        failed();
        let mut c = Cx::native();
        self.run(&mut c, k, w);
        let f = failed();
        if c.ok { Ok(()) } else { Err(f) }
    }
    pub fn table(&self, k: usize, w: &Wit) -> prover::circuit::Witness {
        let mut c = Cx::new(Mode::Witness, &self.circuit.sh);
        self.run(&mut c, k, w);
        failed();
        c.finish().0
    }
    fn proof(x: [u64; 8], words: Vec<u64>) -> Proof {
        Proof { words, stmt: x[1..5].try_into().unwrap(), ..Default::default() }
    }
    /// With seeded randomness.
    pub fn prove(&self, k: usize, w: &Wit, seed: &Dg) -> Option<Proof> {
        let t = self.table(k, w);
        Some(Cell::proof(t.x, prove(&self.circuit, &self.circuit.vk, t, seed, false)?))
    }
    /// With a tape of true randomness.
    pub fn prove_tape(&self, k: usize, w: &Wit) -> Option<Proof> {
        let (t, n) = (self.table(k, w), tape_len(&self.circuit.sh) + self.empty.len().saturating_sub(3));
        Some(Cell::proof(t.x, prove_tape(&self.circuit, &self.circuit.vk, t, &Z, prover::hash::true_words(n))?))
    }
    /// A cheating prover: no check of the witness or of the proof.
    pub fn force(&self, ci: &Circuit, k: usize, w: &Wit) -> Proof {
        let f = |i| {
            let t = self.table(k, w);
            Some(Cell::proof(t.x, prove_dbg(ci, &ci.vk, t, &[i; 4], false, &mut Dbg::default())?))
        };
        (0..9).find_map(f).unwrap()
    }
    pub fn verify(&self, p: &Proof) -> (bool, Count) {
        verify(&self.circuit, &[1, p.stmt[0], p.stmt[1], p.stmt[2], p.stmt[3], 0, 0, 0], &p.words)
    }
    /// A registry with the small registry at indices 1 and 2, the cell's pieces from index 4 on, and a merge of arity k after them.
    pub fn merges(&self, k: usize, sh: &Shape) -> (Registry, usize, Count) {
        let mut r = Registry::new();
        if let Some(s) = &self.small {
            (1..3).for_each(|i| r.store(i, s.reg.table.at[i].as_ref().unwrap()));
        }
        let ci = &self.circuit;
        let parts = if ci.alt.is_empty() { std::slice::from_ref(ci) } else { ci.pieces() };
        let first = if self.small.is_some() { 4 } else { 1 };
        let index: Vec<usize> = (first..first + parts.len()).collect();
        parts.iter().zip(&index).for_each(|(p, i)| r.store(*i, p));
        let id = first + parts.len();
        let nb = r.table.at.iter().flatten().map(|c| c.sh.nb).max().unwrap().max(sh.nb);
        let dims = Dims { ng: (nb + 2).max(14), nb, ib: (id + 1).next_power_of_two().trailing_zeros() as usize };
        let n = r.add(Node { id, arity: k, child: Child::Listed { circuit: ci.clone(), index, gate: self.small.as_ref().map(|s| s.dims) }, dims }, sh);
        r.seal();
        (r, id, n)
    }
}
