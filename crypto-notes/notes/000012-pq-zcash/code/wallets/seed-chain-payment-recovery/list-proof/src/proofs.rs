//! The registry of seven circuits, the prover and the reader's check.
use crate::circuit::*;
use crate::gadgets::*;
use crate::plan::Work;
use prover::cx::*;
use prover::field::kmul;
use prover::hash::Dg;
use prover::matrix::Circuit;
use prover::node::*;
use prover::shape::Shape;

pub const COMMON: u64 = 1;
pub const WIDE: u64 = 2;
pub const MERGE: u64 = 3;
pub const DOWN: u64 = 4;
pub const POOL: u64 = 5;
pub const JOIN: u64 = 6;
pub const SEAL: u64 = 17;
/// sections in a proof
pub const SECTIONS: usize = 64;
pub fn sizes(id: u64) -> Sizes {
    match id {
        COMMON => Sizes { tiles: 6, pairs: 6, wides: 1, walks: 16 },
        _ => Sizes { tiles: 0, pairs: 0, wides: 12, walks: 16 },
    }
}
pub fn frames() -> Frames {
    let line = |id, name, shape, slots: Vec<Vec<u64>>, copies| {
        let (rank, passes) = ((id == SEAL) as u64, matches!(id, DOWN | POOL | SEAL));
        Spec { id, name, shape, rank, iota: 3, slots, trap: false, passes, copies }
    };
    let (big, pool) = (vec![COMMON, WIDE, MERGE], vec![POOL, JOIN]);
    let specs = vec![
        line(COMMON, "common", Shape::big(), vec![], Some((128, SECTIONS))),
        line(WIDE, "wide", Shape::big(), vec![], Some((128, SECTIONS))),
        line(MERGE, "merge", Shape::big(), vec![big.clone(); 8], Some((512, 8))),
        line(DOWN, "down", Shape::mid(), vec![big], None),
        line(POOL, "pool", Shape::pool(), vec![vec![DOWN]], None),
        line(JOIN, "join", Shape::pool(), vec![pool.clone(); 2], Some((320, 2))),
        line(SEAL, "seal", Shape::seal(), vec![pool], None),
    ];
    Frames { specs, consts: Constants::new(&TEST_TAG_CV) }
}

/// What a proof says: from one state to another, by x^(number of tuples).
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Span {
    pub from: Dg,
    pub to: Dg,
    pub count: u64,
}
impl Span {
    fn words(&self) -> Vec<u64> {
        [&self.from[..], &self.to, &[self.count]].concat()
    }
    pub fn out(&self) -> Dg {
        hash(SPAN, &self.words())
    }
    pub fn then(&self, o: &Span) -> Span {
        Span { from: self.from, to: o.to, count: kmul(self.count, o.count) }
    }
    /// m tuples lead from the word a to the word b
    pub fn tuples(a: &Dg, b: &Dg, m: u64) -> Span {
        Span { from: hash(STATE, &idle(a)[..WORDS]), to: hash(STATE, &idle(b)[..WORDS]), count: power(m) }
    }
}
pub fn idle(ell: &Dg) -> State {
    std::array::from_fn(|i| if i < 4 { ell[i] } else { (i == COUNT) as u64 })
}
/// Runs sections outside a proof. None if a constraint fails.
pub fn run(id: u64, s: &State, w: &[Section], f: &mut Faults) -> Option<State> {
    let mut c = Cx::native();
    let start = s.iter().map(|&v| c.ck(v)).collect();
    let end = w.iter().fold(start, |s, w| section(&mut G { c: &mut c, f }, sizes(id), s, w));
    c.ok.then(|| std::array::from_fn(|i| end[i].v()))
}

/// A run of sections.
#[derive(Clone)]
pub struct Leaf {
    pub id: u64,
    pub start: State,
    pub sections: Vec<Section>,
    pub end: State,
}
impl Leaf {
    pub fn span(&self) -> Span {
        Span { from: hash(STATE, &self.start[..WORDS]), to: hash(STATE, &self.end[..WORDS]), count: self.end[COUNT] }
    }
}
impl App for Leaf {
    fn root(&self, _: &[Dg]) -> Option<Dg> {
        Some(self.span().out())
    }
    fn view(&self) -> Vec<u64> {
        vec![]
    }
    fn fill(&self, c: &mut Cx, ports: &Ports) {
        let (f, blank) = (&mut Faults::default(), Section::default());
        let (first, from) = G { c, f }.hash(STATE, &self.start[..WORDS].iter().map(|&v| In::New(v)).collect::<Vec<_>>());
        let mut s = [first, vec![c.ck(1)]].concat();
        for i in 0..SECTIONS {
            let (given, next): (Vec<Kv>, _) = c.copy(i, |c| {
                let given: Vec<Kv> = s.iter().map(|k| c.word(k.v())).collect();
                (given.clone(), section(&mut G { c, f }, sizes(self.id), given, self.sections.get(i).unwrap_or(&blank)))
            });
            given.iter().zip(&s).for_each(|(a, b)| c.eqk(a, b));
            s = next;
        }
        let mut g = G { c, f };
        let to = g.hash_of(STATE, &[&s[..WORDS]]);
        let out = g.hash_of(SPAN, &[&from, &to, &s[WORDS..]]);
        c.eqd(&out, &ports.root);
    }
}
/// Adjacent spans. Children past the number used are verified and ignored.
pub struct Merge {
    pub spans: Vec<Span>,
    pub used: usize,
}
impl Merge {
    pub fn gadget(&self, g: &mut G, outs: &[Dv]) -> Dv {
        let mut all: Vec<Kv> = vec![];
        for (j, (s, out)) in self.spans.iter().zip(outs).enumerate() {
            let m = g.fresh(&s.words());
            let (w, h) = g.hash(SPAN, &m);
            g.need("child", |c| c.eqd(&h, out));
            if j == 0 {
                all = w;
                continue;
            }
            let used = g.bit(j < self.used);
            g.zero_if("adjacent", &used, &xor(&all[4..8], &w));
            let to = g.settle(&Either { bit: used.clone(), alt: dv(&w[4..]), plain: dv(&all[4..]) });
            let count = g.mul(&used, &g.not(&w[8]));
            let count = g.mul(&all[8], &g.not(&count));
            all = [&all[..4], &to, &[count]].concat();
        }
        g.hash_of(SPAN, &[&all])
    }
}
impl App for Merge {
    fn root(&self, _: &[Dg]) -> Option<Dg> {
        Some(self.spans[1..self.used].iter().fold(self.spans[0], |a, b| a.then(b)).out())
    }
    fn view(&self) -> Vec<u64> {
        self.spans.iter().flat_map(|s| s.words()).collect()
    }
    fn fill(&self, c: &mut Cx, ports: &Ports) {
        let outs: Vec<Dv> = ports.children.iter().map(|p| dv(p)).collect();
        let out = self.gadget(&mut G { c, f: &mut Faults::default() }, &outs);
        c.eqd(&out, &ports.root);
    }
}

/// Lays units out in leaves.
pub struct Layout {
    pub leaves: Vec<Leaf>,
    pub state: State,
    pub faults: Faults,
}
impl Layout {
    pub fn new(ell: &Dg) -> Layout {
        Layout { leaves: vec![], state: idle(ell), faults: Faults::default() }
    }
    /// Cuts the work into sections, from the first free one on.
    fn cut(&self, mut w: Work) -> Vec<(u64, Section)> {
        let (mut id, mut used) = self.leaves.last().map_or((0, SECTIONS), |l| (l.id, l.sections.len()));
        let mut o = vec![];
        while o.is_empty() || !w.done() {
            if used == SECTIONS {
                let common = w.tiles.len().div_ceil(sizes(COMMON).tiles).max(SECTIONS) * sizes(COMMON).wides;
                (id, used) = (if w.wide_steps() > common { WIDE } else { COMMON }, 0);
            }
            o.push((id, w.section(sizes(id))));
            used += 1;
        }
        o
    }
    /// Adds a unit, given its tuple as a function of phi. Returns phi, or None if a constraint fails.
    pub fn add(&mut self, w: Work, tuple: impl Fn(&Dg) -> [u64; 22]) -> Option<Dg> {
        let mut cut = self.cut(w);
        let phi = cut.iter().fold([0; 4], |phi, (id, w)| w.phi(sizes(*id), &phi));
        cut[0].1.open = Some(tuple(&phi));
        for (id, w) in cut {
            if self.leaves.last().is_none_or(|l| l.sections.len() == SECTIONS) {
                self.state[COUNT] = 1;
                self.leaves.push(Leaf { id, start: self.state, sections: vec![], end: self.state });
            }
            self.state = run(id, &self.state, std::slice::from_ref(&w), &mut self.faults)?;
            let leaf = self.leaves.last_mut().unwrap();
            leaf.sections.push(w);
            leaf.end = self.state;
        }
        Some(phi)
    }
}

/// The circuits, with what they use of their tables.
pub fn circuits(frames: &Frames) -> Vec<(Circuit, Count)> {
    let lay = |s: &Spec| {
        let ((mut c, ports), k) = (frames.setup(s.id), s.slots.len());
        match s.id {
            COMMON | WIDE => Leaf { id: s.id, start: idle(&[0; 4]), sections: vec![], end: idle(&[0; 4]) }.fill(&mut c, &ports),
            MERGE | JOIN => Merge { spans: vec![Span::default(); k], used: k }.fill(&mut c, &ports),
            _ => {}
        }
        let (mut n, rows) = (c.n.clone(), c.rows());
        (n.mul, n.lin, n.dot) = (rows[0], rows[1], rows[2]);
        (c.finish(s.id).1.unwrap(), n)
    };
    frames.specs.iter().map(lay).collect()
}
pub struct Lists(pub System);
pub type Proof = (Object, Span);
impl Lists {
    pub fn new() -> Lists {
        let circuits = circuits(&frames()).into_iter().map(|c| c.0).collect();
        Lists(System::new(frames(), circuits))
    }
    fn step(&self, id: u64, children: &[&Object], app: &dyn App) -> Result<Object, Failure> {
        self.0.step(id, children, app, &Strings::new(&[0; 4], None, [0; 4]))
    }
    pub fn leaf(&self, l: &Leaf) -> Result<Proof, Failure> {
        Ok((self.step(l.id, &[], l)?, l.span()))
    }
    /// MERGE takes up to eight proofs, and JOIN two.
    pub fn merge(&self, id: u64, p: &[Proof]) -> Result<Proof, Failure> {
        let padded: Vec<&Proof> = (0..self.0.frames.spec(id).slots.len()).map(|i| &p[i.min(p.len() - 1)]).collect();
        let app = Merge { spans: padded.iter().map(|x| x.1).collect(), used: p.len() };
        let span = p[1..].iter().fold(p[0].1, |a, b| a.then(&b.1));
        Ok((self.step(id, &padded.iter().map(|x| &x.0).collect::<Vec<_>>(), &app)?, span))
    }
    /// DOWN, POOL and SEAL repeat their child's statement in a shorter proof.
    pub fn wrap(&self, id: u64, p: &Proof) -> Result<Proof, Failure> {
        Ok((self.step(id, &[&p.0], &Pass)?, p.1))
    }
    /// The reader's check of a sealed proof for (first, last, m). From the word start it chains its own tuples and
    /// then the server's further hashes.
    pub fn check(&self, sent: &[u64], first: &Dg, m: u64, start: &Dg, own: &[[u64; 22]], further: &[Dg]) -> bool {
        let hashes = own.iter().map(|x| hash(TUPLE, x)).chain(further.iter().copied());
        let last = hashes.fold(*start, |l, x| hash2(CHAIN, &l, &x));
        let (acc, proof) = sent.split_at(self.0.frames.dims(3).words().min(sent.len()));
        let a = Object { id: SEAL, rank: 1, out: Span::tuples(first, &last, m).out(), acc: acc.to_vec(), proof: proof.to_vec() };
        (own.len() + further.len()) as u64 <= m && m <= 512 && self.0.check(&a)
    }
}
