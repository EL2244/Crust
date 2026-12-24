//! The wallet circuit, the shapes of Section G, and one interface to the three systems.
use crate::{merge::*, prove::*, verify::*, Front};
use prover::{circuit::*, hash::*, recursion::*};

/// A chain of ternary path steps with private positions that fills the shape, as in the base system's merge
/// measurements.
pub fn wallet(c: &mut Cx, sh: &Shape, s: u64) {
    let mut acc = c.digest(&[s, 2, 3, 4]);
    let z = c.ck(0);
    for i in 0..(sh.cap() - sh.zb() - 1) as u64 {
        let p = acc[0].v() % 3;
        let (e1, e2) = (c.bit(p == 1), c.bit(p == 2));
        c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i));
        acc = c.node(&t, &acc, &e1, &e2, [&[i, s, 1, 2], &[9, 9, s, i]]);
    }
    for i in 0..4 {
        c.public(1 + i, &acc[i]);
    }
}
pub fn wallet_circuit(sh: &Shape) -> Circuit {
    let mut c = Cx::new(Mode::Setup, sh);
    wallet(&mut c, sh, 1);
    c.finish().1.unwrap()
}
pub fn wallet_witness(sh: &Shape, s: u64) -> Witness {
    let mut c = Cx::new(Mode::Witness, sh);
    wallet(&mut c, sh, s);
    c.finish().0
}

pub const NAMES: [&str; 3] = ["base", "control", "skew"];
pub fn wallet_shape() -> Shape {
    Shape::parse("11,49,1,1,8,0,512,6,12,48,18,4,12,28,19@1")
}
/// The merge shapes with n_r and n_f left open: 2-to-1, 16-to-1 and 8-to-1, first wrap, block proof.
pub const MERGES: [&str; 4] = [
    "12,R,1,0,0,0,F,6,14,39,19,5,13,24,21@2",
    "15,R,1,0,0,0,F,6,12,106,18,4,11,54,18,4,10,35,15@3",
    "12,R,1,0,0,0,F,6,15,33,24,5,15,20,22@4",
    "11,R,1,0,0,1,F,6,18,21,24,4,17,17,21@5",
];
/// (n_r, n_f) by system and shape, from the program fit
pub const FIT: [[(usize, usize); 4]; 3] = [
    [(51, 380), (50, 390), (50, 395), (50, 337)],
    [(50, 382), (50, 386), (50, 392), (50, 333)],
    [(49, 371), (49, 383), (49, 393), (49, 334)],
];
pub fn shape(m: usize, (r, f): (usize, usize)) -> Shape {
    Shape::parse(&MERGES[m].replace('R', &r.to_string()).replace('F', &f.to_string()))
}
fn node(sh: &Shape, k: usize, child: usize, two: bool, ib: usize) -> Node {
    Node { sh: sh.clone(), k, child, two, ib }
}
pub fn binary_tree(s: &Shape) -> Vec<(usize, Node)> {
    vec![(2, node(s, 2, 1, false, 2)), (3, node(s, 2, 2, true, 2))]
}
/// The wide tree, as far as shapes are given.
pub fn wide_tree(s: &[Shape]) -> Vec<(usize, Node)> {
    let mut v = vec![(2, node(&s[0], 16, 1, false, 2)), (3, node(&s[0], 8, 2, true, 2))];
    if let Some(s) = s.get(1) {
        v.push((4, node(s, 1, 2, true, 2)));
    }
    if let Some(s) = s.get(2) {
        v.push((8, node(s, 1, 4, false, 3)));
    }
    v
}

pub enum Any {
    Base(Registry),
    New(System),
}
fn print(t: &Trace) {
    for (n, s) in &t.laps {
        eprint!("{} {:.1} | ", n, s * 1e3);
    }
    eprintln!();
}
impl Any {
    /// System number s of NAMES, with one wallet circuit.
    pub fn new(s: usize, w: Circuit, nodes: Vec<(usize, Node)>) -> Any {
        if s == 0 {
            Any::Base(registry(vec![(1, w)], nodes))
        } else {
            Any::New(System::new([Front::Control, Front::Skew][s - 1], vec![(1, w)], nodes))
        }
    }
    pub fn reg(&self) -> &Registry {
        match self {
            Any::Base(r) => r,
            Any::New(s) => &s.r,
        }
    }
    /// With log, the times of the phases go to standard error.
    pub fn wallet(&self, input: u64, log: bool) -> Agg {
        let ci = self.reg().c[1].as_ref().unwrap();
        let w = wallet_witness(&ci.sh, input);
        let stmt = w.x[1..5].try_into().unwrap();
        let proof = match self {
            Any::Base(_) => prover::prove::prove(ci, &ci.vk, w, &[input; 4], log),
            Any::New(s) => {
                let mut t = Trace::default();
                let p = prove(s.fe, ci, &s.fe.key(&ci.vk), w, &[input; 4], &mut t);
                if log {
                    print(&t);
                }
                p
            }
        };
        Agg { stmt, proof: proof.unwrap(), acc: vec![], id: 1, height: 0 }
    }
    pub fn merge(&self, id: usize, ch: &[&Agg], log: bool) -> Option<Agg> {
        match self {
            Any::Base(r) => aggregate(r, id, ch, log),
            Any::New(s) => {
                let mut t = Trace::default();
                let a = s.merge(id, ch, Forge::default(), &mut t);
                if log {
                    print(&t);
                }
                a
            }
        }
    }
    pub fn verify(&self, a: &Agg) -> bool {
        let Some(Some(ci)) = self.reg().c.get(a.id) else { return false };
        let x = [1, a.stmt[0], a.stmt[1], a.stmt[2], a.stmt[3], 0, 0, 0];
        match self {
            Any::Base(r) => {
                if a.id == 1 {
                    prover::verify::verify(ci, &x, &a.proof).0
                } else {
                    verify_agg(r, a, 8)
                }
            }
            Any::New(s) => {
                if a.id == 1 {
                    verify(s.fe, ci, &x, &a.proof).0
                } else {
                    s.verify(a, 8)
                }
            }
        }
    }
    /// The succinct verifier of the wallet proof, alone in a circuit.
    pub fn wallet_verifier(&self) -> (Count, Circuit) {
        let ci = self.reg().c[1].as_ref().unwrap();
        let mut c = Cx::new(Mode::Setup, &shape(0, (52, 400)));
        let (k, x) = (c.cd(&ci.vk), std::array::from_fn(|_| Kv::default()));
        match self {
            Any::Base(_) => {
                prover::verify::verify_in(&mut c, ci, k, &x, &[]);
            }
            Any::New(s) => {
                verify_in(s.fe, &mut c, ci, k, &x, &[], None);
            }
        }
        (c.n.clone(), c.finish().1.unwrap())
    }
    /// The children of node id: the latest proofs that it allows, repeated to fill its k slots.
    pub fn children<'a>(&self, id: usize, have: &'a [Agg]) -> Vec<&'a Agg> {
        let nd = &self.reg().node[id].as_ref().unwrap().0;
        let ok: Vec<&Agg> = have.iter().rev().filter(|a| a.id == nd.child || nd.two && a.id == nd.child + 1).collect();
        (0..nd.k).map(|i| ok[i % ok.len()]).collect()
    }
}

/// Products inside the dot gates of a circuit.
pub fn dot_products(c: &Circuit) -> usize {
    let n = |m: &[Csr]| {
        (0..8)
            .map(|i| {
                (0..m[S_DA + i].ptr.len())
                    .filter(|&r| !m[S_DA + i].row(r).is_empty() && !m[S_DB + i].row(r).is_empty())
                    .count()
            })
            .sum::<usize>()
    };
    (n(&c.rep) << c.kb) + n(&c.top)
}
/// Field elements that the front end sends before the rows are combined, in system s.
pub fn front_elements(s: usize, sh: &Shape) -> usize {
    let (nu, z) = (sh.nb, sh.zk as usize);
    [63 + 2 * (nu + 8) + 92, 2 * (nu + 14) + 92, 2 * (nu + 14) + 6][s] + 3 * z + 4 + 2 * sh.lanes
}
/// (largest size in bytes, pairs of ternary calls). Each pair omits 32 bytes with probability 1/4.
pub fn size(s: usize, sh: &Shape) -> (usize, usize) {
    let (mut w, mut pairs, n) = (4 + 3 * (front_elements(s, sh) + 2 * sh.k0() + 2 * sh.zk as usize), 0, sh.lv.len());
    if sh.ns > 0 {
        w += prover::verify::fmt(sh, 0).w + sh.ns - 1;
    }
    for (l, v) in sh.lv.iter().enumerate() {
        let f = prover::verify::fmt(sh, l);
        let p = if f.bin { 0 } else { v.d / 3 };
        pairs += v.t * p;
        w += v.t * (f.total() - f.zero + 16 * p + 4 * (v.d - 3 * p))
            + 1
            + if l + 1 < n { 7 + 6 * sh.lv[l + 1].k } else { 3 * sh.nfin + 6 * sh.m(l) };
    }
    (8 * w, pairs)
}
