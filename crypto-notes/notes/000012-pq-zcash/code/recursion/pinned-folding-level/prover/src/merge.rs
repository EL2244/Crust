//! The recursive steps of the registry design over these proofs, as in shared/blake3-proof/stamp without trims, tolls, covers and wraps.
//! A step verifies one or two children, chosen privately among circuits of one shape, and its statement is the root of a tree of statements.
use crate::accumulate::*;
use crate::circuit::*;
use crate::prove::prove;
use crate::shape::Shape;
use crate::transcript::Transcript;
use crate::verify::*;
use base::A::{N, W};
use prover::circuit::{Count, Cx, Dv, Fv, Kv, Mode};
use prover::field::F;
use prover::hash::*;
use prover::verify::vals;
pub use stamp::{recursion::Agg, tree::T_JOIN, Stamp, Tree};

/// k children with ids in children; the accumulator covers ids below 2^ib; the step's level lies in levels.
#[derive(Clone)]
pub struct Step {
    pub sh: Shape,
    pub k: usize,
    pub children: Vec<usize>,
    pub ib: usize,
    pub levels: (u64, u64),
}
const IDS: usize = 32;
pub struct Registry {
    pub circuits: Vec<Option<Circuit>>,
    pub steps: Vec<Option<(Step, Dims)>>,
    pub counts: Vec<Count>,
    pub key: Dg,
}
fn header(c: &mut Cx, a: &[base::A]) -> (Vec<Kv>, Dv) {
    base::hchain_in(c, "agg", base::D_AGG, a)
}
fn not_below(c: &mut Cx, x: &Kv, y: &Kv) {
    let l = c.less(&[x.clone()], &[y.clone()]);
    c.eqk(&l, &Kv::default());
}

impl Registry {
    fn tables(&self) -> Tables<'_> {
        Tables { kind: self.circuits[1].as_ref().unwrap().sh.kind(), circuits: &self.circuits }
    }
    /// The circuit of step id. join says whether the second child's statement counts.
    fn build(&self, c: &mut Cx, id: usize, children: &[&Agg], height: u64, join: bool) -> Agg {
        let (step, dims) = self.steps[id].clone().unwrap();
        let inner = self.steps[step.children[0]].as_ref().map(|x| x.1);
        let live = c.mode == Mode::Witness;
        if step.k > 1 {
            c.parallel(106 + 4 * step.k, step.k);
        }
        let (key, level) = (c.digest(&self.key), c.word(height));
        let (lowest, highest) = (c.ck(step.levels.0), c.ck(step.levels.1));
        not_below(c, &level, &lowest);
        not_below(c, &highest, &level);
        let (mut claims, mut bind, mut glue_hints, mut statements) = (vec![], vec![], vec![], vec![]);
        for (copy, a) in children.iter().enumerate() {
            c.copy(copy, |c| {
                let (ci, one) = (self.circuits[a.id].as_ref().unwrap(), c.ck(1));
                // one-hot: after the first nonzero word all are zero, and the sum is 1
                let mut pick = vec![one.clone()];
                if step.children.len() > 1 {
                    let mut seen = Kv::default();
                    pick = step.children.iter().map(|i| c.word((*i == a.id) as u64)).collect();
                    for (j, b) in pick.iter().enumerate() {
                        if j > 0 {
                            c.enforce(seen.f(), b.f(), &Fv::default());
                        }
                        seen = seen.xor(b);
                    }
                    c.eqk(&seen, &one);
                }
                let mix = |f: &dyn Fn(usize) -> u64| {
                    let mut o = Kv::default();
                    pick.iter().zip(&step.children).for_each(|(b, i)| o.acc_bit(b, f(*i)));
                    o
                };
                let (child, mut below) = (mix(&|i| i as u64), Kv::default());
                let digest = if let Some(Dims { ng, ib, nb, wb }) = inner {
                    below = c.word(a.height);
                    let levels = |i: usize| self.steps[i].as_ref().unwrap().0.levels;
                    not_below(c, &below, &mix(&|i| levels(i).0));
                    not_below(c, &mix(&|i| levels(i).1), &below);
                    let l = c.less(&[below.clone()], &[level.clone()]);
                    c.eqk(&l, &one);
                    let (w, h) = header(c, &[W(&[child.clone(), below.clone()]), N(&self.key), N(&a.stmt), N(&a.acc)]);
                    (0..4).for_each(|i| c.eqk(&w[2 + i], &key[i]));
                    statements.push(std::array::from_fn(|i| w[6 + i].clone()));
                    let (p, o): (Vec<Fv>, usize) = (w[10..].chunks(3).map(Fv::pack).collect(), ng + nb + wb);
                    let column = Column { high: High::Eq(p[ng..ng + nb].to_vec()), word: p[ng + nb..o].to_vec() };
                    let rows = vec![(Row::Eq(p[..ng].to_vec()), Select::Eq(p[o..o + 5 + ib].to_vec()))];
                    claims.push(Claim {
                        rows,
                        columns: vec![column],
                        terms: vec![(0, 0, None)],
                        v: p[o + 5 + ib].clone(),
                        right: vec![],
                        copy,
                    });
                    h
                } else {
                    statements.push(c.digest(&a.stmt));
                    statements[copy].clone()
                };
                let x = std::array::from_fn(|i| if i < 4 { digest[i].clone() } else { [&child, &below, &Kv::default()][i - 4].clone() });
                let Claims { block, glue, st } = verify_in(c, ci, key.clone(), &x, &a.proof);
                bind.extend(st.into_iter().chain([child.xor(&below.scale(256))]).chain(block.v.clone()));
                glue_hints.extend(glue.v.clone());
                let rows = block.rows.into_iter().map(|(r, k)| (r, Select::Table(k, vec![]))).collect();
                let terms = block.terms.into_iter().map(|(i, j, k)| (i, j, (i > 0).then_some(k))).collect();
                claims.push(Claim { rows, columns: block.columns, terms, v: Fv::pack(&block.v), right: block.right, copy });
                let mut n = vec![F::ZERO; (live as usize) << glue.row.len()];
                if live {
                    glue.right.expand(&vals(&glue.coef), &mut n);
                }
                let id_bits = (0..dims.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect();
                let rows = vec![(Row::Eq(glue.row), Select::Table(glue.coef, id_bits))];
                claims.push(Claim {
                    rows,
                    columns: vec![glue.column],
                    terms: vec![(0, 0, None)],
                    v: Fv::pack(&glue.v),
                    right: vec![n],
                    copy,
                });
            });
        }
        let mut tr = Transcript::new(key.clone(), T_ACC, (id as u64) << 32, &Kv::default(), false);
        tr.wired(c, &[bind, glue_hints].concat());
        let acc = accumulate(c, live.then(|| self.tables()).as_ref(), dims, &mut tr, &claims);
        let mut root: Dv = statements[0].clone();
        if let Some(second) = statements.get(1) {
            let (b, z) = (c.bit(join), c.cd(&base::kdom("sn")));
            let joined = c.hw(T_JOIN, &[&z[..], &root, second].concat());
            root = base::seld(c, &b, &root, &joined);
        }
        let k = c.ck(id as u64);
        let h = header(c, &[W(&[k.clone(), level.clone()]), W(&key), W(&root), W(&acc)]).1;
        for (i, w) in h.iter().chain([&k, &level, &Kv::default()]).enumerate() {
            c.public(1 + i, w);
        }
        Agg { proof: vec![], stmt: base::val(&root), acc: acc.iter().map(|x| x.v()).collect(), id, height }
    }

    /// Ids start at 1. All circuits have the same block.
    pub fn new(leaves: Vec<Circuit>, steps: Vec<(usize, Step)>) -> Registry {
        let mut r = Registry { circuits: vec![None; IDS], steps: vec![None; IDS], counts: vec![Count::default(); IDS], key: [0; 4] };
        for (i, c) in leaves.into_iter().enumerate() {
            assert!(c.id == i as u64 + 1);
            r.circuits[i + 1] = Some(c);
        }
        for (i, s) in &steps {
            assert!(r.circuits[*i].is_none() && !s.sh.zk && s.k <= 2 && 1 <= s.levels.0 && s.levels.1 < 16);
            r.circuits[*i] = Some(Circuit::empty(&s.sh));
        }
        let shape = |r: &Registry, i: usize| r.circuits[i].as_ref().unwrap().sh.clone();
        for (i, s) in &steps {
            let widest = r.circuits[..1 << s.ib].iter().flatten().map(|c| &c.sh).max_by_key(|sh| sh.nb).unwrap();
            r.steps[*i] = Some((s.clone(), Dims { ng: widest.ng().max(14), ib: s.ib, nb: widest.nb, wb: widest.wb() }));
        }
        for (i, s) in &steps {
            let inner = r.steps[s.children[0]].as_ref().map(|x| x.1);
            assert!(inner.map_or(0, |d| d.ib) <= s.ib);
            for j in &s.children {
                assert!(*j < 1 << s.ib && shape(&r, *j) == shape(&r, s.children[0]) && inner == r.steps[*j].as_ref().map(|x| x.1));
            }
            let blank = Agg { acc: vec![0; 3 * inner.map_or(0, |d| d.len())], id: s.children[0], ..Default::default() };
            let (ci, n) = setup(&s.sh, *i as u64, |c| drop(r.build(c, *i, &vec![&blank; s.k], 0, false)));
            (r.circuits[*i], r.counts[*i]) = (Some(ci), n);
        }
        let all: Vec<&Circuit> = r.circuits.iter().flatten().collect();
        for a in &all {
            assert!(
                all.iter().all(|b| a.sh.kind() == b.sh.kind() && (a.sh == b.sh || a.sh.sid() != b.sh.sid())),
                "one block, and distinct shape ids"
            );
        }
        let describe = |c: &&Circuit| {
            let s = r.steps[c.id as usize].as_ref().map_or([0; 4], |(s, _)| [s.levels.0, s.levels.1, s.k as u64, s.ib as u64]);
            [&[c.id][..], &c.vk, &s].concat()
        };
        r.key = base::b2("pqreg", &base::bytes(&all.iter().flat_map(describe).collect::<Vec<_>>()));
        r
    }
    pub fn circuit(&self, id: usize) -> &Circuit {
        self.circuits[id].as_ref().unwrap()
    }
    pub fn leaf(id: usize, stmt: Dg, proof: Vec<u64>) -> Stamp {
        Stamp { agg: Agg { proof, stmt, acc: vec![], id, height: 0 }, tree: Tree::Leaf(stmt) }
    }
    /// The witness of step id over 1..=k children; a spare place repeats the child.
    pub fn witness(&self, id: usize, children: &[&Stamp]) -> Option<(Witness, Agg)> {
        let (step, ci) = (&self.steps[id].as_ref()?.0, self.circuit(id));
        let words = 3 * self.steps[step.children[0]].as_ref().map_or(0, |x| x.1.len());
        if children.is_empty()
            || children.len() > step.k
            || children.iter().any(|s| !step.children.contains(&s.agg.id) || s.agg.acc.len() != words)
        {
            return None;
        }
        let height = step.levels.0.max(1 + children.iter().map(|s| s.height()).max()?);
        let filled: Vec<&Agg> = (0..step.k).map(|i| &children[i.min(children.len() - 1)].agg).collect();
        Some(witness(ci, |c| self.build(c, id, &filled, height, children.len() == 2)))
    }
    pub fn step(&self, id: usize, children: &[&Stamp], log: bool) -> Option<Stamp> {
        let (w, mut agg) = self.witness(id, children)?;
        agg.proof = prove(self.circuit(id), &self.key, w, &[0; 4], log)?;
        let tree = children[1..].iter().fold(children[0].tree.clone(), |a, b| Tree::node(a, b.tree.clone()));
        Some(Stamp { agg, tree })
    }
    pub fn verify(&self, s: &Stamp) -> bool {
        let (a, Some(Some(ci))) = (&s.agg, self.circuits.get(s.agg.id)) else { return false };
        let (mut x, n) = ([1, a.stmt[0], a.stmt[1], a.stmt[2], a.stmt[3], a.id as u64, a.height, 0], ci.sh.proof_words());
        if s.tree.root() != a.stmt || a.proof.len() < n.0 || a.proof.len() > n.1 {
            return false;
        }
        let Some((step, dims)) = &self.steps[a.id] else {
            return a.height == 0 && a.acc.is_empty() && verify_under(ci, &self.key, &x, &a.proof).0;
        };
        if a.height < step.levels.0 || a.height > step.levels.1 || a.acc.len() != 3 * dims.len() {
            return false;
        }
        let h = header(&mut Cx::native(), &[N(&[a.id as u64, a.height]), N(&self.key), N(&a.stmt), N(&a.acc)]).1;
        x[1..5].copy_from_slice(&base::val(&h));
        verify_under(ci, &self.key, &x, &a.proof).0 && self.tables().decide(*dims, &a.acc)
    }
}

/// Ids of the tower below, as stamp numbers them for two groups of wallet circuits.
pub const PAIR_OF: [usize; 2] = [4, 5];
pub const MERGE: usize = 6;
pub const SHRINK: usize = 8;
pub const FAST_FINAL: usize = 16;
pub const DEEP_FINAL: usize = 19;
/// Two wallet circuits; pairs of each and merges of pairs, all of one shape; a fast final step; a shrinking step and a deep final one.
pub fn tower(leaves: Vec<Circuit>, [merge, fast, shrink, deep]: [Shape; 4]) -> Registry {
    let merged = vec![PAIR_OF[0], PAIR_OF[1], MERGE];
    let step = |sh: &Shape, k, children: &[usize], ib, levels| Step { sh: sh.clone(), k, children: children.to_vec(), ib, levels };
    let steps = vec![
        (PAIR_OF[0], step(&merge, 2, &[1], 3, (1, 8))),
        (PAIR_OF[1], step(&merge, 2, &[2], 3, (1, 8))),
        (MERGE, step(&merge, 2, &merged, 3, (1, 8))),
        (FAST_FINAL, step(&fast, 1, &merged, 3, (10, 10))),
        (SHRINK, step(&shrink, 1, &merged, 3, (9, 9))),
        (DEEP_FINAL, step(&deep, 1, &[SHRINK], 4, (10, 10))),
    ];
    Registry::new(leaves, steps)
}
