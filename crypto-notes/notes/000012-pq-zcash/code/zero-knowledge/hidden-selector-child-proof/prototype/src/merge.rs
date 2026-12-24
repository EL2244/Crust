//! Merge proofs whose children may be proofs of a family, with or without a gate.
use crate::registry::*;
use base::{chk, hint, need, on};
use prover::{circuit::*, field::*, hash::*, prove::*, verify::*};

/// What a merge circuit allows as its child: a listed circuit or family with the indices of its pieces, or a merge circuit.
#[derive(Clone)]
pub enum Child {
    Listed { circuit: Circuit, index: Vec<usize>, gate: Option<Dims> },
    Merge { id: usize, dims: Dims },
}
#[derive(Clone)]
pub struct Node {
    pub id: usize,
    pub arity: usize,
    pub child: Child,
    pub dims: Dims,
}
/// A table of matrices, its merge circuits and the key that they share.
#[derive(Clone)]
pub struct Registry {
    pub table: Table,
    pub nodes: Vec<Node>,
    pub key: Dg,
}
/// A wallet proof (no accumulator, height 0) or a merge proof. forged and hint3 serve the attacks on (D4) and (D5).
#[derive(Clone, Default)]
pub struct Proof {
    pub words: Vec<u64>,
    pub stmt: Dg,
    pub acc: Vec<u64>,
    pub height: u64,
    pub forged: Option<(Circuit, Vec<usize>)>,
    pub hint3: Option<F>,
}
pub fn elems(w: &[u64]) -> Vec<F> {
    w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()
}
fn header(len: usize) -> Tr {
    Tr::new(Default::default(), T_ACC + 1, (len as u64) << 32)
}
/// The statement of a merge: a chain over the children's statements and a zero word, since each circuit allows one kind of child.
pub fn merged_statement(c: &mut Cx, id: usize, stmts: &[Kv]) -> Vec<Kv> {
    let (w, mut cur) = ([stmts, &[Kv::default()]].concat(), vec![Kv::default(); 4]);
    for (i, ch) in w.chunks(8).enumerate() {
        cur.extend_from_slice(ch);
        cur = c.hw(tweak(T_ROOT, 15, id as u64, i as u64), &cur).to_vec();
    }
    cur
}

/// The deferred claims of one child and the words that bind them: its last transcript state and its hints.
fn defer(c: &mut Cx, k: Claims, index: Vec<Index>, gate: Option<Dims>, copy: usize, cl: &mut Vec<Claim>, bind: &mut Vec<Kv>) {
    let ([m1, m2], one) = (k.mv, c.cf(F::ONE));
    bind.extend(k.st.iter().chain(&k.v1).chain(&k.v2).cloned());
    let block = Slots::Listed(vec![k.alpha[0].clone(), k.alpha[1].clone(), one.clone()], vec![(Index::Fixed(0), one.clone())]);
    cl.push(Claim { rows: Rows::Skip(k.xw, k.z, k.s6), slots: block, blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![m1], copy });
    let (wid, mv) = if k.wid.is_empty() { (vec![one], vec![m2]) } else { (k.wid, k.parts) };
    let slots = Slots::Listed(k.coef, index.into_iter().zip(wid).collect());
    cl.push(Claim { rows: Rows::Point(k.xg), slots, blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv, copy });
    if let (Some((x, v)), true) = (k.gate, on("merge.third")) {
        bind.extend(v.clone());
        cl.push(Claim::point(gate.unwrap(), &x, Fv::pack(&v), copy));
    }
}

/// Check 1 on a child that is a merge proof with the given statement and height. Adds its accumulator and its hints to the claims.
pub fn merge_child(c: &mut Cx, r: &Registry, id: usize, d: Dims, key: &Dv, stmt: &[Kv], height: &Kv, p: &Proof, copy: usize, cl: &mut Vec<Claim>, bind: &mut Vec<Kv>) {
    let mut h = header(3 * d.vars() + 3);
    h.wired(c, &[&key[..], stmt].concat());
    let mut acc = p.acc.clone();
    acc.resize(3 * d.vars() + 3, 0);
    let a: Vec<Fv> = h.fresh(c, &acc).chunks(3).map(Fv::pack).collect();
    cl.push(Claim::point(d, &a, a[d.vars()].clone(), copy));
    let x = [h.st[0].clone(), h.st[1].clone(), h.st[2].clone(), h.st[3].clone(), c.ck(id as u64), height.clone(), Kv::default()];
    let k = verify_in(c, r.table.at[id].as_ref().unwrap(), key.clone(), &x, &p.words);
    defer(c, k, vec![Index::Fixed(id)], None, copy, cl, bind);
}

/// Check 3: the accumulation, with the key and the caller's id at the start of its transcript.
pub fn fold_claims(c: &mut Cx, id: usize, key: &Dv, d: Dims, ms: &mut Messages, cl: &[Claim], bind: &[Kv]) -> Vec<Kv> {
    let mut tr = Tr::new(key.clone(), T_ACC, (id as u64) << 32);
    tr.wired(c, bind);
    accumulate(c, d, &mut tr, ms, cl)
}

fn build(c: &mut Cx, r: &Registry, nd: &Node, live: bool, ch: &[&Proof]) -> Proof {
    if nd.arity > 1 {
        c.parallel(96 + 3 * nd.arity, nd.arity);
    }
    let key = c.digest(&r.key);
    let (mut cl, mut bind, mut st) = (vec![], vec![], vec![]);
    let ht = if let Child::Merge { .. } = nd.child { c.word(hint("merge.height", &[1 + ch.iter().map(|a| a.height).max().unwrap()])[0]) } else { c.ck(1) };
    for (copy, p) in ch.iter().enumerate() {
        c.copy(copy, |c| {
            let d = c.digest(&p.stmt);
            st.extend(d.clone());
            match &nd.child {
                Child::Merge { id, dims } => {
                    let (hc, one) = (c.word(p.height), c.ck(1));
                    let l = c.less(&[hc.clone()], &[ht.clone()]);
                    chk(c, "merge.height", |c| c.eqk(&l, &one));
                    merge_child(c, r, *id, *dims, &key, &d, &hc, p, copy, &mut cl, &mut bind);
                }
                Child::Listed { circuit, index, gate } => {
                    // (D4): the key and the indices are constants. Without the rule, the prover names them.
                    let (ci, ix) = p.forged.as_ref().filter(|_| !on("merge.ids")).map_or((circuit, index), |f| (&f.0, &f.1));
                    let vk = if on("merge.ids") { c.cd(&ci.vk) } else { c.digest(&ci.vk) };
                    let mut name = |i: usize| if on("merge.ids") { Index::Fixed(i) } else { Index::Bits((0..nd.dims.ib).map(|b| c.bit(i >> b & 1 == 1).f().clone()).collect()) };
                    let ix = ix.iter().map(|i| name(*i)).collect();
                    HINT3.set(p.hint3);
                    let k = verify_family_in(c, ci, vk, &std::array::from_fn(|i| d.get(i).cloned().unwrap_or_default()), &p.words);
                    HINT3.set(None);
                    defer(c, k, ix, *gate, copy, &mut cl, &mut bind);
                }
            }
        });
    }
    let acc = fold_claims(c, nd.id, &key, nd.dims, &mut Messages { table: live.then_some(&r.table), ..Default::default() }, &cl, &bind);
    let stmt = merged_statement(c, nd.id, &st);
    let mut h = header(acc.len());
    h.wired(c, &[&key[..], &stmt, &acc].concat());
    let id = c.ck(nd.id as u64);
    for (i, w) in h.st.iter().chain([&id, &ht, &Kv::default()]).enumerate() {
        c.public(1 + i, w);
    }
    Proof { stmt: std::array::from_fn(|i| stmt[i].v()), acc: acc.iter().map(|x| x.v()).collect(), height: ht.v(), ..Default::default() }
}

impl Registry {
    pub fn new() -> Registry {
        Registry { table: Table { at: vec![None; 16] }, nodes: vec![], key: [0; 4] }
    }
    pub fn store(&mut self, index: usize, c: &Circuit) {
        assert!(index > 0 && self.table.at[index].is_none() && c.alt.is_empty());
        self.table.at[index] = Some(c.clone());
    }
    /// Sets up a merge circuit and returns its counts. Its child's matrices must fit its accumulator.
    pub fn add(&mut self, nd: Node, sh: &Shape) -> Count {
        assert!(!sh.zk && nd.dims.ng >= 14 && self.table.at[..1 << nd.dims.ib].iter().flatten().all(|c| c.sh.nb <= nd.dims.nb && c.sh.ng() <= nd.dims.ng));
        match &nd.child {
            Child::Merge { id, dims } => assert!(*id < 1 << nd.dims.ib && dims.ib <= nd.dims.ib && dims.nb <= nd.dims.nb && dims.ng <= nd.dims.ng),
            Child::Listed { circuit: f, index, gate } => {
                let stored = if f.alt.is_empty() { std::slice::from_ref(f) } else { f.pieces() };
                let same = |a: &Circuit, i: &usize| self.table.at[*i].as_ref().is_some_and(|b| a.top == b.top && a.rep == b.rep && a.sh == b.sh);
                assert!(stored.len() == index.len() && stored.iter().zip(index).all(|x| same(x.0, x.1) && *x.1 < 1 << nd.dims.ib) && gate.is_some() == f.gate.is_some());
            }
        }
        let mut c = Cx::new(Mode::Setup, sh);
        build(&mut c, self, &nd, false, &vec![&Proof::default(); nd.arity]);
        let n = c.n.clone();
        self.store(nd.id, &c.finish().1.unwrap());
        self.nodes.push(nd);
        n
    }
    /// Fixes the key, after testing (D5) and checking that the shape field of the tweak determines the shape, the selector's length and the gate's length.
    pub fn seal(&mut self) {
        let mut seen: Vec<(Shape, usize, usize)> = vec![];
        self.key = [0; 4];
        for nd in &self.nodes {
            seen.push((self.table.at[nd.id].as_ref().unwrap().sh.clone(), 0, 0));
            if let Child::Listed { circuit: f, gate, .. } = &nd.child {
                // (D5): the gate's polynomial is the extension of the finished registry with some coordinates set to zero
                if let (Some(g), Some(d)) = (&f.gate, gate) {
                    let x = elems(&prg(&f.vk, 9, 3 * d.vars()));
                    assert!(g.poly.eval(&x) == self.table.eval(nd.dims, &nd.dims.embed(*d, &x)), "the gate's polynomial is not a subcube of the registry");
                }
                seen.push((f.sh.clone(), f.kappa(), f.gate.as_ref().map_or(0, |g| g.r.len())));
                self.key = h3(tweak(T_TR, 14, 1, nd.id as u64), &self.key, &f.vk, &[0; 4]);
            }
        }
        assert!(seen.iter().all(|a| seen.iter().all(|b| a == b || a.0.sid() != b.0.sid())), "shape field clash");
        let stored = || self.table.at.iter().flatten().map(|c| &c.sh);
        assert!(stored().all(|a| stored().all(|b| a == b || a.sid() != b.sid())), "shape field clash");
        for (i, c) in self.table.at.iter().enumerate().filter_map(|x| Some((x.0, x.1.as_ref()?))) {
            self.key = h3(tweak(T_TR, 14, 0, i as u64), &self.key, &c.vk, &[0; 4]);
        }
    }
    pub fn node(&self, id: usize) -> &Node {
        self.nodes.iter().find(|n| n.id == id).unwrap()
    }
    /// Without the test "merge.ok", a cheating prover that proves an invalid witness.
    pub fn merge(&self, id: usize, ch: &[&Proof]) -> Option<Proof> {
        let (nd, ci) = (self.node(id), self.table.at[id].as_ref()?);
        assert_eq!(ch.len(), nd.arity);
        let mut c = Cx::new(Mode::Witness, &ci.sh);
        let mut a = build(&mut c, self, nd, true, ch);
        if !need("merge.ok", c.ok) {
            return None;
        }
        a.words = prove_dbg(ci, &self.key, c.finish().0, &[0; 4], false, &mut Dbg::default())?; // no masks, so no check before release
        Some(a)
    }
    /// The outer verifier.
    pub fn verify(&self, id: usize, a: &Proof, max_height: u64) -> bool {
        let d = self.node(id).dims;
        if a.height > max_height || a.acc.len() != 3 * d.vars() + 3 {
            return false;
        }
        let mut c = Cx::native();
        let (key, mut h) = (c.cd(&self.key), header(a.acc.len()));
        h.fresh(&mut c, &[&self.key[..], &a.stmt, &a.acc].concat());
        let x = std::array::from_fn(|i| if i < 4 { h.st[i].clone() } else { c.ck([id as u64, a.height, 0][i - 4]) });
        verify_in(&mut c, self.table.at[id].as_ref().unwrap(), key, &x, &a.words);
        let p = elems(&a.acc);
        c.ok && self.table.eval(d, &p) == p[d.vars()]
    }
}
