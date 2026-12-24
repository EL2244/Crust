//! Aggregation circuits: k children chosen privately among circuits of one shape; the statement is the root of a tagged tree.
use crate::tree::*; use base::{bit, chk, eq_if, need, seld, A::{N, W}};
use prover::block::*; use prover::circuit::*; use prover::field::*; use prover::hash::*; use prover::prove::*; use prover::verify::*; use prover::{lane::Rows, region::Region};
use rayon::prelude::*;
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize, pub nl: usize }
impl Dims { pub fn len(&self) -> usize { self.nl + self.ng + 5 + self.ib + self.nb + 9 } fn ngm(&self) -> usize { (self.nb + 2).max(14) } }
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub ch: Vec<usize>, pub ib: usize, pub trims: usize, pub toll: bool, pub lv: (u64, u64), /** nonzero: the set of allowed levels, in place of lv, and a complete tree over the children */ pub levels: u16, pub app: Option<App> }
impl Node { pub fn allows(&self, l: u64) -> bool { if self.levels > 0 { l < 16 && self.levels >> l & 1 == 1 } else { self.lv.0 <= l && l <= self.lv.1 } } }
/// Bit l of the word set is 1, and l < 16: X^l is the product of X^(2^i) over the bits i of l.
fn member(c: &mut Cx, l: &Kv, set: &Kv) { let b = c.bits(l, 0, 4); let f: Vec<Kv> = (0..4).map(|i| c.ck(1).xor(&b[i].scale(1 << (1 << i) ^ 1))).collect();
    let p = f[1..].iter().fold(f[0].clone(), |p, x| c.mulk(&p, x)); let q = base::and(c, set, &p); c.eqk(&q, &p); }
pub type Finish = std::sync::Arc<dyn std::any::Any + Send + Sync>;
/// Wrap node: f runs first and returns (statement of the inner proof, root).
#[derive(Clone)] pub struct App { pub reg: Option<std::sync::Arc<Region>>, pub f: std::sync::Arc<dyn Fn(&mut Cx, Option<&Finish>) -> (Dv, Dv) + Send + Sync> }
/// C = h(d + k0 + T s, s), T a 4 x 9 Hankel matrix, s 576 bits; w = T, k0, s
fn coset(c: &mut Cx, id: u64, d: &Dv, w: &[u64]) -> (Vec<Kv>, Dv) { let tk: Vec<Kv> = w[..16].iter().map(|&v| c.word(v)).collect(); let s: Vec<Kv> = w[16..25].iter().map(|&v| c.word(v)).collect();
    let t3: Vec<Fv> = (0..9).map(|k| Fv::pack(&tk[k..k + 3])).collect(); let dk: Vec<Kv> = (0..4).map(|i| d[i].xor(&tk[12 + i])).collect();
    let u = c.dot(t3.iter().zip(s.iter().map(|x| x.f())), &Fv::pack(&dk)); let v = c.dot(tk[3..12].iter().map(|x| x.f()).zip(s.iter().map(|x| x.f())), dk[3].f());
    let t = c.ck(tweak(T_ACC, 1, 0, id << 32)); let y = base::hint("wrap.y", &[u.v.0[0], u.v.0[1], u.v.0[2], v.v.0[0]]);
    let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(y[i]) } else { In::Wire(&s[i - 4]) })); chk(c, "wrap.coset", |c| { c.eq(&Fv::pack(&iv), &u); c.eq(iv[3].f(), &v); });
    (tk, c.hw(tweak(T_ACC, 1, 0, id << 32 | 1), &[&o[..], &s[8..]].concat())) }
pub fn ncoins(d: Dims) -> usize { 6 * (d.len() - 1) + 25 }
#[derive(Default)] pub struct Trace { pub d: Dg, /** test: words of (t, k0) to absorb */ pub cut: Option<(usize, usize)>, pub gap: F, pub c: Option<Dg>, pub replay: Vec<F>, pub sent: Vec<F>, pub real: Vec<F> }
pub fn build_wrap(c: &mut Cx, r: &Registry, live: bool, id: usize, a: &Agg, fin: Option<&Finish>, coins: &[u64], tc: &mut Trace) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); let (din, root) = (nd.app.unwrap().f)(c, fin);
    let (key, cid, ci) = (c.digest(&r.key), c.ck(nd.ch[0] as u64), r.c[nd.ch[0]].as_ref().unwrap()); let mut k = None;
    chk(c, "wrap.inner", |c| k = Some(verify_in(c, ci, key.clone(), &std::array::from_fn(|i| if i < 4 { din[i].clone() } else if i == 4 { cid.clone() } else { Kv::default() }), &a.proof))); let k = k.unwrap(); let [m1, m2] = k.mv;
    let mut tr = Tr::new(key.clone(), T_ACC, (id as u64) << 32); tr.wired(c, &[&k.st[..], &[cid], &k.v1, &k.v2].concat()); let n = ncoins(dm) - 25; tr.pd.p = tr.fresh(c, &coins[..n]).chunks(3).map(Fv::pack).collect(); tr.pd.replay = tc.replay.clone();
    tc.d = base::val(&tr.st); assert!(c.mode == Mode::Native || tc.cut.is_none() && tc.replay.is_empty()); let (tk, mut cc) = coset(c, id as u64, &tr.st, &coins[n..]); if let Some(v) = tc.c { assert!(c.mode == Mode::Native); cc = c.digest(&v); } tc.c = Some(base::val(&cc)); tr.st = cc; let (u, v) = tc.cut.unwrap_or((0, tk.len())); tr.wired(c, &tk[u..v]);
    let cl = [Cl { lane: Lane::Zero, row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy: 0 },
        Cl { lane: Lane::Zero, row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, vec![c.cf(F::ONE)]), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(1, m2)], copy: 0 }];
    let acc = accumulate(c, r.mini[id].as_deref().filter(|_| live), dm, &mut tr, &cl); tc.gap = tr.pd.real.pop().unwrap(); (tc.sent, tc.real) = (tr.pd.sent, tr.pd.real);
    let (k, ht) = (c.ck(id as u64), c.ck(1)); let h = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), W(&root), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: base::val(&root), acc: acc.iter().map(|x| x.v()).collect(), id, height: 1 } }
/// view: every finishing input in an injective encoding. Fold coins hash fresh bits, seed, registry, program, attempt, inner proof and view; the prover then adds statement and witness.
pub fn wrap(r: &Registry, id: usize, a: &Agg, fin: &Finish, view: &[u64], seed: &Dg) -> Option<Agg> { use std::io::Read; let (ci, (nd, dm)) = (r.c[id].as_ref()?, r.node[id].as_ref()?); let n = proof_len(r.c[nd.ch[0]].as_ref()?); if a.id != nd.ch[0] || a.proof.len() < n.0 || a.proof.len() > n.1 { return None; }
    for t in 0..4 { let mut os = [0u8; 32]; std::fs::File::open("/dev/urandom").unwrap().read_exact(&mut os).unwrap();
        let v = [&base::words(&os)[..], &build_id(), &r.key, &ci.own, &[id as u64, a.id as u64, t, a.proof.len() as u64, view.len() as u64], &a.proof, view].concat();
        let k = v.chunks(8).enumerate().fold(*seed, |k, (i, c)| h(tweak(T_PRG, 4, 1, i as u64), &k, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))));
        let mut c = Cx::new(Mode::Witness, &ci.sh); let mut o = build_wrap(&mut c, r, true, id, a, Some(fin), &prg(&k, 3, ncoins(*dm)), &mut Trace::default()); if !c.ok || !decide(r.mini[id].as_ref()?, *dm, &o.acc) { return None; }
        if let Some(p) = prove(ci, &r.key, c.finish().0, &h(tweak(T_PRG, 4, 2, 0), &k, &[0; 8]), false) { o.proof = p; return Some(o); } } None }
#[derive(Clone)] pub struct Registry { /** per wrap id: block matrices and its inner circuit */ pub mini: Vec<Option<Box<Registry>>>, pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count>, pub regs: Vec<std::sync::Arc<Region>>, /** if not empty, the matrices of c in a form that is faster to evaluate */ pub packed: std::sync::Arc<Vec<(usize, prover::packed::Packed)>> }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Agg { pub proof: Vec<u64>, pub stmt: Dg, pub acc: Vec<u64>, pub id: usize, pub height: u64 }
/// The prover's free choices in a node. join: one word per inner node of the balanced tree, bottom level first.
#[derive(Clone, Default)] pub struct Hints { pub height: u64, pub join: Vec<u64>, pub toll_on: u64, pub toll: (Dg, u64), pub trims: Vec<Trim>, pub pick: Option<Vec<u64>>, pub force: bool, pub key: Option<Dg> }
pub const TRIM_DEPTH: usize = 14; pub const IDS: usize = 256;
include!("accumulate.rs"); include!("bridge.rs");
/// X = H_agg([id, level] || reg || root || acc); the id fixes the length
fn header(c: &mut Cx, a: &[base::A]) -> (Vec<Kv>, Dv) { base::hchain_in(c, "agg", base::D_AGG, a) }
pub fn distinct(c: &[Option<Circuit>]) { for a in c.iter().flatten() { assert!(a.sh.dom & 128 == 0); for b in c.iter().flatten() { assert!(a.sh == b.sh && a.reg.as_ref().map(|q| q.dg) == b.reg.as_ref().map(|q| q.dg) || a.sh.sid() != b.sh.sid(), "shape id clash"); } } }
fn trim(c: &mut Cx, cur: &Dv, w: &Trim) -> Dv { let (on, r) = (bit(c, "trim.on.bit", w.on), bit(c, "trim.keep.bit", w.right)); let (lf, t, sn) = (c.ck(LF), c.ck(T_JOIN), c.cd(&base::kdom("sn")));
    let (iv, mut old) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&sn[i]) } else if i < 8 { In::New(w.a[i - 4]) } else { In::New(w.b[i - 8]) }));
    let d = |v: &[Kv]| -> Dv { std::array::from_fn(|i| v[i].clone()) }; let mut new = seld(c, &r, &d(&iv[4..]), &d(&iv[8..]));
    for l in 0..TRIM_DEPTH { let s = w.path.get(l).cloned().unwrap_or(Step { key: base::val(&sn), ..Default::default() }); let (on, tl, r) = (bit(c, "trim.step.bit", s.on), bit(c, "trim.toll.bit", s.toll), bit(c, "trim.side.bit", s.right));
        chk(c, "trim.toll.side", |c| c.enforce(tl.f(), r.f(), &Fv::default())); let mut t = c.ck(T_JOIN); t.acc_bit(&tl, T_JOIN ^ T_TOLL); let e = c.ck(12).xor(&r.scale(60));
        let slot = |i: usize, x: &Dv, p: usize| In::New(if let Some(m) = s.raw { m[p][i - 4] } else if i as u64 / 4 == 1 + s.right { x[i % 4].v() } else { s.sib[i % 4] });
        let (a, o) = c.compress(&t, &lf, &std::array::from_fn(|i| if i < 4 { In::New(s.key[i]) } else { slot(i, &old, 0) }), Some((&old, e.clone())));
        let (b, n) = c.compress(&t, &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&a[i]) } else { slot(i, &new, 1) }), Some((&new, e)));
        chk(c, "trim.key", |c| { let g = base::not(c, &tl); eq_if(c, &g, &a[..4], &sn) });
        // one slot holds the running value, so the sum of both slots minus it is the sibling
        chk(c, "trim.sibling", |c| for i in 0..4 { c.eqk(&a[4 + i].xor(&a[8 + i]).xor(&old[i]), &b[4 + i].xor(&b[8 + i]).xor(&new[i])); });
        old = seld(c, &on, &old, &o); new = seld(c, &on, &new, &n); }
    chk(c, "trim.root", |c| eq_if(c, &on, &old, cur)); seld(c, &on, cur, &new) }
pub fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg], hi: &Hints) -> Agg { build_as(c, r, live, id, ch, hi, None) }
/// With sx: the bridge circuit over the single child of node id (own fold tag 255, no header).
pub fn build_as(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg], hi: &Hints, sx: Option<&mut Star>) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); if nd.app.is_some() { return build_wrap(c, r, false, id, ch[0], None, &vec![0; ncoins(dm)], &mut Trace::default()); } let inner = |i: usize| r.node[i].as_ref().and_then(|x| x.0.app.as_ref().map(|_| x.0.ch[0])); let cd = r.node[nd.ch[0]].as_ref().map(|x| x.1); assert_eq!(ch.len(), nd.k);
    if nd.k > 1 && c.mode != Mode::Native { c.parallel(106 + 4 * nd.k, nd.k); }
    let key = c.digest(&r.key); let (mut cl, mut bind, mut v2, mut st) = (vec![], vec![], vec![], vec![]); let ht = c.word(hi.height); chk(c, "agg.level.range", |c| { if nd.levels > 0 { let s = c.ck(nd.levels as u64); return member(c, &ht, &s); } let (a, b) = (c.ck(nd.lv.0), c.ck(nd.lv.1)); for (x, y) in [(&ht, &a), (&b, &ht)] { let l = c.less(&[x.clone()], &[y.clone()]); c.eqk(&l, &Kv::default()); } });
    for (copy, a) in ch.iter().enumerate() { c.copy(copy, |c| { let ci = r.c[a.id].as_ref().unwrap(); let one = c.ck(1);
        // after the first nonzero word all are zero, and the sum is 1: one-hot
        let s: Vec<Kv> = if nd.ch.len() == 1 { vec![one.clone()] } else { let mut run = Kv::default();
            let s = nd.ch.iter().enumerate().map(|(j, i)| { let b = c.word(hi.pick.as_ref().map_or((*i == a.id) as u64, |p| p[j])); if j > 0 { chk(c, "agg.pick.one", |c| c.enforce(run.f(), b.f(), &Fv::default())); } run = run.xor(&b); b }).collect();
            chk(c, "agg.pick.some", |c| c.eqk(&run, &one)); s };
        let mix = |f: &dyn Fn(usize) -> u64| { let mut o = Kv::default(); for (b, i) in s.iter().zip(&nd.ch) { o.acc_bit(b, f(*i)); } o };
        let (cid, hc) = (mix(&|i| i as u64), if cd.is_some() { c.word(a.height) } else { Kv::default() });
        let k = if let Some(Dims { ng, ib, nb, nl }) = cd {
            chk(c, "agg.level.child", |c| { if nd.levels > 0 { return member(c, &hc, &mix(&|i| r.node[i].as_ref().unwrap().0.levels as u64)); } let lv = |i: usize| r.node[i].as_ref().unwrap().0.lv; for (x, y) in [(hc.clone(), mix(&|i| lv(i).0)), (mix(&|i| lv(i).1), hc.clone())] { let l = c.less(&[x], &[y]); c.eqk(&l, &Kv::default()); } });
            chk(c, "agg.level.less", |c| { let l = c.less(&[hc.clone()], &[ht.clone()]); c.eqk(&l, &one); });
            let (w, h) = header(c, &[W(&[cid.clone(), hc.clone()]), N(&hi.key.unwrap_or(r.key)), N(&a.stmt), N(&a.acc)]); chk(c, "agg.key", |c| for i in 0..4 { c.eqk(&w[2 + i], &key[i]); }); let w = &w[6..]; let p: Vec<Fv> = w[4..].chunks(3).map(Fv::pack).collect(); let (o, (pl, p)) = (ng + nb + 8, p.split_at(nl));
            st.push(std::array::from_fn(|i| w[i].clone()));
            let e = inner(a.id); if let Some(e) = e { assert!(dm.ng >= ng && ng >= 14 && dm.nb >= nb && nb <= 12 && e > 0 && e < 1 << dm.ib); } cl.push(Cl { lane: if e.is_some() { Lane::Zero } else { Lane::Eq(pl.to_vec()) }, row: Row::Eq(p[..ng].to_vec()), sel: if let Some(e) = e { Sel::Two(p[o..o + 6].to_vec(), (0..dm.ib).map(|b| mix(&|i| (inner(i).unwrap() >> b & 1) as u64).f().clone()).collect(), e) } else { Sel::Eq(p[o..o + 5 + ib].to_vec()) }, blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..o].to_vec(), v: p[o + 5 + ib].clone(), mv: vec![], copy });
            let x = [h[0].clone(), h[1].clone(), h[2].clone(), h[3].clone(), cid.clone(), hc.clone(), Kv::default()]; verify_in(c, ci, key.clone(), &x, &a.proof) }
        else { let d = c.digest(&a.stmt);
            st.push(d.clone()); verify_in(c, ci, key.clone(), &std::array::from_fn(|i| if i < 4 { d[i].clone() } else if i == 4 { cid.clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.push(cid.xor(&hc.scale(256))); bind.extend(k.v1.clone()); v2.extend(k.v2.clone());
        cl.push(Cl { lane: Lane::Zero, row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { lane: Lane::Zero, row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2)], copy });
        if let Some(q) = k.reg { let n = r.regs.iter().position(|x| x.dg == ci.reg.as_ref().unwrap().dg).unwrap(); v2.extend(q.v.clone()); let mut s = vec![Fv::default(); 4 * n + 4]; s.extend([k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)]);
            cl.push(Cl { lane: Lane::Reg(k.rl[8..].to_vec(), n, q.a, q.g), row: Row::Eq(q.x), sel: Sel::Tab(s, vec![]), blk: q.y[8..].to_vec(), word: q.y[..8].to_vec(), v: Fv::pack(&q.v), mv: vec![], copy });
            if let Some((l, x, v)) = q.xl { v2.extend(v.clone()); let mut s = vec![Fv::default(); 4 * n + 7]; s.push(c.cf(F::ONE)); cl.push(Cl { lane: Lane::X([&l, &k.rl[8..]].concat()), row: Row::Eq(x), sel: Sel::Tab(s, vec![]), blk: q.y[8..].to_vec(), word: q.y[..8].to_vec(), v: Fv::pack(&v), mv: vec![], copy }); } } }); }
    let mut tr = Tr::new(key.clone(), T_ACC, (if sx.is_some() { 255 } else { id as u64 } | nd.sh.dom & 0xf00) << 32); bind.extend(v2); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl);
    if let Some(s) = sx { assert!(nd.k == 1 && r.c[255].is_none()); let z = Kv::default(); for w in [&key[..], &st[0], &[z]].concat().chunks(3) { s.pubs.push(Fv::pack(w)); } star(c, r, live, dm, &mut tr, &acc, s); return Agg::default(); }
    let (z, mut n): (Dv, usize) = (c.cd(&base::kdom("sn")), 0);
    while st.len() > 1 { st = st.chunks(2).map(|p: &[Dv]| { if nd.levels > 0 { return c.hw(T_JOIN, &[&z[..], &p[0], &p[1]].concat()); } let b = bit(c, "agg.join.bit", *hi.join.get(n).unwrap_or(&0)); n += 1; let j = c.hw(T_JOIN, &[&z[..], &p[0], &p[1]].concat()); seld(c, &b, &p[0], &j) }).collect(); }
    let mut cur = st.pop().unwrap(); for i in 0..nd.trims { cur = trim(c, &cur, &hi.trims.get(i).cloned().unwrap_or_default()); }
    if nd.toll { let t = c.ck(T_TOLL); let x = c.h(&t, &std::array::from_fn(|i| match i { 0..=3 => In::New(hi.toll.0[i]), 4..=7 => In::Wire(&cur[i - 4]), 8 => In::New(hi.toll.1), 9 => In::Wire(&ht), _ => In::Zero })).1;
    let b = bit(c, "agg.toll.bit", hi.toll_on); cur = seld(c, &b, &cur, &x); }
    let k = c.ck(id as u64); let h = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), W(&cur), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: base::val(&cur), acc: acc.iter().map(|x| x.v()).collect(), id, height: ht.v() } }
/// Ids start at 1. Every id a node can pick is a real circuit inside its accumulator's range.
pub fn registry(leaves: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { mini: vec![None; IDS], c: vec![None; IDS], node: vec![None; IDS], key: [0; 4], n: vec![Count::default(); IDS], regs: vec![], packed: Default::default() };
    for (i, c) in leaves { assert!(i > 0 && r.c[i].is_none() && c.id == i as u64 && (!c.sh.zk || c.sh.ns == 8) && r.c.iter().flatten().all(|o| o.vk != c.vk)); if let Some(q) = &c.reg { if r.regs.iter().all(|x| x.dg != q.dg) { r.regs.push(q.clone()); } } r.c[i] = Some(c); } for q in nodes.iter().filter_map(|n| n.1.app.as_ref()?.reg.as_ref()) { if r.regs.iter().all(|x| x.dg != q.dg) { r.regs.push(q.clone()); } } assert!(r.regs.len() < 8); let s = r.regs.iter().map(|q| q.s).max().unwrap_or(0); for (i, n) in &nodes { assert!(*i > 0 && r.c[*i].is_none()); r.c[*i] = Some(Circuit { reg: n.app.as_ref().and_then(|a| a.reg.clone()), ..Circuit::empty(&n.sh) }); }
    for (i, n) in &nodes { if n.app.is_some() { let e = r.c[n.ch[0]].clone().unwrap(); assert!(n.k == 1 && n.ch.len() == 1 && n.lv == (1, 1) && n.sh.zk && n.sh.ns == 8 && e.sh.zk && e.reg.is_none() && nodes.iter().all(|m| m.0 != n.ch[0] && (!m.1.ch.contains(i) || n.ch[0] < 1 << m.1.ib && m.1.ch.iter().all(|j| nodes.iter().any(|q| q.0 == *j && q.1.app.is_some())))));
            r.node[*i] = Some((n.clone(), { let nb = nodes.iter().filter(|m| m.1.app.is_some()).map(|m| r.c[m.1.ch[0]].as_ref().unwrap().sh.nb).max().unwrap(); Dims { ng: (nb + 2).max(14), ib: 1, nb, nl: 0 } })); r.mini[*i] = Some(Box::new(Registry { mini: vec![], c: vec![None, Some(e)], node: vec![], key: [0; 4], n: vec![], regs: vec![], packed: Default::default() })); continue; } let nb = r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap().max(s); r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14).max(8 + s).max(r.regs.iter().filter_map(|q| q.x.as_ref()).map(|x| x.e() + 2).max().unwrap_or(0)), ib: n.ib, nb, nl: if s > 0 { 12 } else { 0 } })); }
    for (i, n) in &nodes { let cd = r.node[n.ch[0]].as_ref().map(|x| x.1); assert!(cd.map_or(0, |d| d.ib) <= n.ib && n.sh.zk == n.app.is_some() && n.lv.0 >= 1 && n.lv.1 < 16 && n.k.is_power_of_two() && (n.k == 1 || n.trims == 0));
        for (p, j) in n.ch.iter().enumerate() { assert!(*j < 1 << n.ib && !n.ch[..p].contains(j) && r.c[*j].as_ref().unwrap().sh == r.c[n.ch[0]].as_ref().unwrap().sh && r.c[*j].as_ref().unwrap().reg.as_ref().map(|q| q.dg) == r.c[n.ch[0]].as_ref().unwrap().reg.as_ref().map(|q| q.dg) && cd == r.node[*j].as_ref().map(|x| x.1)); }
        let d = Agg { acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: n.ch[0], ..Default::default() };
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k], &Hints::default()); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    base::failed();
    distinct(&r.c); let mut w = vec![]; // vk digests shape and matrices
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { w.push(i as u64); w.extend(c.vk); w.extend(r.node[i].as_ref().map_or([0; 4], |(n, _)| [n.lv.0, n.lv.1, n.k as u64, n.ib as u64])); } }
    w.extend(r.regs.iter().flat_map(|q| q.dg)); if s > 0 { w.push(r.regs.len() as u64); } r.key = if nodes.iter().any(|n| n.1.levels > 0) { r.packed = r.c.iter().enumerate().filter_map(|(i, c)| Some((i, prover::packed::Packed::new(c.as_ref()?)))).collect::<Vec<_>>().into(); digest(&r) } else { base::b2("pqreg", &base::bytes(&w)) }; for c in r.c.iter_mut().flatten() { c.vk = r.key; } r }
/// reg = B2("reg"; gen, table, proof parameters, M): the matrices entry by entry, with repeated rows written out.
pub fn digest(r: &Registry) -> Dg { assert!(r.regs.is_empty()); let mut h = base::B2::new("reg"); let generation = r.c.iter().flatten().map(|c| c.sh.dom >> 8 & 15).max().unwrap(); h.put(&[generation, r.c.iter().flatten().count() as u64]);
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { assert!(c.sh.dom >> 8 & 15 == generation && c.alt.is_empty()); let e = c.sh.encode();
        let (lv, k, ch) = r.node[i].as_ref().map_or((1, 0, vec![]), |(n, _)| (n.levels as u64, n.k as u64, n.ch.iter().map(|x| *x as u64).collect()));
        h.put(&[i as u64, c.sh.dom & 15, lv, k, ch.len() as u64, e.len() as u64]); h.put(&ch); h.put(&e); } }
    let m = mats(); for k in 0..3 { h.put(&[m.col[k].len() as u64]); for (row, w) in m.ptr[k].windows(2).enumerate() { for col in &m.col[k][w[0] as usize..w[1] as usize] { h.put(&[(row as u64) << 32 | *col as u64]); } } }
    for c in r.c.iter().flatten() { for s in 0..NS { let (rep, top) = (&c.rep[s], &c.top[s]); h.put(&[((rep.ent.len() << c.kb) + top.ent.len()) as u64]);
        for n in 0..rep.ptr.len() { for copy in 0..1u64 << c.kb { for e in rep.row(n) { let col = e.0 as u64 + if e.0 as usize >> 8 >= c.tb { 256 * copy } else { 0 }; h.put(&[((n as u64) << c.kb | copy) << 32 | col, e.1.0[0], e.1.0[1], e.1.0[2]]); } } }
        for n in 0..top.ptr.len() { for e in top.row(n) { h.put(&[((c.base(s) + n) as u64) << 32 | e.0 as u64, e.1.0[0], e.1.0[1], e.1.0[2]]); } } } } h.end() }
pub fn aggregate(r: &Registry, id: usize, ch: &[&Agg], hi: &Hints) -> Option<Agg> { let ci = r.c[id].as_ref()?; let nd = &r.node[id].as_ref()?.0; if nd.app.is_some() { return None; } let al = 3 * r.node[nd.ch[0]].as_ref().map_or(0, |x| x.1.len());
    if hi.height > 15 || ch.iter().any(|a| a.acc.len() != al || !matches!(r.c.get(a.id), Some(Some(_))) || !(hi.force || nd.ch.contains(&a.id))) { return None; }
    let mut c = Cx::new(Mode::Witness, &ci.sh); let mut a = build(&mut c, r, true, id, ch, hi); if !c.ok && !hi.force { return None; } a.proof = prove_dbg(ci, &r.key, c.finish().0, &[0; 4], false, &mut Dbg::default())?; Some(a) }
/// Least and greatest proof length in words.
pub fn proof_len(ci: &Circuit) -> (usize, usize) { let sh = &ci.sh; let (f0, nl) = (fmt(sh, 0), sh.lv.len()); let (mut n, mut x) = (if sh.ns > 0 { 3 + f0.w + f0.ns } else { 4 } + 3 * (131 + 2 * sh.lanes + 5 * sh.zk as usize) + 6 * (20 + sh.ng() + sh.k0() + sh.nb * ci.reg.is_some() as usize) + ci.reg.as_ref().and_then(|q| q.x.as_ref()).map_or(0, |x| 3 * (13 * x.e() + 51 - 2 * x.e().min(sh.ng()))), 0);
    for (l, v) in sh.lv.iter().enumerate() { let f = fmt(sh, l); let tr = if f.bin { 0 } else { v.d / 3 }; x += 4 * tr * v.t;
        n += if l + 1 < nl { 8 + 6 * sh.lv[l + 1].k } else { 1 + 3 * sh.nfin + 6 * sh.m(l) } + v.t * (f.total() - f.zero + 4 * v.d); } (n, n + x) }
pub fn verify_agg(r: &Registry, a: &Agg) -> bool { let Some(Some(ci)) = r.c.get(a.id) else { return false };
    let n = proof_len(ci); if a.proof.len() < n.0 || a.proof.len() > n.1 { return false; }
    let Some((nd, d)) = &r.node[a.id] else { let s = a.stmt; return need("stamp.inner", r.node.iter().flatten().all(|n| n.0.app.is_none() || n.0.ch[0] != a.id)) && need("stamp.leaf.form", a.height == 0 && a.acc.is_empty()) && need("stamp.proof", verify(ci, &[1, s[0], s[1], s[2], s[3], a.id as u64, 0, 0], &a.proof).0) };
    if !need("stamp.level", nd.allows(a.height)) || a.height > 15 || a.acc.len() != 3 * d.len() { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let h = header(&mut c, &[N(&[a.id as u64, a.height]), N(&r.key), N(&a.stmt), N(&a.acc)]).1;
    let x = std::array::from_fn(|i| if i < 4 { h[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
    verify_in(&mut c, ci, key, &x, &a.proof); need("stamp.proof", c.ok) && need("stamp.decide", decide(r.mini[a.id].as_deref().unwrap_or(r), *d, &a.acc)) }
