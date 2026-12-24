//! Combination circuits: verify k children and merge their payloads.
use crate::shard::*; use base::{bit, chk, need};
use prover::block::*; use prover::circuit::*; use prover::field::*; use prover::hash::*; use prover::prove::*; use prover::verify::*;
use rayon::prelude::*;
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize }
impl Dims { pub fn len(&self) -> usize { self.ng + 5 + self.ib + self.nb + 9 } }
/// children have id ch, or ch + a private bit when two
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub ch: usize, pub two: bool, pub ib: usize }
pub struct Registry { pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count> }
#[derive(Clone, Default)] pub struct Agg { pub proof: Vec<u64>, pub pay: Vec<u64>, pub acc: Vec<u64>, pub id: usize, pub height: u64 }
include!("accumulate.rs");
fn header(c: &mut Cx, a: &[base::A]) -> (Vec<Kv>, Dv) { base::hchain_in(c, "cagg", base::D_CERT + 1, a) }
use base::A::{N, W};
pub fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg], on: &[u64], height: u64) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); let cd = r.node[nd.ch].as_ref().map(|x| x.1);
    let key = c.digest(&r.key); let (mut cl, mut bind, mut v2, mut ps) = (vec![], vec![], vec![], vec![]); let ht = c.word(height); chk(c, "comb.height.range", |c| { c.bits(&ht, 0, 4); }); let (copy, one) = (0, c.ck(1));
    for a in ch { let ci = r.c[a.id].as_ref().unwrap(); let b = if nd.two { bit(c, "comb.pick.bit", (a.id ^ nd.ch) as u64) } else { Kv::default() };
        let hc = if cd.is_some() { c.word(a.height) } else { Kv::default() }; chk(c, "comb.height.less", |c| { let l = c.less(&[hc.clone()], &[ht.clone()]); c.eqk(&l, &one); });
        if cd.is_some() { chk(c, "comb.height.node", |c| { c.div(one.f(), hc.f()); }); }
        let cid = b.xor(&c.ck(nd.ch as u64));
        let k = if let Some(Dims { ng, ib, nb }) = cd { let (w, h) = header(c, &[W(&[cid.clone(), hc.clone()]), N(&base::hint("key", &r.key)), N(&a.pay), N(&a.acc)]); let w = &w[2..]; chk(c, "comb.key", |c| for i in 0..4 { c.eqk(&w[i], &key[i]); });
            let p: Vec<Fv> = w[4 + PAY..].chunks(3).map(Fv::pack).collect(); let o = ng + nb + 8; ps.push(w[4..4 + PAY].to_vec());
            cl.push(Cl { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[o..o + 5 + ib].to_vec()), blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..o].to_vec(), v: p[o + 5 + ib].clone(), mv: vec![], copy });
            let x = [h[0].clone(), h[1].clone(), h[2].clone(), h[3].clone(), cid.clone(), hc.clone(), Kv::default()]; verify_in(c, ci, key.clone(), &x, &a.proof) }
        else { let (w, d) = base::hchain_in(c, "cpay", base::D_CERT, &[base::A::N(&a.pay)]); ps.push(w); let vk = c.cd(&ci.vk); verify_in(c, ci, vk, &std::array::from_fn(|i| if i < 4 { d[i].clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|i| if i == 0 && nd.two { b.f().clone() } else { c.cf(F::k((nd.ch >> i & 1) as u64)) }).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.push(cid.xor(&hc.scale(256))); bind.extend(k.v1.clone()); v2.extend(k.v2.clone());
        cl.push(Cl { row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2)], copy }); }
    let mut tr = Tr::new(key.clone(), T_ACC + 1, (id as u64) << 32); bind.extend(v2); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl);
    let pay = combine(c, &ps, on); let k = c.ck(id as u64); let h = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), W(&pay), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], pay: pay.iter().map(|x| x.v()).collect(), acc: acc.iter().map(|x| x.v()).collect(), id, height } }
pub fn registry(leaf: Circuit, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { c: vec![None; 16], node: vec![None; 16], key: [0; 4], n: vec![Count::default(); 16] };
    r.c[1] = Some(leaf); for (i, n) in &nodes { r.c[*i] = Some(Circuit::empty(&n.sh)); }
    for (i, n) in &nodes { let nb = r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap(); r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14), ib: n.ib, nb })); }
    for (i, n) in &nodes { let cd = r.node[n.ch].as_ref().map(|x| x.1); assert!(cd.map_or(0, |d| d.ib) <= n.ib && n.ch + (n.two as usize) < 1 << n.ib && n.ch > 0);
        if n.two { assert!(n.ch % 2 == 0 && r.c[n.ch].as_ref().unwrap().sh == r.c[n.ch + 1].as_ref().unwrap().sh && cd == r.node[n.ch + 1].as_ref().map(|x| x.1)); }
        let d = Agg { pay: vec![0; PAY], acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: n.ch, ..Default::default() };
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k], &[], 0); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    base::failed(); assert!(r.c.iter().flatten().all(|a| a.sh.dom >= 128 && r.c.iter().flatten().all(|b| a.sh == b.sh || a.sh.dom != b.sh.dom))); for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { r.key = h3(tweak(T_SETUP, 14, 1, i as u64), &r.key, &c.vk, &[0; 4]); } } r }
/// on[i] = 0 replaces child i by a padding subtree; force proves whatever it is given (tests)
pub fn step(r: &Registry, id: usize, ch: &[&Agg], on: &[u64], height: u64, force: bool) -> Option<Agg> { let ci = r.c[id].as_ref()?; let mut c = Cx::new(Mode::Witness, &ci.sh); let mut a = build(&mut c, r, true, id, ch, on, height);
    base::failed(); if !c.ok && !force { return None; } a.proof = prove_dbg(ci, &r.key, c.finish().0, &[0; 4], false, &mut Dbg::default())?; Some(a) }
pub fn verify_agg(r: &Registry, a: &Agg) -> bool { let (Some(ci), Some((_, d))) = (&r.c[a.id], &r.node[a.id]) else { return false }; if a.height == 0 || a.proof.len() < 64 { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let h = header(&mut c, &[N(&[a.id as u64, a.height]), N(&r.key), N(&a.pay), N(&a.acc)]).1;
    let x = std::array::from_fn(|i| if i < 4 { h[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
    verify_in(&mut c, ci, key, &x, &a.proof); need("cert.n.proof", c.ok) && need("cert.n.decide", decide(r, *d, &a.acc)) }
