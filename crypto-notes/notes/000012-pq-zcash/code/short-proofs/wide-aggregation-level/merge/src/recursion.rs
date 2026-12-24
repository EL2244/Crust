//! Merge circuits of the registry design: k children chosen privately among circuits of one shape; the statement is the root of a complete tree over theirs.
//! As in shared/blake3-proof/stamp, with the carry block in slots 3 to 5 of id 0.
use crate::tree::*; use base::{chk, need, A::{N, W}};
use prover::circuit::*; use prover::field::*; use prover::hash::*; use prover::prove::*; use prover::verify::*;
use rayon::prelude::*;
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize }
impl Dims { pub fn len(&self) -> usize { self.ng + 5 + self.ib + self.nb + 9 } }
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub ch: Vec<usize>, pub lv: (u64, u64) }
pub struct Registry { pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count> }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Agg { pub proof: Vec<u64>, pub stmt: Dg, pub acc: Vec<u64>, pub id: usize, pub height: u64 }
/// The height of the new proof; the rest is for tests.
#[derive(Clone, Default)] pub struct Hints { pub height: u64, pub pick: Option<Vec<u64>>, pub force: bool, pub key: Option<Dg> }
pub const IB: usize = 8; pub const IDS: usize = 1 << IB;
include!("accumulate.rs");
/// X = H_agg([id, level] || reg || root || acc); the id fixes the length
fn header(c: &mut Cx, a: &[base::A]) -> (Vec<Kv>, Dv) { base::hchain_in(c, "agg", base::D_AGG, a) }
pub fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg], hi: &Hints) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); let cd = r.node[nd.ch[0]].as_ref().map(|x| x.1); assert_eq!(ch.len(), nd.k);
    if nd.k > 1 && c.mode != Mode::Native { c.parallel(106 + 4 * nd.k, nd.k); }
    let key = c.digest(&r.key); let (mut cl, mut bind, mut v2, mut st) = (vec![], vec![], vec![], vec![]); let ht = c.word(hi.height); chk(c, "agg.level.range", |c| { let (a, b) = (c.ck(nd.lv.0), c.ck(nd.lv.1)); for (x, y) in [(&ht, &a), (&b, &ht)] { let l = c.less(&[x.clone()], &[y.clone()]); c.eqk(&l, &Kv::default()); } });
    for (copy, a) in ch.iter().enumerate() { c.copy(copy, |c| { let ci = r.c[a.id].as_ref().unwrap(); let one = c.ck(1);
        // after the first nonzero word all are zero, and the sum is 1: one-hot
        let s: Vec<Kv> = if nd.ch.len() == 1 { vec![one.clone()] } else { let mut run = Kv::default();
            let s = nd.ch.iter().enumerate().map(|(j, i)| { let b = c.word(hi.pick.as_ref().map_or((*i == a.id) as u64, |p| p[j])); if j > 0 { chk(c, "agg.pick.one", |c| c.enforce(run.f(), b.f(), &Fv::default())); } run = run.xor(&b); b }).collect();
            chk(c, "agg.pick.some", |c| c.eqk(&run, &one)); s };
        let mix = |f: &dyn Fn(usize) -> u64| { let mut o = Kv::default(); for (b, i) in s.iter().zip(&nd.ch) { o.acc_bit(b, f(*i)); } o };
        let (cid, hc) = (mix(&|i| i as u64), if cd.is_some() { c.word(a.height) } else { Kv::default() });
        let k = if let Some(Dims { ng, ib, nb }) = cd {
            chk(c, "agg.level.child", |c| { let lv = |i: usize| r.node[i].as_ref().unwrap().0.lv; for (x, y) in [(hc.clone(), mix(&|i| lv(i).0)), (mix(&|i| lv(i).1), hc.clone())] { let l = c.less(&[x], &[y]); c.eqk(&l, &Kv::default()); } });
            chk(c, "agg.level.less", |c| { let l = c.less(&[hc.clone()], &[ht.clone()]); c.eqk(&l, &one); });
            let (w, h) = header(c, &[W(&[cid.clone(), hc.clone()]), N(&hi.key.unwrap_or(r.key)), N(&a.stmt), N(&a.acc)]); chk(c, "agg.key", |c| for i in 0..4 { c.eqk(&w[2 + i], &key[i]); }); let w = &w[6..]; let p: Vec<Fv> = w[4..].chunks(3).map(Fv::pack).collect(); let o = ng + nb + 8;
            st.push(std::array::from_fn(|i| w[i].clone()));
            cl.push(Cl { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[o..o + 5 + ib].to_vec()), blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..o].to_vec(), v: p[o + 5 + ib].clone(), mv: vec![], copy });
            let x = [h[0].clone(), h[1].clone(), h[2].clone(), h[3].clone(), cid.clone(), hc.clone(), Kv::default()]; verify_in(c, ci, key.clone(), &x, &a.proof) }
        else { let d = c.digest(&a.stmt);
            st.push(d.clone()); verify_in(c, ci, key.clone(), &std::array::from_fn(|i| if i < 4 { d[i].clone() } else if i == 4 { cid.clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.push(cid.xor(&hc.scale(256))); bind.extend(k.v1.clone()); v2.extend(k.v2.clone());
        cl.push(Cl { row: if ci.sh.wide() { Row::Eq(k.xw) } else { Row::Skip(k.xw, k.z, k.s6) }, sel: Sel::Tab([vec![Fv::default(); 3 * ci.sh.wide() as usize], vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)]].concat(), vec![]), blk: k.rb, word: k.rl, v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2.id(a.id))], copy }); }); }
    let mut tr = Tr::new(key.clone(), T_ACC, (id as u64 | nd.sh.dom & 0xf00) << 32, &Kv::default()); bind.extend(v2); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl);
    let z = c.cd(&base::kdom("sn"));
    while st.len() > 1 { st = st.chunks(2).map(|p: &[Dv]| c.hw(T_JOIN, &[&z[..], &p[0], &p[1]].concat())).collect(); }
    let cur = st.pop().unwrap();
    let k = c.ck(id as u64); let h = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), W(&cur), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: base::val(&cur), acc: acc.iter().map(|x| x.v()).collect(), id, height: ht.v() } }
/// Ids start at 1. Every id that a node can pick is a real circuit.
pub fn registry(leaves: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { c: vec![None; IDS], node: vec![None; IDS], key: [0; 4], n: vec![Count::default(); IDS] };
    for (i, c) in leaves { assert!(i > 0 && r.c[i].is_none() && c.id == i as u64 && c.sh.zk && r.c.iter().flatten().all(|o| o.vk != c.vk)); r.c[i] = Some(c); } for (i, n) in &nodes { assert!(*i > 0 && r.c[*i].is_none()); r.c[*i] = Some(Circuit::empty(&n.sh)); }
    for (i, n) in &nodes { let nb = r.c.iter().flatten().map(|c| c.sh.nb).max().unwrap(); r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14), ib: IB, nb })); }
    for (i, n) in &nodes { let cd = r.node[n.ch[0]].as_ref().map(|x| x.1); assert!(!n.sh.zk && n.lv.0 >= 1 && n.lv.1 < 16 && n.k.is_power_of_two());
        for (p, j) in n.ch.iter().enumerate() { assert!(!n.ch[..p].contains(j) && r.c[*j].as_ref().unwrap().sh == r.c[n.ch[0]].as_ref().unwrap().sh && cd == r.node[*j].as_ref().map(|x| x.1)); }
        let d = Agg { acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: n.ch[0], ..Default::default() };
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k], &Hints::default()); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    base::failed();
    r.key = digest(&r); for c in r.c.iter_mut().flatten() { c.vk = r.key; } r }
/// reg = B2("reg"; gen, table, proof parameters, M): the matrices entry by entry, with repeated rows written out, and those of the carry block by wide::digest.
pub fn digest(r: &Registry) -> Dg { let mut h = base::B2::new("reg"); let generation = r.c.iter().flatten().map(|c| c.sh.dom >> 8 & 15).max().unwrap(); h.put(&[generation, r.c.iter().flatten().count() as u64]);
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { assert!(c.sh.dom >> 8 & 15 == generation); let e = c.sh.encode();
        let (lv, k, ch) = r.node[i].as_ref().map_or((1, 0, vec![]), |(n, _)| ((2 << n.lv.1) - (1 << n.lv.0), n.k as u64, n.ch.iter().map(|x| *x as u64).collect()));
        h.put(&[i as u64, c.sh.dom & 15, lv, k, ch.len() as u64, e.len() as u64]); h.put(&ch); h.put(&e); } }
    let m = prover::block::mats(); h.put(prover::wide::digest()); for k in 0..3 { h.put(&[m.col[k].len() as u64]); for (row, w) in m.ptr[k].windows(2).enumerate() { for col in &m.col[k][w[0] as usize..w[1] as usize] { h.put(&[(row as u64) << 32 | *col as u64]); } } }
    for c in r.c.iter().flatten() { for s in 0..NS { let (rep, top) = (&c.rep[s], &c.top[s]); h.put(&[((rep.ent.len() << c.kb) + top.ent.len()) as u64]);
        for n in 0..rep.ptr.len() { for copy in 0..1u64 << c.kb { for e in rep.row(n) { let col = e.0 as u64 + if e.0 as usize >> 8 >= c.tb { 256 * copy } else { 0 }; h.put(&[((n as u64) << c.kb | copy) << 32 | col, e.1.0[0], e.1.0[1], e.1.0[2]]); } } }
        for n in 0..top.ptr.len() { for e in top.row(n) { h.put(&[((c.base(s) + n) as u64) << 32 | e.0 as u64, e.1.0[0], e.1.0[1], e.1.0[2]]); } } } } h.end() }
pub fn aggregate(r: &Registry, id: usize, ch: &[&Agg], hi: &Hints) -> Option<Agg> { let ci = r.c[id].as_ref()?; let nd = &r.node[id].as_ref()?.0; let al = 3 * nd.ch.first().and_then(|i| r.node[*i].as_ref()).map_or(0, |x| x.1.len());
    if hi.height > 15 || ch.iter().any(|a| a.acc.len() != al || !matches!(r.c.get(a.id), Some(Some(_))) || !(hi.force || nd.ch.contains(&a.id))) { return None; }
    let mut c = if ci.sh.wide() { Cx::compact(&ci.sh, ci.cache.1.lock().unwrap().pop().unwrap_or_default()) } else { Cx::new(Mode::Witness, &ci.sh) }; let mut a = build(&mut c, r, true, id, ch, hi); if !c.ok && !hi.force { return None; } a.proof = force(ci, &r.key, c.finish().0, None)?; Some(a) }
/// Least proof length in words; a ternary path is longer by a digest wherever it avoids the two-child node.
pub fn min_len(sh: &Shape) -> usize { let n = sh.lv.len(); let front = if sh.wide() { 3 * (2 * (sh.ng() + 3) + 772 + 3 * (sh.nb + 4) + 5) } else { 3 * (63 + 2 * (sh.ng() + 6) + 4 + 5 * sh.zk as usize) };
    4 + sh.nkey() + front + 6 * sh.lanes + 6 * (14 + sh.k0()) + 192 + sh.lv.iter().enumerate().map(|(l, v)| v.t * (fmt(sh, l).total() + 4 * v.d) + if l + 1 < n { 8 + 6 * sh.lv[l + 1].k } else { 1 + 3 * sh.nfin + 6 * sh.m(l) }).sum::<usize>() }
pub fn verify_agg(r: &Registry, a: &Agg) -> bool { let Some(Some(ci)) = r.c.get(a.id) else { return false };
    if a.proof.len() < min_len(&ci.sh) { return false; }
    let Some((nd, d)) = &r.node[a.id] else { let s = a.stmt; return need("stamp.leaf.form", a.height == 0 && a.acc.is_empty()) && need("stamp.proof", verify(ci, &[1, s[0], s[1], s[2], s[3], a.id as u64, 0, 0], &a.proof).0) };
    if !need("stamp.level", nd.lv.0 <= a.height && a.height <= nd.lv.1) || a.height > 15 || a.acc.len() != 3 * d.len() { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let h = header(&mut c, &[N(&[a.id as u64, a.height]), N(&r.key), N(&a.stmt), N(&a.acc)]).1;
    let x = std::array::from_fn(|i| if i < 4 { h[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
    verify_in(&mut c, ci, key, &x, &a.proof); need("stamp.proof", c.ok) && need("stamp.decide", decide(r, *d, &a.acc)) }
