//! Aggregation circuits: k children chosen privately among circuits of one shape; the statement is the root of a tagged tree.
use crate::tree::*; use base::{bit, chk, eq_if, need, seld, A::{N, W}};
use prover::circuit::*; use prover::field::*; use prover::hash::*; use prover::prove::*; use prover::verify::*;
use rayon::prelude::*; pub use exclusion::{gadget::{Cleared, UClass}, Upd};
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Dims { pub ng: usize, pub ib: usize, pub nb: usize }
impl Dims { pub fn len(&self) -> usize { self.ng + 5 + self.ib + self.nb + 9 } }
#[derive(Clone)] pub struct Node { pub sh: Shape, pub k: usize, pub ch: Vec<usize>, pub ib: usize, pub trims: usize, pub toll: bool, pub lv: (u64, u64), /** Cleared check (c, depth) on leaf children */ pub x: Option<(usize, usize)>, /** update node: no children */ pub u: Option<UClass> }
pub struct Registry { pub c: Vec<Option<Circuit>>, pub node: Vec<Option<(Node, Dims)>>, pub key: Dg, pub n: Vec<Count>, acc0: std::sync::OnceLock<F> }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Agg { pub proof: Vec<u64>, pub stmt: Dg, pub acc: Vec<u64>, pub id: usize, pub height: u64, /** level 0 only: paths for the parent node; never encoded */ pub x: Option<Box<Cleared>> }
/// The prover's free choices in a node. join: one word per inner node of the balanced tree, bottom level first.
#[derive(Clone, Default)] pub struct Hints { pub height: u64, pub join: Vec<u64>, pub toll_on: u64, pub toll: (Dg, u64), pub trims: Vec<Trim>, pub pick: Option<Vec<u64>>, pub force: bool, pub key: Option<Dg>, pub upd: Vec<Upd> }
pub const TRIM_DEPTH: usize = 14; /** number of the registry */ pub const REG_NUMBER: u64 = GEN; pub const IDS: usize = 256;
include!("accumulate.rs");
/// X = H_agg([id, level] || reg || root || acc); the id fixes the length
fn header(c: &mut Cx, a: &[base::A]) -> (Vec<Kv>, Dv) { if base::KEYED { return base::hk_in(c, "agg", a); } let k = c.cd(&base::kdom("agg")); let v = a.iter().flat_map(|x| match x { N(w) => w.iter().map(|y| In::New(*y)).collect::<Vec<_>>(), W(w) => w.iter().map(In::Wire).collect(), base::A::Z(n) => (0..*n).map(|_| In::Zero).collect() }).collect(); c.kh(&k, v) }
pub fn distinct(c: &[Option<Circuit>]) { for a in c.iter().flatten() { assert!(a.sh.dom < 128); for b in c.iter().flatten() { assert!(a.sh == b.sh || a.sh.sid() != b.sh.sid(), "shape id clash"); } } }
fn trim(c: &mut Cx, cur: &Dv, w: &Trim) -> Dv { let (on, r) = (bit(c, "trim.on.bit", w.on), bit(c, "trim.keep.bit", w.right)); let (lf, t, sn) = (c.ck(LF), c.ck(T_JOIN), c.cd(&base::kdom("sn")));
    let (iv, mut old) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&sn[i]) } else if i < 8 { In::New(w.a[i - 4]) } else { In::New(w.b[i - 8]) }));
    let d = |v: &[Kv]| -> Dv { std::array::from_fn(|i| v[i].clone()) }; let mut new = seld(c, &r, &d(&iv[4..]), &d(&iv[8..]));
    for l in 0..TRIM_DEPTH { let s = w.path.get(l).cloned().unwrap_or(Step { key: base::val(&sn), ..Default::default() }); let (on, tl, r) = (bit(c, "trim.step.bit", s.on), bit(c, "trim.toll.bit", s.toll), bit(c, "trim.side.bit", s.right));
        chk(c, "trim.toll.side", |c| c.enforce(tl.f(), r.f(), &Fv::default())); let t = c.ck(T_JOIN).xor(&tl.scale(T_JOIN ^ T_TOLL)); let e = c.ck(12).xor(&r.scale(60));
        let slot = |i: usize, x: &Dv, p: usize| In::New(if let Some(m) = s.raw { m[p][i - 4] } else if i as u64 / 4 == 1 + s.right { x[i % 4].v() } else { s.sib[i % 4] });
        let (a, o) = c.compress(&t, &lf, &std::array::from_fn(|i| if i < 4 { In::New(s.key[i]) } else { slot(i, &old, 0) }), Some((&old, e.clone())));
        let (b, n) = c.compress(&t, &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&a[i]) } else { slot(i, &new, 1) }), Some((&new, e)));
        chk(c, "trim.key", |c| { let g = base::not(c, &tl); eq_if(c, &g, &a[..4], &sn) });
        // one slot holds the running value, so the sum of both slots minus it is the sibling
        chk(c, "trim.sibling", |c| for i in 0..4 { c.eqk(&a[4 + i].xor(&a[8 + i]).xor(&old[i]), &b[4 + i].xor(&b[8 + i]).xor(&new[i])); });
        old = seld(c, &on, &old, &o); new = seld(c, &on, &new, &n); }
    chk(c, "trim.root", |c| eq_if(c, &on, &old, cur)); seld(c, &on, cur, &new) }
fn tb(k: usize) -> usize { if k >= 32 { 116 + 4 * k } else { 140 + 4 * k } }
pub fn build(c: &mut Cx, r: &Registry, live: bool, id: usize, ch: &[&Agg], hi: &Hints) -> Agg { let (nd, dm) = r.node[id].clone().unwrap(); if let Some(u) = &nd.u { return build_u(c, r, id, u, dm, hi); } let cd = r.node[nd.ch[0]].as_ref().map(|x| x.1); assert_eq!(ch.len(), nd.k);
    if nd.k > 1 && c.mode != Mode::Native { c.parallel(tb(nd.k), nd.k); }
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
            st.push(match nd.x { Some((cc, dp)) => exclusion::gadget::cleared_in(c, cc, dp, &d, a.x.as_deref()), None => d.clone() }); verify_in(c, ci, key.clone(), &std::array::from_fn(|i| if i < 4 { d[i].clone() } else if i == 4 { cid.clone() } else { Kv::default() }), &a.proof) };
        let idb: Vec<Fv> = (0..dm.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.push(cid.xor(&hc.scale(256))); bind.extend(k.v1.clone()); v2.extend(k.v2.clone());
        cl.push(Cl { row: if ci.sh.wide() { Row::Eq(k.xw) } else { Row::Skip(k.xw, k.z, k.s6) }, sel: Sel::Tab([vec![Fv::default(); 3 * ci.sh.wide() as usize], vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)]].concat(), vec![]), blk: k.s, word: k.rl, v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2.id(a.id))], copy }); }); }
    let mut tr = if base::KEYED { Tr::keyed(c, key.clone(), prover::keyed::FOLDS, id as u64, &Kv::default()) } else { Tr::new(c, key.clone(), T_ACC, (id as u64) << 32, &Kv::default()) }; bind.extend(v2); tr.wired(c, &bind); let acc = accumulate(c, live.then_some(r), dm, &mut tr, &cl);
    let (z, mut n): (Dv, usize) = (c.cd(&base::kdom("sn")), 0);
    while st.len() > 1 { st = st.chunks(2).map(|p: &[Dv]| { let b = bit(c, "agg.join.bit", *hi.join.get(n).unwrap_or(&0)); n += 1; let j = c.hw(T_JOIN, &[&z[..], &p[0], &p[1]].concat()); seld(c, &b, &p[0], &j) }).collect(); }
    let mut cur = st.pop().unwrap(); for i in 0..nd.trims { cur = trim(c, &cur, &hi.trims.get(i).cloned().unwrap_or_default()); }
    if nd.toll { let t = c.ck(T_TOLL); let x = c.h(&t, &std::array::from_fn(|i| match i { 0..=3 => In::New(hi.toll.0[i]), 4..=7 => In::Wire(&cur[i - 4]), 8 => In::New(hi.toll.1), 9 => In::Wire(&ht), _ => In::Zero })).1;
    let b = bit(c, "agg.toll.bit", hi.toll_on); cur = seld(c, &b, &cur, &x); }
    let k = c.ck(id as u64); let h = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), W(&cur), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: base::val(&cur), acc: acc.iter().map(|x| x.v()).collect(), id, height: ht.v(), x: None } }
/// Level-1 node without children; its leaves are the digests H_U. The accumulator is the constant (0, M(0)).
fn build_u(c: &mut Cx, r: &Registry, id: usize, u: &UClass, dm: Dims, hi: &Hints) -> Agg { if c.mode != Mode::Native { c.parallel(40 + 3 * u.items(), u.k); }
    let mut st = exclusion::gadget::items_in(c, u, &hi.upd); let (z, mut n): (Dv, usize) = (c.cd(&base::kdom("sn")), 0); let l = st[st.len() - 1].clone(); st.resize(st.len().next_power_of_two(), l);
    while st.len() > 1 { st = st.chunks(2).map(|p: &[Dv]| { let b = bit(c, "agg.join.bit", *hi.join.get(n).unwrap_or(&0)); n += 1; let j = c.hw(T_JOIN, &[&z[..], &p[0], &p[1]].concat()); seld(c, &b, &p[0], &j) }).collect(); }
    let (mut acc, o) = (vec![0; 3 * dm.len() - 3], |n: usize| vec![F::ZERO; n]); acc.extend(r.acc0.get_or_init(|| prover::fast::Pv::at(&o(dm.ng), &o(8), &o(dm.nb)).all(&vec![None; IDS], &o(5 + dm.ib)).val()).0); let aw: Vec<Kv> = acc.iter().map(|x| c.ck(*x)).collect();
    let (k, ht) = (c.ck(id as u64), c.ck(1)); let h = header(c, &[W(&[k.clone(), ht.clone()]), N(&r.key), W(&st[0]), W(&aw)]).1;
    for i in 0..4 { c.public(1 + i, &h[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    Agg { proof: vec![], stmt: base::val(&st[0]), acc, id, height: 1, x: None } }
/// Ids start at 1. Every id a node can pick is a real circuit inside its accumulator's range.
pub fn registry(leaves: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> Registry { let mut r = Registry { c: vec![None; IDS], node: vec![None; IDS], key: [0; 4], n: vec![Count::default(); IDS], acc0: Default::default() };
    for (i, c) in leaves { assert!(i > 0 && r.c[i].is_none() && c.id == i as u64 && r.c.iter().flatten().all(|o| o.vk != c.vk)); r.c[i] = Some(c); } for (i, n) in &nodes { assert!(*i > 0 && r.c[*i].is_none()); r.c[*i] = Some(Circuit::empty(&n.sh)); }
    for (i, n) in &nodes { let nb = r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap(); r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14), ib: n.ib, nb })); }
    for (i, n) in &nodes { if n.u.is_some() { assert!(n.ch.is_empty() && n.lv == (1, 1)); let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &[], &Hints::default()); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; continue; } let cd = r.node[n.ch[0]].as_ref().map(|x| x.1); assert!(cd.map_or(0, |d| d.ib) <= n.ib && !n.sh.zk && n.lv.0 >= 1 && n.lv.1 < 16 && n.k.is_power_of_two() && (n.k == 1 || n.trims == 0));
        for (p, j) in n.ch.iter().enumerate() { assert!(*j < 1 << n.ib && !n.ch[..p].contains(j) && r.c[*j].as_ref().unwrap().sh == r.c[n.ch[0]].as_ref().unwrap().sh && cd == r.node[*j].as_ref().map(|x| x.1)); }
        let d = Agg { acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: n.ch[0], ..Default::default() };
        if std::env::var("STAMP_LOG").is_ok() { let mut c = Cx::native(); build(&mut c, &r, false, *i, &vec![&d; n.k], &Hints::default()); eprintln!("id {i} k {} cap {} needs {:?}", n.k, n.sh.cap(), c.n); }
        let mut c = Cx::new(Mode::Setup, &n.sh); build(&mut c, &r, false, *i, &vec![&d; n.k], &Hints::default()); r.n[*i] = c.n.clone(); r.c[*i] = c.finish().1; }
    base::failed();
    distinct(&r.c); let mut w = vec![REG_NUMBER]; w.extend(base::kdom("agg")); w.extend(prover::wide::digest()); // vk digests shape and matrices
    for (i, c) in r.c.iter().enumerate() { if let Some(c) = c { w.push(i as u64); w.extend(c.vk); w.extend(r.node[i].as_ref().map_or([0; 4], |(n, _)| [n.lv.0, n.lv.1, n.k as u64, n.ib as u64])); } }
    r.key = base::b2("pqreg", &base::bytes(&w)); for c in r.c.iter_mut().flatten() { c.vk = r.key; } r }
pub fn aggregate(r: &Registry, id: usize, ch: &[&Agg], hi: &Hints) -> Option<Agg> { let ci = r.c[id].as_ref()?; let nd = &r.node[id].as_ref()?.0; let al = 3 * nd.ch.first().and_then(|i| r.node[*i].as_ref()).map_or(0, |x| x.1.len());
    if hi.height > 15 || ch.iter().any(|a| a.acc.len() != al || !matches!(r.c.get(a.id), Some(Some(_))) || !(hi.force || nd.ch.contains(&a.id))) { return None; }
    let mut c = if ci.sh.wide() { Cx::compact(&ci.sh, ci.cache.1.lock().unwrap().pop().unwrap_or_default()) } else { Cx::new(Mode::Witness, &ci.sh) }; let mut a = build(&mut c, r, true, id, ch, hi); if !c.ok && !hi.force { return None; } a.proof = prove_dbg(ci, &r.key, c.finish().0, &[0; 4], false, &mut Dbg::default())?; Some(a) }
/// Least proof length in words; only ternary trees add to it (Shape::slack).
pub fn proof_len(sh: &Shape) -> usize { if sh.bin == 0 { return proof_len(&Shape { bin: 2, ..sh.clone() }); } static M: std::sync::Mutex<Vec<(Shape, usize)>> = std::sync::Mutex::new(vec![]); let mut m = M.lock().unwrap(); if let Some(x) = m.iter().find(|x| x.0 == *sh) { return x.1; }
    let mut c = Cx::native(); verify_in(&mut c, &Circuit::empty(sh), Default::default(), &Default::default(), &[]); let r = c.n.read; m.push((sh.clone(), r)); r }
pub fn verify_agg(r: &Registry, a: &Agg) -> bool { let Some(Some(ci)) = r.c.get(a.id) else { return false };
    if a.proof.len().wrapping_sub(proof_len(&ci.sh)) > ci.sh.slack() { return false; }
    let Some((nd, d)) = &r.node[a.id] else { let s = a.stmt; return need("stamp.leaf.form", a.height == 0 && a.acc.is_empty()) && need("stamp.proof", verify(ci, &[1, s[0], s[1], s[2], s[3], a.id as u64, 0, 0], &a.proof).0) };
    if !need("stamp.level", nd.lv.0 <= a.height && a.height <= nd.lv.1) || a.height > 15 || a.acc.len() != 3 * d.len() { return false; }
    let mut c = Cx::native(); let key = c.cd(&r.key); let h = header(&mut c, &[N(&[a.id as u64, a.height]), N(&r.key), N(&a.stmt), N(&a.acc)]).1;
    let x = std::array::from_fn(|i| if i < 4 { h[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
    verify_in(&mut c, ci, key, &x, &a.proof); need("stamp.proof", c.ok) && need("stamp.decide", decide(r, *d, &a.acc)) }
