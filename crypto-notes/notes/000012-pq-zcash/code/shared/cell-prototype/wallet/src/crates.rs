//! Differential run on the cell crates: every witness goes through cell's circuit, every final chain through cell's ledger.
//! REAL_PROOFS=1 switches to real signatures and real level-0 proofs for mined cells; the witness and verdict comparisons are then skipped.
use crate::ledger::*; use crate::prim::*; use cell::{ledger, objects as o, proofs::{Ideal, Leaves, Ps}, relation, tx}; use std::sync::{atomic::*, OnceLock};
pub static N: [AtomicUsize; 6] = [const { AtomicUsize::new(0) }; 6]; fn tick(i: usize, n: usize) { N[i].fetch_add(n, Ordering::Relaxed); }
fn par() -> o::Params { o::Params { forks: vec![(0, BR), (crate::branch::F.get().a as u64, BR + 1)], bmin: BMIN, bx: BX, subsidy: SUB, clen: CL, ..o::Params::new(ALG, false) } }
pub fn real() -> bool { std::env::var("REAL_PROOFS").is_ok() }
pub fn ps() -> &'static dyn Ps { static P: OnceLock<Box<dyn Ps + Send>> = OnceLock::new(); &**P.get_or_init(|| match std::env::var("REAL_PROOFS") { Ok(_) => Box::new(Leaves::new(&par(), "ap", cell::kit::SHAPE_SMALL)), _ => Box::new(Ideal::new(&par())) }) }
fn xo(x: &[XOut]) -> Vec<tx::XOut> { x.iter().map(|y| tx::XOut { script: dg(&y.kh), amt: y.amt }).collect() }
pub fn eff(e: &Eff) -> tx::Tx { tx::Tx { x: tx::X { ins: e.xi.iter().map(|x| dg(&x.op)).collect(), outs: xo(&e.xo), ..Default::default() }, cells: e.cells.iter().map(|c| tx::Cell { nf: c.nf.map(|x| dg(&x)), cm: c.cm.map(|x| dg(&x)), n: c.n, hdr: c.hdr, c: c.c.clone(), out: c.out.clone(), mem: c.mem.clone() }).collect(), ..Default::default() } }
pub fn sh(e: &Eff) -> D { by(&eff(e).sighash(e.br, &xo(&e.xi.iter().map(|x| XOut { amt: x.amt, kh: x.kh }).collect::<Vec<_>>()))) } pub fn id(e: &Eff) -> D { by(&eff(e).txid(e.br)) }
pub fn op(id: &D, i: usize) -> D { by(&tx::outpoint(&dg(id), i)) }
fn cb(t: u32, m: &[Mint], x: &[XOut]) -> tx::Tx { tx::Tx { x: tx::X { expiry: t, outs: xo(x), ..Default::default() }, mints: m.iter().map(|m| tx::Mint { mu: m.mu, cm: dg(&m.cm), n: m.n, c: m.c.clone(), out: m.out.clone(), mem: m.mem.clone() }).collect(), ..Default::default() } }
pub fn cbid(b: &Blk) -> D { by(&cb(b.t, &b.mints, &b.xcb).txid(crate::branch::br_at(b.t))) }
fn ver(v: &Ver) -> tx::Tx { let mut t = eff(&v.e); t.h8 = (v.h / 8) as u8; t.s = [u(&v.s), u(&v.s[8..])]; t.links = v.lk.iter().map(|x| dg(x)).collect(); let s = v.e.sh();
  t.xauth = v.e.xi.iter().enumerate().map(|(i, x)| (tx::ALL, if vf(&x.kh, &xmsg(&s, i), &v.xs[i]) { cell::signature::ideal_sign(&dg(&SIG.with_borrow(|g| g[&x.kh])), &tx::xmsg(&dg(&s), &t.x, i, tx::ALL)) } else { base::Z })).collect(); t }
fn wit(x: &X, a: &[Act], sin: &(St, D), so: &D) -> relation::Wit { let sg = ps().sigs(); let d2 = |y: &[D; 2]| y.map(|z| dg(&z)); let mut s = sin.0;
  let f = |j: usize| { let q = &a[j]; let sc = if s.open { s.sc } else { q.sc }; s.open = 2 * x.i + j != sc.hi as usize; s.sc = sc; let (p, m) = (policy(q.pak.t, &q.pak.leaves), sc.msg(&x.sh)); let fl = sg.filler();
    let row = match &q.row { Some((i, ak, g)) => relation::Row { act: 1, idx: *i as u64, path: p.path(*i as usize), ak: dg(ak), uw: dg(&uw_of(&q.pak.leaves[*i as usize])), msg: dg(&m), sig: if vf(ak, &m, g) { tick(4, 1); sg.sign(&sg.gen(&dg(&SIG.with_borrow(|k| k[ak])), b""), &dg(&m), &dg(g)) } else { fl.1 }, raw: None }, None => relation::Row { ak: fl.0, sig: fl.1, ..Default::default() } };
    relation::Act { inp: relation::Spend { t: p.t, kr: p.kr(), nk: dg(&q.pak.nk), bl: dg(&q.op.bl), v: q.op.v, rho: dg(&q.op.rho), rcm: dg(&q.op.rcm), meta: o::Meta { mode: q.op.w[0], amt: q.op.w[1], w2: q.op.w[2], w3: q.op.w[3] }, path: q.path.clone() }, out: o::Note { v: q.o.v, rho: dg(&x.nf[j]), rcm: dg(&q.o.rcm), pk: dg(&q.o.pk) }, sc: sc.w(), sw: q.sw as u64, row, ..Default::default() } };
  let a = [0, 1].map(f); relation::Wit { x: o::Stmt { alg: ALG, i: x.i as u64, m: x.m as u64, h: x.h as u64, phi: x.phi, public: x.pb, root: dg(&x.root), sh: dg(&x.sh), nf: d2(&x.nf), cm: d2(&x.cm), lk: d2(&[x.li, x.lo]), s: [u(&x.s), u(&x.s[8..])] }, lin: if x.i == 0 { o::Link::first(x.pb) } else { link(&sin.1, sin.0.w(), &sin.0.pol) }, salt_out: dg(so), a, sim: None } }
pub fn accept(w: &Wit) { if real() { return; } tick(0, 1); if let Err(e) = ps().prove(&wit(&w.x, &w.a, &w.sin, &w.sout), &base::Z) { panic!("cell refuses a witness the model accepts: {e:?}"); } }
/// a witness the model refuses, with links made consistent
pub fn refuse(x: &X, a: &[Act], s: St, why: E) { if real() { return; } tick(1, 1); let mut w = wit(x, a, &(s, Z), &Z); if x.i > 0 { w.x.lk[0] = w.lin.hash(); } if x.i + 1 < x.m { w.x.lk[1] = relation::state_out(&par(), &w).hash(); } assert!(relation::check(&par(), ps().sigs(), &w).is_err(), "cell accepts a witness the model refuses: {why}"); }
/// replays the chain on cell's ledger; held versions must get the model's verdict at the tip
pub fn replay(c: &Chain, held: &[std::rc::Rc<Ver>]) { at(c, |k| verdicts(c, k, held)) }
thread_local!(static K: std::cell::RefCell<Option<(Vec<D>, ledger::Chain)>> = Default::default());
/// cell's ledger, rewound and extended to the model's chain
fn at<T>(c: &Chain, f: impl FnOnce(&ledger::Chain) -> T) -> T { let (mut hs, mut k) = K.take().filter(|x| x.0[0] == c.b[0].hash).unwrap_or_else(|| (vec![c.b[0].hash], ledger::Chain::new(&o::Params { price: vec![(0, c.b[0].b)], ..par() }, ledger::NfSet::default())));
  let n = hs.iter().zip(&c.b).take_while(|x| *x.0 == x.1.hash).count(); if n < hs.len() { hs.truncate(n); k.rewind(n as u64 - 1); }
  for b in &c.b[n..] { hs.push(b.hash); k.p.price = vec![(b.t as u64, b.b)]; let txs: Vec<tx::Tx> = b.txs.iter().map(|v| ver(v)).collect(); let st: Vec<cell::proofs::St> = b.txs.iter().flat_map(|v| c.wits(v)).map(|w| { tick(2, 1); ps().prove(&wit(&w.x, &w.a, &w.sin, &w.sout), &dg(&w.x.d())).unwrap() }).collect();
    let mut st = if st.is_empty() { st } else { vec![ps().seal(&ps().and(&st).unwrap()).unwrap()] }; let mut y = k.assemble(ps(), vec![], base::Z, &txs, &st, 0).unwrap(); y.txs[0] = cb(b.t, &b.mints, &b.xcb).encode(); k.finish(ps().v(), &mut y);
    if real() && !st.is_empty() { let n = st[0].bytes.len(); st[0].bytes[n / 2] ^= 1; let mut z = y.clone(); z.stamps[0].1 = st[0].bytes.clone(); k.finish(ps().v(), &mut z); assert!(k.apply(ps().v(), &z).is_err()); }
    k.apply(ps().v(), &y).unwrap(); let r = k.blocks.last().unwrap(); assert!(by(&r.root) == b.root && r.pool == b.pool && txs.iter().zip(&b.txs).all(|(t, v)| t.encode().len() == v.len() + t.x.enc().len() + 33 * v.xs.len())); }
  let r = f(&k); K.set(Some((hs, k))); r }
pub fn submit(p: &mut cell::pool::Pool, c: &Chain, v: &Ver) -> Result<(), E> { at(c, |k| { let t = ver(v); let q: Vec<Vec<u8>> = k.check_tx(&t, false)?.ds.iter().map(|d| [&[0, 0][..], &by(d)].concat()).collect(); tick(5, 1); if p.txs.get(&dg(&v.e.id())).is_some_and(|o| o.tx == t) { return Ok(()); }
  p.accept(k, ps().v(), &t.encode(), &q).map(|_| ()).map_err(|e| match e { "relay.first" => "mp.first", "relay.version" => "mp.newver", e => e }) }) }
pub fn sweep(p: &mut cell::pool::Pool, c: &Chain) { at(c, |k| p.sweep(k)) } pub fn disconnect(p: &mut cell::pool::Pool, c: &Chain, to: usize) { at(c, |k| p.disconnect(k, to as u64)) }
fn verdicts(c: &Chain, k: &ledger::Chain, held: &[std::rc::Rc<Ver>]) { if !real() { for v in held { if v.xs.len() != v.e.xi.len() || v.h + 2000 < c.tip() { continue; } tick(3, 1); let t = ver(v); let ok = k.check_tx(&t, false).is_ok_and(|x| !k.conflicts(&t) && x.ds.iter().all(|d| ps().verify(&[&[0, 0][..], &by(d)].concat(), &[*d]))); assert_eq!(ok, c.valid(v).is_ok(), "verdicts differ {:?}", c.valid(v)); } } }
