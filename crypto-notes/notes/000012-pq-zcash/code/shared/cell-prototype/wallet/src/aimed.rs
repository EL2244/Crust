//! One aimed case for each rule that the random histories miss. For a check, an input that breaks it and is otherwise in order must be refused.
//! For a hash input, two calls that differ in it alone must differ. The other cases test a property of an honest result, of some in 20 builds or of random runs,
//! or compare a value with what the deletion would give. A case shows that the rule has an effect, and not that a guarantee needs it.
use crate::branch::*; use crate::device::*; use crate::enrol::*; use crate::envelope::*; use crate::host::*; use crate::ledger::*; use crate::prim::*; use crate::shadow::*; use crate::world::*;
use std::rc::Rc;
/// Ok: the case holds, by the check named (or "" for a comparison). Err: it fails.
type Verdict = Result<E, ()>;
fn refused<T>(r: Result<T, E>) -> Verdict { r.err().ok_or(()) }
fn holds(b: bool) -> Verdict { if b { Ok("") } else { Err(()) } }
fn differ<T: PartialEq>(a: T, b: T) -> Verdict { holds(a != b) }
const A1: D = [1; 32]; const A2: D = [2; 32]; const A3: D = [3; 32];

/// A cell made by hand: two dummy inputs under one key, paid for from outside.
#[derive(Clone)] struct Hand { x: X, a: [Act; 2], sin: St }
impl Hand {
  fn new() -> Hand { let mut leaves = [A3; 16]; leaves[0] = leaf(&keygen(&A1), &Z); leaves[1] = leaf(&keygen(&A2), &Z);
    let act = |j: u8, v| Act { pak: Pak { nk: A1, t: 1, leaves }, op: Op { rho: [j; 32], ..Op::default() }, path: vec![], o: OutW { v, rcm: A1, pk: A2 }, sc: Sc { lo: 0, hi: 1, d: 100, cap: 100 }, sw: j == 0, row: None };
    Hand { x: X { i: 0, m: 1, h: 16, phi: 10, pb: -100, root: Z, sh: A3, nf: [Z; 2], cm: [Z; 2], li: Z, lo: Z, s: [0; 16] }, a: [act(0, 100), act(1, 0)], sin: St::default() } }
  /// before: changes to the witness; after: changes once nf, cm, link and the row are filled in
  fn prove(mut self, before: impl Fn(&mut Hand), after: impl Fn(&mut Hand)) -> Result<(), E> { before(&mut self); self.a[1].sc = self.a[0].sc; self.a[1].pak = self.a[0].pak.clone();
    for j in 0..2 { let a = &self.a[j]; self.x.nf[j] = a.op.nf(&a.pak.nk, &h_ow(&a.pak.nk, &a.pak.pol())); } self.fill(); if self.a[0].pak.t > 0 { self.a[0].row = Some(self.row(0, &A1)); } after(&mut self);
    prove_cell(self.x, self.a, (self.sin, Z), &|_| Z).map(|_| ()) }
  fn fill(&mut self) { for j in 0..2 { let o = self.a[j].o; self.x.cm[j] = h_cm(o.v, &self.x.nf[j], &o.rcm, &o.pk); } self.x.li = self.sin.lk(&Z); }
  fn row(&self, i: u8, sk: &D) -> (u8, D, Sig) { (i, keygen(sk), sign(sk, &self.a[0].sc.msg(&self.x.sh))) }
  fn inner(&mut self) { (self.x.i, self.x.m, self.sin.u) = (1, 3, 1000); (self.a[0].sc.lo, self.a[0].sc.hi) = (2, 3); } }
fn rel(before: impl Fn(&mut Hand)) -> Verdict { refused(Hand::new().prove(before, |_| {})) }
fn rel_after(after: impl Fn(&mut Hand)) -> Verdict { refused(Hand::new().prove(|_| {}, after)) }
/// enters statements in the proof log
fn bless(xs: &[X]) { let k = Hand::new(); for x in xs { PF.with_borrow_mut(|p| p.insert(x.d(), Rc::new(Wit { x: x.clone(), a: k.a.clone(), sin: (k.sin, Z), sout: Z, sc: [Sc::default(); 2] }))); } }

/// A world with one honest payment from account 0, built, approved and proved.
struct Base { w: World, c: Chain, nt: Vec<Got>, q: Rq, p: Part, e: Eff, pool: Pool, v: Ver }
fn eff(p: &Part) -> Eff { Eff { br: BR, cells: p.cells.clone(), xi: vec![], xo: vec![] } }
fn grow(c: &Chain, n: usize) -> Chain { let mut c = c.clone(); for _ in 0..n { c.mine(&[], vec![], vec![], 5); } c }
impl Base {
  fn new() -> Base { let w = World::new(2); F.set(NOFORK); set_dk(DK); let mut c = w.c.clone(); let m = mint(&Z, &address(&w.ac[0], [1; 16], DK), 900000, c.next(), &c.prevh(), 0, [1; 24]);
    c.mine(&[], vec![m], vec![XOut { amt: 70000, kh: xkeygen(&xsk(&w.seeds[0], 0)) }], 5); let c = grow(&c, 19); let nt = scan(&w.ac[0], true, &c, &Disk::default(), false, None).notes;
    let q = Rq { zs: vec![w.ac[0].clone()], pays: vec![Pay { a: address(&w.ac[2], [2; 16], DK), v: 5000, text: b"text".to_vec(), norec: false }], ..Rq::default() }; let p = build(&q, &Z, &c, &[nt.clone()], &[], &Z).unwrap(); let e = eff(&p);
    let r = approve(&w.seeds[0], &request(&p, &e, p.sc, &[]), &mut |_| true).unwrap(); let pool: Pool = r.sigs.into_iter().map(|g| ((g.0, r.msg), g.1)).collect(); let x = prove(&p, &e, &[p.sc; 2], &pool, &Z, &c, &Z, None, None, 0).unwrap();
    let v = Ver { e: e.clone(), h: x.h, s: x.s, lk: x.lk, xs: vec![] }; c.valid(&v).unwrap(); Base { w, c, nt, q, p, e, pool, v } }
  fn ac(&self, i: usize) -> A { self.w.ac[i].clone() }
  fn seed(&self) -> &D { &self.w.seeds[0] }
  fn ask(&self, q: &Req) -> Result<(Rel, Screen), E> { let mut s = None; approve(self.seed(), q, &mut |x| { s = Some(x.clone()); true }).map(|r| (r, s.unwrap())) }
  fn dev(&self, f: impl Fn(&mut Req)) -> Verdict { let mut q = request(&self.p, &self.e, self.p.sc, &[]); f(&mut q); refused(self.ask(&q)) }
  /// a request laid by hand: accounts by action, the first input, the outputs
  fn lay(&self, who: &[usize], op: Op, outs: Vec<OutS>, sc: Sc) -> Req { let ns: Vec<Nn> = (0..who.len() as u8 / 2).map(|i| [i; 24]).collect();
    let ins = who.iter().enumerate().map(|(a, z)| (self.ac(*z), if a == 0 { op } else { dummy(&self.ac(*z), &ns[a / 2], a % 2) })).collect(); let p = assemble(0, ins, outs, &ns, &Z, sc, 16); request(&p, &eff(&p), sc, &[]) }
  fn own(&self, l: &[(usize, u64)]) -> Vec<OutS> { l.iter().map(|x| OutS::Own(self.ac(x.0), x.1, vec![])).collect() }
  fn two(&self, z: usize) -> Verdict { refused(self.ask(&self.lay(&[0, z], NOTE, self.own(&[(0, 9000), (z, 0)]), SC))) }
  fn deposit(&self, z: usize) -> Rq { let (x, p) = self.w.utxos(&self.c, 0).into_iter().find(|x| x.1 == 0 && x.0.amt == 70000).unwrap(); Rq { zs: vec![self.ac(z)], xi: vec![x], xp: vec![p], ..Rq::default() } }
  fn xreq(&self, f: impl Fn(&mut Req)) -> Result<(Rel, Screen), E> { let mut q = self.deposit(0); q.xo = vec![XOut { amt: 3000, kh: A1 }]; let p = build(&q, &Z, &self.c, &[vec![]], &[], &Z).unwrap(); let mut r = request(&p, &Eff { xi: q.xi.clone(), xo: q.xo.clone(), ..eff(&p) }, p.sc, &q.xp); f(&mut r); self.ask(&r) }
  fn nonce(&self, q: &Rq, c: &Chain) -> Nn { build(q, &Z, c, &[self.nt.clone()], &[], &Z).unwrap().cells[0].n }
  /// the chain with its anchor block changed
  fn anchor_block(&self, f: impl Fn(&mut Blk)) -> Chain { let mut c = self.c.clone(); let t = anchor(&c) as usize; let mut b = (*c.b[t]).clone(); f(&mut b); c.b[t] = Rc::new(b); c }
  /// the prover's coins, for a deposit under scope sc and with text t in its memo field
  fn coins(&self, c: &Chain, d: u32, t: u8, n: u8) -> [u8; 16] { let q = self.deposit(0); let mut p = build(&q, &Z, &self.c, &[vec![]], &[], &Z).unwrap(); p.sc.d += d; p.cells[0].mem[0] ^= t; p.cells[0].n[0] ^= n; let e = Eff { xi: q.xi, ..eff(&p) }; let (m, z) = (p.sc.msg(&e.sh()), &self.ac(0).z);
    prove(&p, &e, &[p.sc; 2], &[((akey(self.seed(), z), m), sign(&sk(self.seed(), z), &m))].into(), &Z, c, &Z, None, None, 0).unwrap().s }
  /// the shared account changed by f, with this device's own c made to fit
  fn shared(&self, f: impl Fn(&mut Zd, usize)) -> Zd { let mut z = self.ac(4).z.clone(); let uw = member(self.seed(), &z).uw; let i = z.mem.iter().position(|m| m.uw == uw).unwrap(); f(&mut z, i); let c = member(self.seed(), &z).c; for m in &mut z.mem { if m.uw == uw { m.c = c; } } z }
  fn att(&self, z: &Zd, f: impl Fn(&mut Claim), hint: &Hint) -> Result<(D, D, Sig), E> { let mut q = Claim { br: BR, sub: Sub::Addr(address(&derive(z), [0; 16], DK).fp), m: 1, nu: A1, text: vec![] }; f(&mut q); attest(self.seed(), z, &q, &Op::default(), [0; 16], hint, None, &mut |_, _| true) }
  fn ver(&self, m: usize, f: impl Fn(&mut Vec<X>)) -> Verdict { let mut c = self.c.clone(); c.mine(&[Rc::new(self.v.clone())], vec![], vec![], 5); let nf = self.e.cells[0].nf[0]; let q = Claim { br: BR, sub: Sub::Payer(self.e.id(), 0, nf), m: m as u32, nu: A1, text: vec![] };
    let mut xs: Vec<X> = (0..m).map(|i| X { i, m, h: 0, phi: 0, pb: 0, sh: q.sh(), nf: [nf, Z], li: if i > 0 { A1 } else { Z }, lo: if i + 1 < m { A1 } else { Z }, ..Hand::new().x }).collect(); bless(&xs); verify(&c, &q, None, &xs).unwrap(); f(&mut xs); bless(&xs); refused(verify(&c, &q, None, &xs)) }
  fn wide(&self, m: usize) -> Ver { let mut v = self.v.clone(); v.e.cells = (0..m).map(|i| Cell { nf: [h("a", &[&le(i as u64)]), h("b", &[&le(i as u64)])], ..self.e.cells[0].clone() }).collect(); v.lk = vec![A1; m - 1]; v }
  fn del(&self, byte: usize, claimed: bool) -> Verdict { let mut a = self.q.pays[0].a.clone(); let mu: D = self.p.sec.iter().find(|s| s.0 == "mu").unwrap().2.clone().try_into().unwrap(); a.fp[byte] ^= 1; refused(delivered(&slot(&self.e.cells[0], 1, 0, self.c.next()), &a, &mu, &Z, &[(if claimed { a.fp } else { a.fp() }, a.pk)])) }
  fn kept(&self, f: impl Fn(&mut Chain)) -> bool { let mut mp = Mempool::default(); mp.submit(&self.c, Rc::new(self.v.clone())).unwrap(); let mut c = self.c.clone(); f(&mut c); mp.sync(&c); !mp.v.is_empty() }
  /// a build that spends k notes of each of two accounts: which actions are of the first
  fn accounts(&self, k: u8, coins: u8) -> Vec<bool> { let nt: Vec<Vec<Got>> = (0..2).map(|z| (0..k).map(|i| Got { op: Op { v: 90000, rho: [9 * z + i; 32], ..NOTE }, nf: [9 * z + i; 32], ..self.nt[0].clone() }).collect()).collect();
    let q = Rq { zs: vec![self.ac(0), self.ac(1)], force: nt.iter().flatten().map(|g| g.nf).collect(), ..Rq::default() }; build(&q, &Z, &self.c, &nt, &[], &[coins; 32]).unwrap().ins.iter().map(|x| x.0.acc == self.ac(0).acc).collect() }
  /// some build of twenty has the property
  fn some(&self, f: impl Fn(&Part) -> bool) -> Verdict { let q = Rq { pays: vec![], ..self.q.clone() }; holds((0..20).any(|i| f(&build(&Rq { force: vec![self.nt[0].nf], ..q.clone() }, &Z, &self.c, &[self.nt.clone()], &[], &[i; 32]).unwrap()))) } }
const NOTE: Op = Op { bl: A1, v: 9000, rho: A2, rcm: A3, w: [0; 4], pos: 0 };
const SC: Sc = Sc { lo: 0, hi: 1, d: 100, cap: 100 };

fn case(n: &str, b: &Base) -> Option<Verdict> { let (a, c, none, nn) = (b.ac(0), &b.c, Hint::default(), [0; 24]); let nt = &[b.nt.clone()]; let payee = || b.q.pays[0].a.clone(); let (k, pk) = (A1, A2); let (_, cm, hdr) = note(&k, &pk, 7, &A3);
  let foreign = || Zd { mem: b.ac(ATT).z.mem.clone(), ..a.z.clone() }; let forked = |f: &dyn Fn() -> D| { let x = f(); F.set(Fork { a: 8, ..NOFORK }); let y = f(); F.set(NOFORK); differ(x, y) }; let wide = |x: Nn| h("n", &[&x]);
  Some(match n {
  // relation and statement
  "rel.spend.t" => rel(|k| k.a[0].pak.t = 0), "rel.spend.nf" => rel_after(|k| { k.x.nf[0] = A1; k.fill() }), "rel.spend.rng" => rel(|k| k.a[0].op.w[0] = 2), "rel.m" => rel(|k| k.x.m = 2049),
  "rel.sc12" => rel(|k| (k.x.m, k.a[0].sc.hi) = (2, 4096)), "rel.scope.sw" => rel_after(|k| (k.a[0].sw, k.a[0].row) = (false, None)), "rel.scope.hi" => rel(|k| { k.inner(); k.a[0].sc.hi = 1 }), "rel.scope.D" => rel(|k| k.a[0].sc.d = 79),
  "rel.scope.Dmax" => rel(|k| k.a[0].sc.d = 1233), "rel.scope.cap" => rel(|k| k.a[0].sc.cap = 101), "rel.row.need" => rel_after(|k| k.a[1].row = Some(k.row(1, &A2))), "rel.row.sig" => rel_after(|k| k.a[0].row.as_mut().unwrap().2 = Z),
  "rel.row.leaf" => rel_after(|k| k.a[0].row = Some(k.row(0, &A3))), "rel.bal" => rel(|k| { k.inner(); k.sin.u = 0 }),
  "lk.open" => differ(St::default().lk(&Z), St { open: true, ..St::default() }.lk(&Z)), "sh.branch" => differ(b.e.sh(), Eff { br: BR + 1, ..b.e.clone() }.sh()),
  "stmt.i" => differ(Hand::new().x.d(), X { i: 1, ..Hand::new().x }.d()), "stmt.m" => differ(Hand::new().x.d(), X { m: 2, ..Hand::new().x }.d()), "stmt.lo" => differ(Hand::new().x.d(), X { lo: A1, ..Hand::new().x }.d()),
  // consensus and mempool
  "form.m" => refused(c.form(&b.wide(2049))), "form.len" => { let mut v = b.v.clone(); v.e.cells[0].c.pop(); refused(c.form(&v)) }
  "anchor.grid" => refused(c.anchored(&Ver { h: b.v.h - 1, ..b.v.clone() })), "anchor.new" => refused(c.anchored(&Ver { h: b.v.h + 8, ..b.v.clone() })),
  "mp.m64" => { let v = b.wide(65); bless(&c.xs(&v)); refused(Mempool::default().submit(c, Rc::new(v))) }
  "mp.left16" => { let mut mp = Mempool::default(); mp.seen.insert(b.v.wid()); refused(mp.submit(&grow(c, (b.v.h + 49 - c.next()) as usize), Rc::new(b.v.clone()))) }
  "mp.newest" => refused(Mempool::default().submit(&grow(c, 16), Rc::new(b.v.clone()))), "mp.window" => { let mut c = c.clone(); c.nfs.insert(b.e.nfs()[0]); refused(Mempool::default().submit(&c, Rc::new(b.v.clone()))) }
  "mp.anchorgone" => holds(!b.kept(|c| *c = b.anchor_block(|k| k.root = A1))), "mp.keep" => holds(b.kept(|c| { c.nfs.insert(b.e.nfs()[0]); })),
  // device: approval
  "dev.refs" => b.two(4), "dev.read.net" => b.two(10), "dev.in.allrefs" => b.dev(|q| q.refs.push(b.ac(1).z.clone())),
  "dev.refs.distinct" => { let mut q = b.lay(&[0, 0], NOTE, b.own(&[(0, 9000), (0, 0)]), SC); q.refs.push(a.z.clone()); q.ins[1].r = 1; q.outs[1] = OutC::Own(1, 0); refused(b.ask(&q)) }
  "dev.read.range" => b.dev(|q| q.sc.hi = 3), "dev.read.m" => b.dev(|q| q.e.cells = vec![q.e.cells[0].clone(); 2049]), "dev.read.cells" => b.dev(|q| q.sc.hi = 0),
  "dev.read.cap0" => refused(b.ask(&b.lay(&[0; 4], NOTE, b.own(&[(0, 9000), (0, 0), (0, 0), (0, 0)]), Sc { lo: 2, hi: 3, ..SC }))), "dev.read.width" => b.dev(|q| q.sc.cap = V51),
  "dev.read.tags" => { let q = b.lay(&[10, 10], NOTE, b.own(&[(10, 9000), (10, 0)]), SC); differ(b.ask(&q).unwrap().0.sh, q.e.sh()) }
  "dev.in.rng" => refused(b.ask(&b.lay(&[0, 0], Op { w: [2, 0, 0, 0], ..NOTE }, b.own(&[(0, 9000), (0, 0)]), SC))),
  "dev.out.out0own" => refused(b.ask(&b.lay(&[0, 0], NOTE, vec![OutS::Pay(a.clone(), payee(), 9000, vec![], Z), OutS::Own(a.clone(), 0, vec![])], SC))),
  "dev.out.own.ref" => refused(b.ask(&b.lay(&[0, 1], NOTE, b.own(&[(0, 9000), (0, 0)]), SC))), "dev.out.v51" => refused(b.ask(&b.lay(&[0, 0], NOTE, b.own(&[(0, 9000), (0, V51)]), SC))),
  "dev.out.out0cap" => refused(b.ask(&b.lay(&[0, 0], NOTE, b.own(&[(0, 99), (0, 0)]), SC))),
  "dev.out.pay.ref" => refused(b.ask(&b.lay(&[0, 1], NOTE, vec![OutS::Own(a.clone(), 900, vec![]), OutS::Pay(a.clone(), payee(), 8100, vec![], Z)], SC))),
  "dev.out.pay.hdr.low" => b.dev(|q| q.e.cells[0].hdr[1] ^= 1), "dev.out.pay.mem.tail" => b.dev(|q| q.e.cells[0].mem[100] ^= 1),
  "dev.show.fp" => { let mut q = request(&b.p, &b.e, b.p.sc, &[]); if let OutC::Pay { a, .. } = &mut q.outs[1] { a.fp[20] ^= 1; } holds(b.ask(&q).unwrap().1.named[0].fp == payee().fp) }
  "dev.show.perref" => holds(b.xreq(|_| {}).unwrap().1.per.is_some()), "dev.pub.xnamed" => holds(b.xreq(|_| {}).unwrap().1.xo.len() == 1), "dev.pub.xpath" => refused(b.xreq(|q| q.xp[0] = Some(1))), "dev.pub.xall" => refused(b.xreq(|q| q.xp[0] = None)),
  // device: accounts, enrolment, attestation
  "dev.own.ak" => refused(refck(b.seed(), &b.shared(|z, i| z.mem[i].ak[31] ^= 1))), "dev.ref.single" => holds(refck(b.seed(), &foreign()).unwrap().0.acc == a.acc),
  "dev.wf.t1" => refused(refck(b.seed(), &b.shared(|z, _| z.t = 0))), "dev.wf.tn" => refused(refck(b.seed(), &b.shared(|z, _| z.t = 4))), "dev.wf.n2" => refused(refck(b.seed(), &b.shared(|z, i| { z.mem = vec![z.mem[i].clone()]; z.t = 1 }))),
  "dev.wf.distinct" => refused(refck(b.seed(), &b.shared(|z, i| z.mem[(i + 1) % 3].c = z.mem[(i + 2) % 3].c))),
  "enr.holds" => refused(enrol(&A1, &b.ac(4).z, &mut |_, _, _| true)), "enr.wf" => refused(enrol(b.seed(), &b.shared(|z, _| z.t = 0), &mut |_, _, _| true)), "enr.idx.tn" => differ(gidx(2, 3, b"", &[A1]), gidx(1, 3, b"", &[A1])),
  "c.ak" => differ(roster(&b.ac(4).z), roster(&b.shared(|z, i| z.mem[(i + 1) % 3].ak = A1))), "z.ak" => differ(a.z.ser(), Zd { mem: vec![Mem { ak: A1, ..a.z.mem[0].clone() }], ..a.z.clone() }.ser()), "z.t" => differ(a.z.ser(), Zd { t: 2, ..a.z.clone() }.ser()),
  "kc.chg.nk" => differ(a.chg, h("chg", &[&a.pak.nk])), "kc.iv" => differ(a.kc[1], h("iv", &[&a.pak.nk])), "kc.dk" => differ(a.dk, h("dk", &[&a.dt])), "kc.ovk.ak" => differ(a.ovk, h("ovk", &[&a.z.mem[0].ak])),
  "press.clear" | "press.one" | "press.up.under" => { let mut w = World::new(2); for _ in 0..5000 { w.op_press(); } holds(w.err.is_none()) }
  "user.enr.t" => { let mut w = World::new(2); F.set(NOFORK); for _ in 0..1000 { w.op_custody(); } holds(w.err.is_none()) }
  "key.x.coin" => differ(xskn(&A1, 0, 0), xskn(&A1, 1, 0)),
  "dev.att.net" => refused(b.att(&b.ac(10).z, |_| {}, &none)), "dev.att.branch" => refused(b.att(&a.z, |q| q.br += 1, &none)), "dev.att.m" => refused(b.att(&a.z, |q| q.m = 9, &none)), "dev.att.wf" => refused(b.att(&b.shared(|z, _| z.t = 0), |_| {}, &none)),
  "dev.att.member" => refused(b.att(&b.shared(|z, i| { z.mem.remove(i); }), |_| {}, &none)), "dev.att.single" => refused(b.att(&foreign(), |_| {}, &none)),
  "dev.att.sc" => holds(b.att(&a.z, |_| {}, &none).unwrap().1 == b.att(&a.z, |_| {}, &Hint { sc: Some(SC), ..Hint::default() }).unwrap().1),
  // disclosure
  "ver.h0" => b.ver(1, |x| x[0].h = 8), "ver.phi0" => b.ver(1, |x| x[0].phi = 1), "ver.pub0" => b.ver(1, |x| x[0].pb = 1), "ver.index" => b.ver(1, |x| x[0].i = 1), "ver.same" => b.ver(2, |x| x[1].s = [1; 16]),
  "del.au" => b.del(0, false), "del.fp.own" => b.del(20, true), "shd.leaf.w" => holds(aleaf(&A1, Z).w[2..] == [u64::MAX; 2]),
  "shd.V.Z" => { let q = Claim { br: BR, sub: Sub::Payer(Z, 0, Z), m: 1, nu: Z, text: vec![] }; let f = |i| sbuild(&b.ac(i), &Z, &q, Op::default(), &Z, &Z, &nn).0.cells[0].n; differ(f(0), f(1)) }
  // envelope and scan
  "ad.j" => differ(label(&A1, &nn, 0), label(&A1, &nn, 1)), "adm.height" => differ(mlabel(1, &Z, 0, 1, &nn), mlabel(2, &Z, 0, 1, &nn)), "adm.mu" => differ(mlabel(1, &Z, 0, 1, &nn), mlabel(1, &Z, 0, 2, &nn)),
  "k.mu" => differ(pay_k(&A1, &Z, &[0; 16], &Z), pay_k(&A2, &Z, &[0; 16], &Z)), "k.ad" => differ(pay_k(&Z, &A1, &[0; 16], &Z), pay_k(&Z, &A2, &[0; 16], &Z)), "k.d" => differ(pay_k(&Z, &Z, &[0; 16], &Z), pay_k(&Z, &Z, &[1; 16], &Z)),
  "mu.ovk" => differ(seed(&A1, &Z, &[], &Z), seed(&A2, &Z, &[], &Z)), "note.pad.k" => differ(pad(&A1, &Z), pad(&A2, &Z)), "note.pad.cm" => differ(pad(&Z, &A1), pad(&Z, &A2)),
  "note.rcm.pk" => differ(note(&k, &A1, 7, &Z).0.rcm, note(&k, &A2, 7, &Z).0.rcm), "note.rcm.v" => differ(note(&k, &pk, 7, &Z).0.rcm, note(&k, &pk, 8, &Z).0.rcm), "note.rcm.rho" => differ(note(&k, &pk, 7, &A1).0.rcm, note(&k, &pk, 7, &A2).0.rcm),
  "out.ovk" => differ(omask(&A1, &Z, &Z, &Z), omask(&A2, &Z, &Z, &Z)), "out.ad" => differ(omask(&Z, &A1, &Z, &Z), omask(&Z, &A2, &Z, &Z)), "out.cm" => differ(omask(&Z, &Z, &A1, &Z), omask(&Z, &Z, &A2, &Z)),
  "own.bl.k" => differ(own_k(&a, &A1).1, own_k(&a, &A2).1), "own.chg" => differ(own_k(&a, &A1).0, own_k(&Acct { z: a.z.clone(), pak: a.pak.clone(), chg: Z, ..*a }, &A1).0),
  "siv.k" => { let m = siv(&k, &Z, &cm, b"text"); differ(&xor(&m[16..], &xof("sive", &[&[], &m[..16]], 512))[..4], &b"text"[..]) }
  "scan.siv" => { let mut m = siv(&k, &Z, &cm, b"text"); m[16] ^= 1; holds(unsiv(&k, &Z, &cm, &m).is_none()) }
  "scan.zero13" => holds(open(&k, &pk, &A3, &cm, Some(hdr ^ 1 << 60), 0).is_none()), "scan.amtle" => holds(open(&k, &pk, &A3, &cm, Some(hdr), 8).is_none()),
  "cache.sum.zero" => differ(Rec::default().sum(), Rec { zero: vec![b.nt[0].clone()], ..Rec::default() }.sum()),
  // Build: its coins, fillers and refusals
  "V.Z" => { let f = |i| build(&b.deposit(i), &Z, c, &[vec![]], &[], &Z).unwrap().cells[0].n; differ(f(0), f(1)) } "V.block" => differ(b.nonce(&b.q, c), b.nonce(&b.q, &b.anchor_block(|k| k.hash = A1))),
  "V.branch" => forked(&|| wide(b.nonce(&b.q, c))), "V.scope" => differ(b.nonce(&b.q, c), b.nonce(&Rq { dext: 8, ..b.q.clone() }, c)), "V.m" => { let f = |other| b.nonce(&Rq { off: 1, other, ..b.q.clone() }, c); differ(f(1), f(2)) }
  "V.layout" => differ(crate::layout::sid(0, &[A1], b"a").0, crate::layout::sid(0, &[A1], b"b").0),
  "Vm.Z" => differ(mint_r(&Z, &Z, &a, 1, &Z, &[]).0, mint_r(&Z, &Z, &b.ac(1), 1, &Z, &[]).0), "Vm.height" => differ(mint_r(&Z, &Z, &a, 1, &Z, &[]).0, mint_r(&Z, &Z, &a, 2, &Z, &[]).0), "Vm.branch" => forked(&|| mint_r(&Z, &Z, &a, 9, &Z, &[]).0),
  "w.N.tag" => b.some(|p| p.cells[0].n[..2] != a.acc[..2]), "w.fill.mark" => b.some(|p| p.cells[0].c[100] > 127), "w.out.mark" => b.some(|p| p.cells[0].out[47] > 127),
  "w.filler.r" => { let f = |r: &D| assemble(0, vec![(a.clone(), NOTE); 2], b.own(&[(0, 0), (0, 0)]), &[nn], r, SC, 16).cells[0].out.clone(); differ(f(&A1), f(&A2)) }
  "w.order.runs" | "w.change.anyorder" => holds((0..20).any(|i| b.accounts(1, i)[0]) && (0..20).any(|i| !b.accounts(1, i)[0])), "w.runs.free" => holds((0..20).map(|i| b.accounts(2, i)).any(|x| x[0] == x[2] && x[0] != x[1])),
  "w.order.r" => b.some(|p| { let (v, cap) = (b.nt[0].op.val(), p.sc.cap); let fb = crate::layout::fit(&[1], &[v], false, 1, 0, v, cap).unwrap();
    crate::layout::place(&mut vec![(0, vec![Some(b.nt[0].op)])], &[v], false, 1, 0, v, cap, fb, &mut Rng(h("order", &[&p.cells[0].n]), 0)).0[0].1.is_some() != (p.ins[0].1.val() > 0) }),
  "w.in.dust" => { let g = |v, r| Got { op: Op { v, rho: r, ..NOTE }, nf: r, ..b.nt[0].clone() }; refused(build(&b.q, &Z, c, &[vec![g(5000 + b.p.sc.cap - 1, A1), g(1, A2)]], &[], &Z)) }
  "w.own.hasinput" => refused(build(&Rq { pays: vec![], rest: -100000, ..b.q.clone() }, &Z, c, nt, &[], &Z)),
  "w.retry.share" => refused(retry(&mut Rq { prior: vec![(vec![A1], vec![], c.next() + 50)], ..b.q.clone() }, c, nt)),
  "w.adv.spend" | "w.adv.spend.anchor" => { let mut d = c.clone(); d.mine(&[Rc::new(b.v.clone())], vec![], vec![], 5); holds(!killed(&b.e.nfs(), &d) && killed(&b.e.nfs(), &grow(&d, 20))) }
  // Prove and joint payments
  "e.root" => differ(b.coins(c, 0, 0, 0), b.coins(&b.anchor_block(|k| k.root = A1), 0, 0, 0)), "e.phi" => differ(b.coins(c, 0, 0, 0), b.coins(&b.anchor_block(|k| k.b += 1), 0, 0, 0)),
  "e.states" => differ(b.coins(c, 0, 0, 0), b.coins(c, 8, 0, 0)), "e.sh" => differ(b.coins(c, 0, 0, 0), b.coins(c, 0, 1, 0)), "e.N" => differ(b.coins(c, 0, 0, 0), b.coins(c, 0, 0, 1)),
  "p.s.value" => differ(&b.v.s[..3], &le(b.p.ow[0].v)[..3]), "p.rebuild" | "p.rerun" => refused(rerun(&b.q, &b.e, true, c)),
  "j.draft" => { let mut p = b.p.clone(); p.cells[0].mem[0] ^= 1; refused(prove(&p, &b.e, &[p.sc; 2], &b.pool, &Z, c, &Z, None, None, 0)) }
  "j.pre.cells" => { let mut e = b.e.clone(); e.cells[0].mem[0] ^= 1; refused(crate::layout::draft(&b.p, &b.q, &e)) } "j.pre.x" => refused(crate::layout::draft(&b.p, &b.q, &Eff { xo: vec![XOut { amt: 1, kh: Z }], ..b.e.clone() })),
  "j.pre.m" => refused(crate::layout::draft(&b.p, &Rq { other: 1, ..b.q.clone() }, &b.e)),
  _ => return None }) }

/// For each argument a or a+b+..: the case of a under all rules, then with the rules named deleted.
pub fn cli(rules: &[String]) { for line in par(rules.len(), |i| { let off: Vec<&str> = rules[i].split('+').collect(); let Some(on) = case(off[0], &Base::new()) else { return format!("no case {}", rules[i]) };
    assert!(on.is_ok(), "the case of {} fails under all rules", off[0]); OFF.set(off.iter().map(|s| s.to_string()).collect());
    match case(off[0], &Base::new()).unwrap() { Err(()) => format!("killed {}", rules[i]), Ok("") => format!("LIVE {}", rules[i]), Ok(by) => format!("LIVE {}: refused by {by}", rules[i]) } }) { println!("{line}"); } }
