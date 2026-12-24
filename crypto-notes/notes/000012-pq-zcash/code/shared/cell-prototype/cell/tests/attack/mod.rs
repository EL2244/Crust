//! Harness. An attack returns Ok if the chain (or, for "rel" attacks, the cell verifier) accepts it.
#![allow(dead_code)]
pub use base::*; pub use cell::{build::*, kit::*, ledger::*, objects::*, proofs::*, relation::*, signature::*, tx::*};
pub mod cells; pub mod chain; pub mod relay;
pub type R = Result<(), Vec<E>>; pub const K: u64 = 1_000_000; pub const XK: Dg = [77; 4];
/// v: honest single key; q: 2-of-5, key 0 leaked; a: attacker, 1-of-2. The attacker holds every viewing key and opening. n: v v q q a a, worth K each.
pub struct Fx<'a> { pub w: World<'a>, pub v: &'a Acct, pub q: &'a Acct, pub a: &'a Acct, pub n: Vec<Held>, pub del: &'a [E] }
pub struct Atk { pub name: E, pub del: Vec<E>, pub par: fn(&mut Params), pub f: Box<dyn Fn(&mut Fx) -> R + Sync> }
pub fn atk(name: E, del: &[E], f: impl Fn(&mut Fx) -> R + Sync + 'static) -> Atk { Atk { name, del: del.to_vec(), par: |_| (), f: Box::new(f) } }
thread_local!(static COIN: std::cell::Cell<Dg> = const { std::cell::Cell::new(Z) });
/// the public output of value K under the key XK that start() mined
pub fn coin() -> Dg { COIN.get() } pub fn xout(amt: u64) -> XOut { XOut { script: ideal_ak(&XK), amt } }
/// a block whose coinbase pays these mints and amt to XK; returns that outpoint
pub fn issue(w: &mut World, m: Vec<Mint>, amt: u64) -> Dg { without(&[], || { let mut b = w.c.assemble(w.ps, m, [5; 4], &[], &[], 1).unwrap(); let mut t = Tx::decode(&w.c.p, &b.txs[0]).unwrap(); t.x.outs[0].amt -= amt; t.x.outs.push(xout(amt)); b.txs[0] = t.encode(); let o = outpoint(&t.txid(w.c.branch()), 1); w.c.finish(w.ps.v(), &mut b); w.c.apply(w.ps.v(), &b).unwrap(); o }) }
/// block 1 mints a note of value K for each account and pays coin()
pub fn start(w: &mut World, to: &[&Acct]) -> Vec<Held> { let h: Vec<Held> = to.iter().map(|x| w.held(x, 0)).collect(); let m = h.iter().map(|h| w.mint_of(h.note.cm(), K)).collect(); COIN.set(issue(w, m, K)); w.ripen(); h }
pub type In<'b> = (&'b Acct, Option<Held>, &'b Acct, u64);
impl<'a> Fx<'a> { pub fn alg(&self) -> u64 { self.w.c.p.alg } pub fn ctx(&self) -> Ctx { self.w.c.anchor().unwrap() }
    pub fn draft(&mut self, a: &[In]) -> Draft { self.w.draft(X::default(), a) }
    /// raw actions: (scope, sw, signer and key number); the key path is looked up in the spent policy
    pub fn raw(&mut self, d: &Draft, s: &[(Scope, u64, Option<(&Acct, usize)>)]) -> Vec<Act> { let (fa, fs) = self.w.ps.sigs().filler();
        let mut o: Vec<Act> = d.plans.iter().zip(s).map(|(p, (sc, sw, k))| { let mut q = Act { inp: p.inp.clone(), out: p.out, sc: sc.words(), sw: *sw, row: Row { ak: fa, sig: fs.clone(), ..Default::default() }, hook: Z }; if let Some((x, k)) = k { self.sign(&mut q, &d.sh, &p.policy, &x.keys[*k]); } q }).collect(); self.w.paths(&self.ctx(), &mut o); o }
    pub fn sign(&self, q: &mut Act, sh: &Dg, p: &Policy, k: &Key) { let (i, m) = (p.index(&k.ak).unwrap_or(0), msg(sh, &q.sc)); q.row = Row { act: 1, idx: i as u64, path: p.path(i), ak: k.ak, uw: p.keys[i].1, msg: m, sig: self.w.ps.sigs().sign(k, &m, &[3; 4]), raw: None }; }
    pub fn all(&self, d: &Draft) -> Scope { self.w.scope(d, 0, 2 * d.tx.m() as u16 - 1) }
    /// one range, one run, signed at action 0
    pub fn one(&mut self, d: &Draft, x: &Acct) -> Vec<Act> { let s = self.all(d); let v: Vec<_> = (0..d.plans.len()).map(|i| (s, (i == 0) as u64, (i == 0).then_some((x, 0)))).collect(); self.raw(d, &v) }
    pub fn wits(&mut self, d: &mut Draft, a: &[Act]) -> Vec<Wit> { let c = self.ctx(); self.w.wits(d, &c, a) }
    pub fn send(&mut self, t: &Tx, x: &[Wit]) -> R { let s = self.w.prove(x)?; self.w.mine(vec![], &[t.clone()], &s).map_err(|e| vec![e]) }
    pub fn go(&mut self, d: &mut Draft, a: &[Act]) -> R { let x = self.wits(d, a); self.send(&d.tx, &x) }
    pub fn honest(&mut self, k: usize) -> (Draft, Vec<St>) { let a = self.a; let mut d = self.draft(&[(a, Some(self.n[k]), a, K / 2), (a, None, a, K / 2)]); let q = self.one(&d, a); let x = self.wits(&mut d, &q); let s = self.w.prove(&x).unwrap(); (d, s) }
    pub fn set_nf(&self, d: &mut Draft, a: usize, nf: Dg) { d.plans[a].out.rho = nf; let c = &mut d.tx.cells[a / 2]; (c.nf[a % 2], c.cm[a % 2]) = (nf, d.plans[a].out.cm()); self.w.rehash(d); }
    /// (cm, nf) as the circuit computes them once wire n is cut and fed with h
    pub fn hooked(&self, s: &Spend, n: E, h: Dg) -> (Dg, Dg) { let f = |k: E, x: Dg| if k == n { h } else { x }; let pl = pol(f("spend.alg", [self.alg(); 4])[0], s.t, &s.kr); let pk = pk(&f("spend.ow", ow(&s.nk, &f("spend.pol", pl))), &s.bl);
        let cm = f("spend.cm", hk("cm", &[&[f("spend.ver", Z)[0], s.v][..], &s.rho, &s.rcm, &f("spend.pk", pk)].concat())); (cm, nf(&f("spend.nf.nk", s.nk), &f("spend.nf.rcm", s.rcm), &f("spend.nf.lam", lam(&cm, &s.meta)), &f("spend.nf.bl", s.bl))) }
    pub fn go_hooked(&mut self, d: &mut Draft, n: E, h: [Dg; 2]) -> R { let mut ps = vec![]; for j in 0..2 { let cm = self.hooked(&d.plans[j].inp, n, h[j]).0; let f = self.w.c.find(&cm); if let Some(f) = f.first() { d.plans[j].inp.meta = f.2; } ps.push(f.first().and_then(|f| self.w.c.path(self.ctx().h, f.0, f.1)));
            let nf = self.hooked(&d.plans[j].inp, n, h[j]).1; self.set_nf(d, j, nf); } let mut q = self.one(d, self.a); for j in 0..2 { q[j].hook = h[j]; q[j].inp.path = ps[j].clone().unwrap_or_default(); } self.go(d, &q) }
    /// a lone cell i of m, two attacker dummies, range [2i, 2i + 1]; edit, then every digest and signature is recomputed
    pub fn rel(&mut self, i: u64, m: u64, edit: impl Fn(&mut Wit)) -> R { let a = self.a; let d = self.draft(&[(a, None, a, 0), (a, None, a, 0)]); let s = Scope { lo: 2 * i as u16, hi: 2 * i as u16 + 1, d: 72, cap: 0 }; let q = self.raw(&d, &[(s, 1, Some((a, 0))), (s, 0, None)]);
        let mut w = Wit { x: Stmt { alg: self.alg(), i, m, h: 8, sh: d.sh, ..Default::default() }, lin: Link::closed(OFF, [1; 4]), a: [q[0].clone(), q[1].clone()], salt_out: [2; 4], sim: None }; edit(&mut w);
        for j in 0..2 { let q = &mut w.a[j]; w.x.nf[j] = q.inp.nf(self.alg()); q.out.rho = w.x.nf[j]; w.x.cm[j] = q.out.cm(); if q.row.act > 0 { self.sign(q, &d.sh, &a.policy, &a.keys[j]); } }
        w.x.root = climb(w.a[0].inp.lam(self.alg()), &vec![Default::default(); self.w.c.p.depth()]); if i > 0 { w.x.lk[0] = w.lin.hash(); } if w.x.i + 1 < w.x.m { w.x.lk[1] = state_out(&self.w.c.p, &w).hash(); }
        let s = self.w.ps.prove(&w, &Z)?; if self.w.ps.verify(&s.bytes, &[w.x.digest()]) { Ok(()) } else { Err(vec!["verify"]) } }
    pub fn block(&mut self, t: &[Tx], s: &[St]) -> Block { without(self.del, || self.w.c.assemble(self.w.ps, vec![], [5; 4], t, s, 1)).unwrap() }
    pub fn apply(&mut self, b: &mut Block) -> R { without(self.del, || self.w.c.finish(self.w.ps.v(), b)); self.w.c.apply(self.w.ps.v(), b).map_err(|e| vec![e]) }
    /// a block with the coinbase edited
    pub fn cb(&mut self, f: impl FnOnce(&mut Tx, &mut Self)) -> R { let mut b = self.block(&[], &[]); let mut t = Tx::decode(&self.w.c.p, &b.txs[0]).unwrap(); f(&mut t, self); b.txs[0] = t.encode(); self.apply(&mut b) }
    pub fn xsign(&self, t: &mut Tx, ty: u8) { let sh = t.sighash(self.w.c.branch(), &self.w.c.prevs(&t.x).unwrap()); t.xauth = (0..t.x.ins.len()).map(|i| (ty, ideal_sign(&XK, &t.xdigest(self.w.c.branch(), &sh, i, ty)))).collect(); } }
pub fn run(mk: &(dyn Fn(&Params) -> Box<dyn Ps> + Sync), a: &Atk, off: &[E]) -> R { without(off, || { let mut p = Params { max_stamps: 1 << 18, ..Params::new(1, false) }; (a.par)(&mut p); let ps = mk(&p); let sg = ps.sigs(); let (v, q, t) = (Acct::new(sg, 1, 1, 1), Acct::new(sg, 2, 2, 5), Acct::new(sg, 3, 1, 2));
    let mut w = World::new(&*ps, NfSet::default(), 5); let n = without(&[], || start(&mut w, &[&v, &v, &q, &q, &t, &t])); set_hints(vec![]); let r = (a.f)(&mut Fx { w, v: &v, q: &q, a: &t, n, del: &a.del }); set_hints(vec![]); r }) }
/// Each attack fails with all checks in place, fails with any one of its checks kept, and wins once all are deleted.
pub fn suite(mk: &(dyn Fn(&Params) -> Box<dyn Ps> + Sync)) { let l: Vec<Atk> = cells::list().into_iter().chain(chain::list()).chain(relay::list()).filter(|a| !KEYED || a.del != ["com.tie"]).collect(); let (next, bad) = (std::sync::atomic::AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    std::thread::scope(|s| for _ in 0..rayon::current_num_threads() { s.spawn(|| while let Some(a) = l.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) { let (b, w) = (run(mk, a, &[]), run(mk, a, &a.del));
        let part = a.del.len() > 1 && a.del.iter().any(|k| run(mk, a, &a.del.iter().copied().filter(|x| x != k).collect::<Vec<_>>()).is_ok()); println!("{} {:?}: all checks {b:?}, deleted {w:?}", a.name, a.del); if b.is_ok() || w.is_err() || part { bad.lock().unwrap().push(a.name); } }); });
    println!("{} attacks", l.len()); assert_eq!(*bad.lock().unwrap(), Vec::<E>::new()); }
