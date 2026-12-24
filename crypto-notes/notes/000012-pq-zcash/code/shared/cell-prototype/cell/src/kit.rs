//! Test world: accounts with openings kept out of band, filler for compact and rest.
use crate::{build::*, ledger::*, objects::*, proofs::*, relation::*, signature::*, tx::*}; use base::*;
pub struct Acct { pub keys: Vec<Key>, pub policy: Policy, pub nk: Dg }
#[derive(Clone, Copy, Default)] pub struct Held { pub note: Note, pub bl: Dg }
pub struct World<'a, B: Xb = NfSet> { pub ps: &'a dyn Ps, pub c: Chain<B>, pub r: Rng }
#[derive(Clone)] pub struct Draft { pub tx: Tx, pub plans: Vec<Plan>, pub outs: Vec<Held>, pub sh: Dg, pub public: i64 }
impl Acct { pub fn new(sg: &Sigs, seed: u64, t: u64, n: u64) -> Acct { let mut keys: Vec<Key> = (0..n).map(|i| sg.gen(&[seed, i, 0, 0], b"m/0")).collect(); keys.sort_by_key(|k| bytes(&k.ak));
        Acct { policy: Policy::new(t, &keys.iter().map(|k| (k.ak, h2("uw", &bytes(&k.ak)))).collect::<Vec<_>>(), |i| [seed, i as u64, 7, 7]).unwrap(), keys, nk: [seed, 9, 9, 9] } }
    pub fn pk(&self, alg: u64, bl: &Dg) -> Dg { pk(&ow(&self.nk, &self.policy.pol(alg)), bl) }
    pub fn spend(&self, h: &Held, meta: Meta) -> Spend { Spend { t: self.policy.t, kr: self.policy.kr(), nk: self.nk, bl: h.bl, v: h.note.v, rho: h.note.rho, rcm: h.note.rcm, meta, path: vec![] } } }
impl<'a, B: Xb> World<'a, B> {
    pub fn new(ps: &'a dyn Ps, xb: B, seed: u64) -> Self { World { ps, c: Chain::new(ps.params(), xb), r: Rng::new(seed) } }
    pub fn fill(&mut self, n: usize) -> Vec<u8> { shake("fill", &bytes(&self.r.dg()), n) }
    pub fn held(&mut self, a: &Acct, v: u64) -> Held { let bl = self.r.dg(); Held { note: Note { v, rho: self.r.dg(), rcm: self.r.dg(), pk: a.pk(self.c.p.alg, &bl) }, bl } }
    pub fn mint_of(&mut self, cm: Dg, mu: u64) -> Mint { let n = self.c.p.clen; Mint { mu, cm, n: [0; NL], c: self.fill(n), out: self.fill(OUT), mem: self.fill(MEM) } }
    pub fn mine(&mut self, mints: Vec<Mint>, txs: &[Tx], st: &[St]) -> Result<(), E> { let n = self.r.dg()[0]; let one; let st = if st.len() > 2 || st.iter().map(|s| s.bytes.len()).sum::<usize>() > 1 << 17 { one = [self.ps.and(st).and_then(|s| self.ps.seal(&s)).ok_or("seal")?]; &one } else { st }; let b = self.c.assemble(self.ps, mints, [5; 4], txs, st, n)?; self.c.apply(self.ps.v(), &b) }
    pub fn skip(&mut self, n: u64) { for _ in 0..n { self.mine(vec![], &[], &[]).unwrap(); } }
    /// mine until the present tip is under the wallet anchor
    pub fn ripen(&mut self) { let t = self.c.tip(); while self.c.anchor().map_or(true, |c| c.h < t) { self.skip(1); } }
    pub fn mint(&mut self, to: &[(&Acct, u64)]) -> Vec<Held> { let mut o = vec![]; for ch in to.chunks(16) { let h: Vec<Held> = ch.iter().map(|x| self.held(x.0, 0)).collect(); let m = h.iter().zip(ch).map(|(h, x)| self.mint_of(h.note.cm(), x.1)).collect(); self.mine(m, &[], &[]).unwrap(); o.extend(h); } self.ripen(); o }
    /// actions: (spending account, note or dummy, receiving account, value)
    pub fn draft(&mut self, x: X, a: &[(&Acct, Option<Held>, &Acct, u64)]) -> Draft { let (mut plans, mut outs) = (vec![], vec![]);
        for (f, h, to, v) in a { let inp = match h { Some(h) => f.spend(h, self.c.find(&h.note.cm()).first().map_or(Meta::default(), |x| x.2)), None => { let d = self.held(f, 0); f.spend(&d, Meta::default()) } }; let o = self.held(to, *v); outs.push(o); plans.push(Plan { policy: f.policy.clone(), inp, out: o.note }); }
        let n = self.c.p.clen; let cells = (0..a.len() / 2).map(|_| Cell { n: self.fill(NL).try_into().unwrap(), hdr: [self.r.dg()[0], self.r.dg()[0]], c: self.fill(n), out: self.fill(OUT), mem: self.fill(MEM), ..Default::default() }).collect();
        let mut d = Draft { tx: Tx { x, cells, ..Default::default() }, plans, outs, sh: Z, public: 0 }; self.recore(&mut d); d }
    /// recompute nf, cm and sh after editing plans
    pub fn recore(&self, d: &mut Draft) { for (i, (nf, cm)) in core(self.c.p.alg, &d.plans).into_iter().enumerate() { (d.tx.cells[i].nf, d.tx.cells[i].cm) = (nf, cm); for j in 0..2 { d.plans[2 * i + j].out.rho = nf[j]; d.outs[2 * i + j].note = d.plans[2 * i + j].out; } } self.rehash(d) }
    pub fn rehash(&self, d: &mut Draft) { let pv = self.c.prevs(&d.tx.x).unwrap(); (d.sh, d.public) = (d.tx.sighash(self.c.branch(), &pv), d.tx.x.public(&pv) as i64); }
    pub fn phi(&self, d: &Draft) -> u64 { phi(d.tx.m(), &d.tx.x, self.c.anchor().unwrap().b, self.c.p.bx) }
    /// tightest scope: cap = phi, D = h + 64
    pub fn scope(&self, d: &Draft, lo: u16, hi: u16) -> Scope { Scope { lo, hi, d: self.c.anchor().unwrap().h as u32 + 64, cap: if lo == 0 { self.phi(d) } else { 0 } } }
    pub fn approve(&mut self, d: &Draft, sc: Scope, a: &Acct, who: &[usize]) -> Vec<Approval> { who.iter().map(|i| Approval { sc, ak: a.keys[*i].ak, sig: self.ps.sigs().sign(&a.keys[*i], &sc.msg(&d.sh), &self.r.dg()) }).collect() }
    pub fn acts(&self, d: &Draft, c: &Ctx, scopes: &[Scope], ap: &[Approval]) -> Option<Vec<Act>> { let mut a = acts(self.ps.sigs(), &d.sh, 0, &d.plans, scopes, ap)?; self.paths(c, &mut a); Some(a) }
    pub fn paths(&self, c: &Ctx, a: &mut [Act]) { for q in a { if let Some(f) = self.c.find(&q.inp.cm(self.c.p.alg)).iter().find(|f| f.2 == q.inp.meta) { q.inp.path = self.c.path(c.h, f.0, f.1).unwrap_or_default(); } } }
    pub fn wits(&mut self, d: &mut Draft, c: &Ctx, a: &[Act]) -> Vec<Wit> { d.tx.set_anchor(c.h); let s = self.r.dg(); d.tx.s = [s[0], s[1]]; let r = &mut self.r; cells(&self.c.p, &mut d.tx, c, &d.sh, d.public, 0, Link::first(d.public), a, &mut |_, _| r.dg()).0 }
    pub fn prove(&mut self, w: &[Wit]) -> Result<Vec<St>, Vec<E>> { w.iter().map(|w| self.ps.prove(w, &self.r.dg())).collect() }
    /// ranges: (lo, hi, [(account, signers)]); signs and builds the witnesses at the wallet anchor
    pub fn make(&mut self, d: &mut Draft, ranges: &[(u16, u16, Vec<(&Acct, Vec<usize>)>)]) -> Vec<Wit> { let (mut sc, mut ap, c) = (vec![], vec![], self.c.anchor().unwrap());
        for (lo, hi, s) in ranges { let x = self.scope(d, *lo, *hi); sc.push(x); for (a, w) in s { ap.extend(self.approve(d, x, a, w)); } } let a = self.acts(d, &c, &sc, &ap).expect("rows"); self.wits(d, &c, &a) } }
/// leaf shapes for the small and the large note tree
pub const SHAPE_SMALL: &str = if KEYED { "10,26,1,1,8,0,336,5,13,40,14,4,13,15,17/74,590,4@1" } else { "10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1" };
pub const SHAPE_LARGE: &str = if KEYED { "10,26,1,1,8,0,352,5,13,40,16,4,13,15,18/77,605,4@2" } else { "10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3@2" };
pub fn rows_env() -> (String, String) { (std::env::var("ROWS").unwrap_or("ap".into()), std::env::var("SHAPE").unwrap_or(SHAPE_SMALL.into())) }
