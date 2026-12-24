//! Attacks. Each must lose against the rules, lose while any one of its checks is kept, and win once all are deleted.
pub mod consensus;
pub mod device;
pub mod host;
pub mod proofs;
pub mod relay;
pub mod scan;

use crate::{account::*, host::*, proofs::*, request::Part, rules::*, scheme::{self, Root, Signature}, tx::*, world::*, xsig};
use base::{without, Dg, Z};
use kem::Kem;
use values::{value, *};

pub const K1: u64 = 1_000_000;
pub type Run<K> = Box<dyn Fn(&mut Fx<K>) -> R<()> + Sync>;
pub struct Attack<K: Kem> { pub name: E, pub deleted: Vec<E>, pub run: Run<K> }
pub fn attack<K: Kem>(name: E, deleted: &[E], run: impl Fn(&mut Fx<K>) -> R<()> + Sync + 'static) -> Attack<K> {
    Attack { name, deleted: deleted.to_vec(), run: Box::new(run) }
}
pub fn list<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    [consensus::list(s), proofs::list(s), device::list(s), host::list(s), relay::list(s), scan::list(s)].into_iter().flatten().collect()
}
pub fn wins(b: bool) -> R<()> { if b { Ok(()) } else { Err(vec!["no gain"]) } }

/// v: an honest single account; q: a 2-of-3 account of v, m and the attacker; a: the attacker, who holds its own seed
/// and every viewing key. Each account has two notes worth K1, and v and a have one transparent coin each.
pub struct Fx<K: Kem> { pub w: World<K>, pub v: usize, pub m: usize, pub a: usize, pub q: Za, pub coin_v: Coin, pub coin_a: Coin }
pub const Q: usize = 1;
impl<K: Kem> Fx<K> {
    /// Every run has its own seeds, since ideal signatures are logged for the whole process.
    pub fn new(s: &Setup) -> Fx<K> {
        static RUN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1000);
        Fx::on(World::new(s, RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed)))
    }
    pub fn on(mut w: World<K>) -> Fx<K> {
        without(&[], || {
            let (v, m, a) = (w.person(), w.person(), w.person());
            let q = w.enrol(&[v, m, a], 2, 0).unwrap();
            for (p, acc) in [(v, 0), (v, Q), (a, 0)] { w.fund(p, acc, &[K1, K1]); }
            let (coin_v, coin_a) = (w.fund_coin(v, 0, K1), w.fund_coin(a, 0, K1));
            w.empty(32);
            for p in [v, m, a] { w.sync(p); }
            Fx { w, v, m, a, q, coin_v, coin_a }
        })
    }
    pub fn su(&self) -> Suite { self.w.rules.design.suite() }
    pub fn fee(&self, c: u64, nx: u64) -> u64 { (2 * c + self.w.setup.wa + nx) * FEE_UNIT }
    pub fn request(&mut self, account: usize, values: &[u64]) -> Request {
        Request { accounts: vec![account], pays: values.iter().map(|v| self.w.payment(MINER, 0, *v)).collect(), ..Default::default() }
    }
    /// Build under the intact rules, on a copy of the host with no log.
    pub fn build(&mut self, p: usize, r: &Request) -> Session {
        without(&[], || {
            self.w.sync(p);
            let log = std::mem::take(&mut self.w.people[p].host.log);
            let s = self.w.people[p].host.build(&self.w.chain, r, None).unwrap();
            self.w.people[p].host.log = log;
            s
        })
    }
    /// An honest payment of v from account 0 of p, ready to be mined.
    pub fn honest(&mut self, p: usize, v: u64) -> Bundle { let r = self.request(0, &[v]); without(&[], || self.w.pay(p, &r, &[p]).unwrap()) }
    /// A signature made with p's seed, outside its device.
    pub fn sign(&self, p: usize, path: &KeyPath, msg: &Dg) -> Signature {
        let (seed, tv) = (self.w.people[p].device.leak(), self.w.rules.tv(path.ver).unwrap());
        let root = Root { suite: self.su(), seed: &seed, path: &path.encode(), tv: &tv };
        self.w.setup.scheme.sign(&root, msg, &scheme::Session { set: 1, firmware: Z, request: Z, draw: *msg }).unwrap()
    }
    pub fn seat(&self, p: usize) -> usize {
        let (seed, tv) = (self.w.people[p].device.leak(), self.w.rules.tv(1).unwrap());
        let kd = self.w.setup.scheme.kd(&Root { suite: self.su(), seed: &seed, path: &self.q.path.encode(), tv: &tv });
        self.q.members.iter().position(|m| m.kd == kd).unwrap()
    }
    /// A transaction to edit, from a Build on an account of p.
    pub fn forge(&mut self, p: usize, r: &Request) -> Forge {
        let s = self.build(p, r);
        let h = s.plan.height();
        let cells = Host::<K>::witnesses(&self.w.chain, &s).unwrap();
        let account = &self.w.people[p].host.accounts[r.accounts[0]].account;
        let signer = Signer { policy: account.policy.clone(), path: account.za.path, by: vec![(0, p)] };
        Forge { tx: s.transaction(), cells, signers: vec![signer], class: 0, anchor: h, coins: r.coins.clone(), mask: None, opened: None, session: s }
    }
    /// The attacker's own payment in c cells.
    pub fn own(&mut self, c: usize) -> Forge { let r = self.request(0, &vec![K1 / 100; c]); self.forge(self.a, &r) }
    pub fn subject(&self, f: &Forge) -> Subject {
        let prev = f.tx.x.ins.iter().map(|i| self.w.chain.coin(&i.outpoint).copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() })).collect();
        Subject { m: self.w.chain.derive(self.w.chain.next(), &f.tx, prev).mk, rk: f.tx.rks(), ..Default::default() }
    }
    pub fn masked(&self, f: &Forge, s: &Subject) -> Masked {
        let mask = f.mask.unwrap_or(full_mask(f.tx.c()));
        let msg = message(&s.m[f.class], mask);
        let quorums = f.signers.iter().map(|g| {
            Quorum { policy: g.policy.clone(), signed: g.by.iter().map(|(seat, p)| (*seat, self.sign(*p, &g.path, &msg))).collect() }
        }).collect();
        let cells = f.cells.iter().enumerate().filter(|x| mask >> x.0 & 1 == 1).map(|(cell, w)| {
            CellOpening { cell, pol: f.opened.unwrap_or([w.input[0].pol, w.input[1].pol]), mask: w.rk_mask, pad: [0; 15] }
        }).collect();
        Masked { class: f.class, quorums, cells }
    }
    /// Signs with leaked seeds and proves whatever the witnesses are.
    pub fn prove(&mut self, f: &mut Forge) -> R<Bundle> {
        let s = self.subject(f);
        let key = |c: &Coin| self.w.people[self.a].device.leak_x(0, c.path);
        f.tx.xauth = (0..f.tx.x.ins.len()).map(|i| (ALL, f.coins.get(i).map_or(Z, |c| xsig::sign(&key(c), &f.tx.x_message(&s.m[0], i, ALL))))).collect();
        let p = self.w.prover();
        let mut objects = f.cells.iter().map(|w| p.value(w, &Z)).collect::<R<Vec<_>>>()?;
        objects.push(p.authority(&s, &[self.masked(f, &s)], Kind::Authority, &Z)?);
        Ok(Bundle { tx: f.tx.clone(), objects })
    }
    pub fn mine(&mut self, f: &mut Forge) -> R<()> { let b = self.prove(f)?; self.mine_forged(&b) }
    /// Against forced provers in form 1, a deviating miner seals the forged transaction.
    pub fn mine_forged(&mut self, b: &Bundle) -> R<()> {
        let sealed = self.w.setup.form == Form::OneLayer && self.w.setup.proofs.force.load(std::sync::atomic::Ordering::Relaxed);
        self.w.mine(&[(b, sealed as u8)])
    }
    /// Brings facts, links, the amount out and the cells' fields in line with edited witnesses and fields.
    pub fn refit(&mut self, f: &mut Forge) {
        let (su, c) = (self.su(), f.cells.len());
        f.tx.cells.resize(c, f.tx.cells[0].clone());
        let prev = f.tx.x.ins.iter().map(|i| self.w.chain.coin(&i.outpoint).copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() })).collect();
        let out = self.w.chain.derive(self.w.chain.next(), &f.tx, prev).out as u64;
        for i in 0..c {
            if i > 0 { (f.cells[i].e[0], f.cells[i].e_mask[0]) = (f.cells[i - 1].sum_out(), f.cells[i - 1].next_mask); }
            let w = &mut f.cells[i];
            (w.fact.first, w.fact.last, w.fact.out) = ((i == 0) as u64, (i + 1 == c) as u64, if i == 0 { out } else { 0 });
            w.seal_fact(su);
            let t = &mut f.tx.cells[i];
            (t.nf, t.cm, t.rk, t.lk) = (w.fact.nf, w.fact.cm, w.fact.rk, w.fact.lk);
        }
    }
    /// Refits, with no gates and the first output set so that the transaction balances.
    pub fn balance(&mut self, f: &mut Forge) {
        f.cells[0].e = [0; 2];
        self.refit(f);
        let left = f.cells.last().unwrap().sum_out().wrapping_sub(value::OFFSET);
        f.cells[0].output[0].v = f.cells[0].output[0].v.wrapping_add(left);
        self.refit(f);
    }
    /// Moves the transaction to another signed height.
    pub fn move_to(&mut self, f: &mut Forge, h: u64) {
        (f.tx.x.expiry, f.anchor) = ((h + WINDOW as u64) as u32, h);
        for (w, at) in f.cells.iter_mut().zip(&f.session.places) {
            w.fact.root = self.w.chain.root(h);
            for j in 0..2 { if let Some((b, pos)) = at[j] { w.input[j].path = self.w.chain.path(b, pos, h); } }
        }
    }
    /// Note number i of an account, as an input under root(h).
    pub fn input(&self, p: usize, account: usize, i: usize, h: u64) -> value::Input {
        let host = &self.w.people[p].host;
        let (n, f) = (host.view.notes.iter().filter(|n| n.account == account).nth(i).unwrap(), &host.accounts[account].account.fvk);
        value::Input::new(self.su(), &f.pol, &f.nk, &n.bl, &n.note, n.meta, self.w.chain.path(n.height, n.pos, h))
    }
    /// The device of p is asked to approve this session.
    pub fn press(&mut self, p: usize, s: &mut Session) -> R<()> { one(self.w.press(p, s)) }
}

/// A policy and the (seat, person) pairs that sign for it.
#[derive(Clone)]
pub struct Signer { pub policy: Policy, pub path: KeyPath, pub by: Vec<(usize, usize)> }
#[derive(Clone)]
pub struct Forge {
    pub tx: Tx, pub cells: Vec<value::Witness>, pub signers: Vec<Signer>, pub class: usize, pub anchor: u64,
    pub coins: Vec<Coin>, pub mask: Option<u64>,
    /// the policies to which the authority proof opens every rk, if not those of the inputs
    pub opened: Option<[Dg; 2]>, pub session: Session,
}
pub fn whole(s: &mut Session, i: usize) -> (&mut Cell, &mut [crate::request::Spend; 2], &mut [crate::request::Create; 2]) {
    match &mut s.plan.approve.cells[i] { Part::Whole { cell, spend, create } => (cell, spend, create), _ => panic!("not an own cell") }
}

pub struct Outcome { pub name: E, pub deleted: Vec<E>, pub intact: R<()>, pub partly: bool, pub without: Option<R<()>> }
impl Outcome {
    pub fn ok(&self) -> bool { self.intact.is_err() && !self.partly && self.without.as_ref().is_none_or(|r| r.is_ok()) }
}
/// Runs one attack. setup makes fresh proofs for each run; with delete false, only the intact rules are tried.
pub fn run<K: Kem>(setup: &dyn Fn() -> Setup, a: &Attack<K>, delete: bool) -> Outcome {
    let go = |off: &[E]| {
        let mut fx = Fx::new(&setup());
        let r = without(off, || (a.run)(&mut fx));
        base::set_hints(vec![]);
        r
    };
    let intact = go(&[]);
    let kept = |k: &E| go(&a.deleted.iter().copied().filter(|x| x != k).collect::<Vec<_>>()).is_ok();
    let partly = delete && a.deleted.len() > 1 && a.deleted.iter().any(kept);
    Outcome { name: a.name, deleted: a.deleted.clone(), intact, partly, without: (delete && !a.deleted.is_empty()).then(|| go(&a.deleted)) }
}
/// The names of this crate's checks, read from its source.
pub fn checks() -> Vec<String> {
    let src = concat!(include_str!("../account.rs"), include_str!("../backend.rs"), include_str!("../chain.rs"), include_str!("../device.rs"),
        include_str!("../host.rs"), include_str!("../link.rs"), include_str!("../log.rs"), include_str!("../mempool.rs"), include_str!("../notes.rs"),
        include_str!("../scan.rs"), include_str!("../tx.rs"), include_str!("../world.rs"));
    let mut n: Vec<String> = ["req!(\"", "need(\"", "on(\""].iter()
        .flat_map(|p| src.split(p).skip(1).map(|s| s[..s.find('"').unwrap()].to_string())).collect();
    n.sort();
    n.dedup();
    n
}
