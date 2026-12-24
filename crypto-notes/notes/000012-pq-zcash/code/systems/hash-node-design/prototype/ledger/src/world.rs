//! A test world: one chain, one relay pool, and users with a device and a wallet each.
//! Seeds and the hosts' fresh bytes come from a generator with a fixed seed, and provers get no hedge key.
use crate::{body::*, chain::*, device::*, keys::*, pool::*, prove::*, wallet::*, *};
use base::Rng;
use circuits::{ml, registry::{self, *}, sync::cache, tower::Tower, wallet::{flows::{Approval, Held, Prover, Ranks}, open::Signed, sig::Scheme}};
use delivery::Dk;
use step::{Coins, Entry, Object, Registry, System};

pub struct User<K: Dk> { pub seed: Dg, pub dev: Device, pub w: Wallet<K>, pub history: History }
pub struct World<K: Dk> { pub cf: Config, pub reg: &'static Registry, pub null: Object, pub pv: Prover<'static>, pub c: Chain, pub pool: Pool, pub users: Vec<User<K>>, pub rng: Rng, /** values without proofs in each block */ pub filler: usize }

pub fn config(rules: &Rules, system: System, shapes: Shapes) -> Config { Config { p: rules.p, shapes, system, cyclic: false, tower: true } }
/// A registry whose Pay exports any root, to test the rules that do not depend on facts being true.
pub fn granting(cf: &Config) -> Registry { let mut t = vec![registry::wallet(cf, &[J], &[]).swap_remove(0), Entry::new(PAY, "pay", cf.shapes.c, (56, 184), &[NULL, PAY], 1, 4, circuits::standin::app(2, false))];
    t.extend(tower(&cf.shapes, &[PAY])); from_table(cf, t) }

impl<K: Dk> World<K> {
    pub fn new(rules: Rules, cf: Config, reg: &'static Registry, seed: u64) -> World<K> { let mut pv = Prover::new(reg, &cf, Coins::default()); if rules.shift > 0 { pv.ranks = Ranks::ML; }
        World { cf, reg, null: pv.null.obj.clone(), pv, c: Chain::new(rules), pool: Pool::default(), users: vec![], rng: Rng::new(seed), filler: 0 } }
    pub fn scheme(&self) -> Scheme { scheme(&self.cf) }
    pub fn tower(&self) -> Tower<'static> { Tower::new(self.reg, self.cf.shapes, Coins::default()) }
    /// A user with n single accounts.
    pub fn user(&mut self, n: u64) -> usize { let seed = self.rng.dg(); let dev = Device::new(seed, self.scheme()); let w = Self::restore(&dev, n, &[]); self.users.push(User { seed, dev, w, history: History::new(&self.cf.p, 1) }); self.users.len() - 1 }
    /// A wallet from the seed and the descriptions of shared accounts.
    pub fn restore(dev: &Device, n: u64, shared: &[Za]) -> Wallet<K> { Wallet::new((0..n).map(|i| dev.single(1, i)).chain(shared.iter().cloned()).map(|z| { let h = dev.hedge(&z); Acct::new(z, Some(h)) }).collect()).unwrap() }
    /// A shared account of these users; the first one's wallet holds it. Returns its index there.
    pub fn share(&mut self, ver: u8, t: u8, members: &[usize]) -> usize { let z = self.rng.dg(); let za = enrol(ver, t, b"shared", &members.iter().map(|u| &self.users[*u].dev).collect::<Vec<_>>(), &z);
        let u = &mut self.users[members[0]]; let h = u.dev.hedge(&za); u.w.accts.push(Acct::new(za, Some(h))); u.w.accts.len() - 1 }
    pub fn address(&self, u: usize, a: usize) -> Address { self.users[u].w.accts[a].address() }
    pub fn payee(&self, u: usize, v: u64) -> Payee { Payee { to: self.address(u, 0), v, text: b"thanks".to_vec(), record: true } }
    pub fn script(&self, u: usize, n: u32) -> Dg { ideal::script(&self.users[u].dev.transparent_key(0, n)) }
    /// Apply a block and let pool and wallets follow; `balanced` tests that the wallets' notes add up to the pool's balance.
    pub fn apply(&mut self, b: Block) -> Res<()> { let b = self.c.finish(b); self.c.apply(self.reg, &b)?; self.follow(); Ok(()) }
    pub fn follow(&mut self) { self.pool.sweep(&self.c); for u in &mut self.users { u.w.scan(&self.c); } }
    pub fn balanced(&self) -> bool { self.users.iter().map(|u| u.w.balance() as i128).sum::<i128>() == self.c.pool }
    pub fn block(&mut self) -> Block { Block { filler: (0..self.filler).map(|_| self.rng.dg()).collect(), ..Default::default() } }
    pub fn mint(&mut self, to: &[(usize, usize, u64)]) { for m in to.chunks(16) { let mut b = self.block(); b.mints = m.iter().map(|x| { let a = self.address(x.0, x.1); Mint { pk: a.pk, dv: a.dv, v: x.2 } }).collect(); self.apply(b).unwrap(); } }
    pub fn idle(&mut self, n: u64) { for _ in 0..n { let b = self.block(); self.apply(b).unwrap(); } }
    /// Empty blocks until what the tip holds can be spent.
    pub fn settle(&mut self) { let t = self.c.tip(); while self.c.rules.default_anchor(self.c.tip()) < t { self.idle(1); } }
    /// Mine the groups of pooled versions, one stamp each.
    pub fn mine(&mut self, groups: &[Vec<Dg>]) -> Res<()> { let b = self.block(); let b = self.pool.fill(&self.tower(), &self.c, groups, b).ok_or("no stamp")?; self.apply(b) }
    pub fn mine_all(&mut self) -> Res<()> { let g = self.pool.ready(&self.c); self.mine(&[g]) }
    /// Undo n blocks; their versions do not return by themselves.
    pub fn undo(&mut self, n: usize) -> Vec<Block> { let b = (0..n).map(|_| (*self.c.pop()).clone()).collect(); self.follow(); b }
    pub fn build(&mut self, u: usize, accts: &[usize], pays: &[Payee]) -> Res<Plan> { let z = self.rng.dg(); self.users[u].w.build(&self.c, accts, None, pays, X::default(), vec![], 1, &z) }
    /// The holder's host shows mask m to the signers' devices, whose users are careful.
    pub fn approve(&self, p: &Plan, m: usize, holder: usize, signers: &[usize], into: &mut Approved) -> Res<()> { let w = &self.users[holder].w; let q = p.request(m, w); let mut sigs = vec![];
        for s in signers { let a = self.users[*s].dev.approve::<K>(&self.c.rules, &q, |s| careful(&self.c.rules, s))?;
            for (i, (index, sig)) in a.sigs.into_iter().enumerate() { let k = &w.accts[p.drafts[m].accts[i]]; sigs.push(Signed { policy: k.keys.policy(&k.za), index, sig }); }
            if !a.transparent.is_empty() { into.auth = a.transparent; } into.ml.extend(a.ml.into_iter().map(|x| (a.screen.msg, x.0, x.1))); }
        sigs.sort_by_key(|s| (s.policy.ak, s.index)); into.masks.push(Approval { positions: p.drafts[m].at.keys().copied().collect(), signers: sigs }); Ok(()) }
    /// The user's host brings its history up to the tip.
    pub fn session(&mut self, u: usize) -> Res<Vec<(usize, f64)>> { let (mut pv, u) = (cache::Prover::new(self.reg, Coins::default()), &mut self.users[u]); u.history.session(&mut pv, &self.c, &u.w)?; Ok(pv.log) }
    pub fn ready(&mut self, u: usize, items: &[circuits::wallet::open::Item]) -> Res<Option<Held>> { self.session(u)?; self.users[u].history.ready(&mut cache::Prover::new(self.reg, Coins::default()), &self.pv, items) }
    pub fn view(&self, u: usize, h: i64) -> View<'_> { View::new(&self.c, h, self.users[u].history.settled()) }
    /// Prove a version at the default anchor and expiry.
    pub fn prove(&mut self, u: usize, p: &Plan, a: &Approved, fee: u64) -> Res<(Version, Held)> { let (h, x) = draw(&self.c, p)?; self.prove_at(u, p, a, h, x, fee) }
    pub fn prove_at(&mut self, u: usize, p: &Plan, a: &Approved, h: i64, x: u64, fee: u64) -> Res<(Version, Held)> { let o = p.opened(); let mut ready = self.ready(u, &o.items)?;
        for x in &a.ml { ready = Some(ml::absorb(&self.pv, ml::Class::F, ready.as_ref().unwrap_or(&self.pv.null), &x.1, &x.0, &x.2).ok_or("no signature fact")?); }
        let (tx, view) = (p.version(&self.cf.p, x, fee, &a.auth), self.view(u, h)); let held = self.pv.pay(&o, &a.masks, ready.as_ref(), &view.draw(&tx)).ok_or("no proof")?; Ok((release(tx, h, &held), held)) }
    pub fn send(&mut self, v: Version) -> Res<Dg> { self.pool.admit(self.reg, &self.c, v, false) }
    /// Approve with the signers, prove and relay: a first release.
    pub fn finish(&mut self, u: usize, p: &Plan, signers: &[usize]) -> Res<Dg> { let mut a = Approved::default(); self.approve(p, 0, u, signers, &mut a)?; first(&self.c, p, draw(&self.c, p)?.1)?; let v = self.prove(u, p, &a, 0)?.0; self.send(v) }
    pub fn pay(&mut self, u: usize, to: usize, v: u64) -> Res<Dg> { let p = self.build(u, &[0], &[self.payee(to, v)])?; self.finish(u, &p, &[u]) }
    /// Lay out a joint payment. Each party is a user with what it gives; the first pays the fee and makes the payments in common.
    pub fn joint(&mut self, parties: &[(usize, Vec<Payee>, u64)], com: Vec<Payee>, flo: u64) -> Res<Plan> { let (r, h) = (self.c.rules.clone(), self.c.rules.default_anchor(self.c.tip())); let mut c = 1;
        loop { let phi = r.phi0(c, &X::default());
            let shares = parties.iter().enumerate().map(|(m, (u, pays, gives))| { let gives = gives + if m == 0 { phi } else { 0 };
                Ok(Share { accts: vec![0], inputs: self.users[*u].w.select(&r, &[0], h, gives + pays.iter().map(|p| p.v).sum::<u64>(), &[])?, pays: pays.clone(), gives }) }).collect::<Res<Vec<_>>>()?;
            let needs = shares.iter().enumerate().map(|(m, s)| s.needs(m, 0)).collect::<Res<Vec<_>>>()?; let n = cells(&needs, com.len()); if n > c { c = n; continue; }
            let t = Terms { com: com.clone(), flo, dl: r.default_x(h) + r.long, vbal: phi as i64, layout: layout(&needs, com.len(), c, &self.rng.dg())?, ..Default::default() }; let (mut drafts, mut made) = (vec![], None);
            for (m, s) in shares.iter().enumerate() { let u = &self.users[parties[m].0]; let rnd = u.w.randomness(&self.c, h, s, &t, &self.rng.dg()); drafts.push(u.w.draft(&r, m, s, &t, &rnd)?);
                if m == 0 && !com.is_empty() { made = Some(make_common::<K>(&u.dev, &t, &rnd)?); } }
            return Ok(Plan::new(&self.c, t, drafts, made, h)); } }
    /// The sends of Section A.7: padded parts, b, each party's facts, and the version that the fee payer assembles.
    pub fn co_pay(&mut self, users: &[usize], p: &Plan) -> Res<(Version, Held)> { let (o, n) = (p.opened(), users.len()); let session: Vec<Dg> = users.iter().map(|_| self.rng.dg()).collect();
        let seats = seats::<K>(&facts::values::shared(&o.m, &o.com, o.flo), &session); let com: Vec<usize> = p.made.iter().flat_map(|x| x.at.keys().copied()).collect();
        let views: Vec<_> = (0..n).map(|m| o.view(&p.drafts[m].at.keys().copied().chain(com.iter().copied().filter(|_| m == 0)).collect::<Vec<_>>())).collect(); let mut parts = vec![];
        for m in 0..n { let mut a = Approved::default(); self.approve(p, m, users[m], &[users[m]], &mut a)?;
            if let (0, Some(x)) = (m, &p.made) { let sig = Device::new(x.seed, self.scheme()).sign_throwaway(&o.msg(&com)).ok_or("no signature")?; a.masks.push(Approval { positions: com.clone(), signers: vec![Signed { policy: x.za.keys().policy(&x.za), index: 0, sig }] }); }
            let (h, s) = self.pv.part(&views[m], &a.masks, &seats[m], None).ok_or("no part")?; parts.push((h, s, seats[m].tags())); }
        let b = self.pv.close(&o.view(&[]), &parts).ok_or("no bundle")?; let (h, x) = draw(&self.c, p)?; let tx = p.version(&self.cf.p, x, 0, &[]);
        let ready = (0..n).map(|m| self.ready(users[m], &views[m].items)).collect::<Res<Vec<_>>>()?;
        let own = |m: usize| self.pv.own_facts(&views[m], ready[m].as_ref(), &self.view(users[m], h).draw(&tx)).ok_or("no facts"); let view = self.view(users[0], h);
        let held = if n == 2 && p.cells() == 1 { self.pv.join_cell(&own(1)?[0], &b, &views[0], ready[0].as_ref(), &view.draw(&tx)) }
            else { self.pv.assemble(&(0..n).map(own).collect::<Res<Vec<_>>>()?.concat(), &b, &o.view(&[]), &tx.facts(), &view.draw(&tx)) }.ok_or("no proof")?;
        Ok((release(tx, h, &held), held)) }
    /// With the granting registry: an object for any version.
    pub fn grant(&self, tx: Tx, h: i64) -> Version { let m = sighash_of(&tx.effecting(), &self.c.spent_coins(&tx).unwrap_or_default());
        let o = self.reg.step(PAY, version_rank(self.c.rules.rung(&tx)) + self.c.rules.shift, &[&self.null], &(tx.vd(&m), self.c.anchor(h).digest()), &Coins::default()).unwrap(); Version { tx, h, object: o.encode() } }
    /// A block over versions that no relay has tested, with one stamp at the anchor after block h.
    pub fn force(&mut self, v: &[Version], h: i64) -> Res<Block> { use circuits::tower::{Piece, Target}; use facts::tree::Tree;
        let mut l: Vec<([u8; 32], Piece)> = v.iter().map(|x| { let m = sighash_of(&x.tx.effecting(), &self.c.spent_coins(&x.tx).unwrap_or_default()); let (vd, anc) = (x.tx.vd(&m), self.c.anchor(x.h).digest());
            Ok((delivery::hash::by(&x.tx.txid()), Piece { obj: self.reg.decode(&x.object, &facts::values::at(&vd, &anc)).ok_or("object")?, tree: Tree::leaf(vd), anc })) }).collect::<Res<_>>()?; l.sort_by_key(|x| x.0);
        let (ring, t) = (self.c.ring_at(h), self.tower()); let to = Target { anc: *self.c.anchor(h), ring: &|a| ring.find(a) };
        let d = t.descend(&l.iter().map(|x| &x.1).collect::<Vec<_>>(), &[], &[], &to, &l.iter().map(|x| x.1.tree.root).collect::<Vec<_>>()).ok_or("no stamp")?;
        let mut b = self.block(); b.txs = v.iter().map(|x| x.tx.clone()).collect(); b.stamps.push(Stamp { h, object: t.seal(&d).ok_or("no stamp")?.obj.encode() }); Ok(b) }
}
