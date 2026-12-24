//! A test network: one chain, a miner, and users who each have a device and a host.
use crate::{account::*, backend::*, block::*, chain::*, device::*, host::*, notes::Address, proofs::*, request::Ref, rules::*, scheme::Scheme, tx::*, xsig};
use base::{Dg, Rng};
use kem::Kem;
use std::sync::Arc;

pub type R<T> = Result<T, Vec<E>>;
pub fn one<T>(r: Result<T, E>) -> R<T> { r.map_err(|e| vec![e]) }
pub const FEE_UNIT: u64 = 1000;
pub const ISSUANCE: u64 = 1 << 40;
pub const BRANCH: u32 = 0x5c01;

/// The design with its proofs and its signature.
#[derive(Clone)]
pub struct Setup { pub design: Design, pub r: usize, pub wa: u64, pub form: Form, pub d: usize, pub proofs: Arc<Backend>, pub scheme: Arc<dyn Scheme> }
impl Setup {
    pub fn branch<K: Kem>(&self) -> Branch {
        let b = Branch { id: BRANCH, start: 0, be: FEE_UNIT, d: self.d, bw: 1 << 40, wa: self.wa, r: self.r, form: self.form,
            seals: if self.form == Form::Bare { 0 } else { 2 }, payable: vec![1], ct: K::CT, dk: *K::id(), verifier: self.proofs.clone() };
        if self.form == Form::OneLayer { Branch { bw: b.capacity(), ..b } } else { b }
    }
    pub fn rules(&self, branches: Vec<Branch>) -> Rules {
        let rv = if self.design.flat() { self.r.min(15) } else { 15 };
        let version = |ver| KeyVersion { ver, text: format!("pq shielded test; {:?}; version {ver}; rv {rv}", self.design), rv };
        Rules { design: self.design, versions: vec![version(1), version(2)], branches, issuance: ISSUANCE }
    }
}

pub struct Person<K: Kem> { pub device: Device<K>, pub host: Host<K>, /** every page that the device showed */ pub pages: Vec<Page> }
pub struct World<K: Kem> { pub setup: Setup, pub rules: Arc<Rules>, pub chain: Chain, pub people: Vec<Person<K>>, pub rng: Rng, pub miner_key: Dg }
pub const MINER: usize = 0;

impl<K: Kem> World<K> {
    pub fn new(setup: &Setup, seed: u64) -> World<K> { World::with(setup, setup.rules(vec![setup.branch::<K>()]), seed) }
    pub fn with(setup: &Setup, rules: Rules, seed: u64) -> World<K> {
        kem::ready::<K>();
        let (rules, mut rng) = (Arc::new(rules), Rng::new(seed));
        let mut w = World { setup: setup.clone(), chain: Chain::new(rules.clone()), rules, people: vec![], miner_key: rng.dg(), rng };
        w.person();
        w
    }
    pub fn prover(&self) -> Arc<Backend> { self.setup.proofs.clone() }
    /// A new person with the single account of index 0.
    pub fn person(&mut self) -> usize {
        let device = Device::new(self.rng.dg(), Table::of(&self.rules), self.setup.scheme.clone(), self.rng.dg());
        let host = Host::new(&self.rules, 0, self.rng.dg());
        self.people.push(Person { device, host, pages: vec![] });
        let p = self.people.len() - 1;
        self.single(p, 1, 0);
        for i in 0..4 { let s = self.people[p].device.x_script(0, 0, i); self.people[p].host.scripts.push(((0, 0, i), s)); }
        p
    }
    pub fn single(&mut self, p: usize, ver: u8, idx: u64) -> usize {
        let (za, hk) = self.people[p].device.export_account(&Ref::Single(KeyPath::single(ver, idx)), &mut |_| true).unwrap();
        self.people[p].host.add(&za, Some(hk))
    }
    /// ENROL among these people. Every member's host then holds the account.
    pub fn enrol(&mut self, members: &[usize], t: u64, kmax: u8) -> Result<Za, E> {
        let pe = Enrolment { ver: 1, kmax, t, n: members.len(), text: "members".into() };
        let mut s = vec![];
        for p in members { let coin = self.rng.dg(); s.push(self.people[*p].device.enrol(&pe, &coin, &mut |_| true)?); }
        let nonces: Vec<Dg> = s.iter().map(|x| x.nonce).collect();
        let step = members.iter().zip(s).map(|(p, x)| self.people[*p].device.enrol_keys(x, &nonces));
        let (s, keys): (Vec<_>, Vec<_>) = step.collect::<Result<Vec<_>, E>>()?.into_iter().unzip();
        let mut list = keys.clone();
        list.sort_by_key(|k| base::bytes(&k.0));
        let mut all = vec![];
        for ((p, x), k) in members.iter().zip(s).zip(keys) {
            all.push(Member { kd: k.0, uw: k.1, vb: self.people[*p].device.enrol_view(x, &list, &mut |_| true)? });
        }
        all.sort_by_key(|m| base::bytes(&m.kd));
        let za = Za { path: pe.path(pe.index(self.rules.design.suite(), &nonces)), t, members: all };
        for p in members {
            let hk = self.people[*p].device.export_account(&Ref::of(&za), &mut |_| true)?.1;
            self.people[*p].host.add(&za, Some(hk));
        }
        Ok(za)
    }
    pub fn account(&self, p: usize, za: &Za) -> usize { self.people[p].host.accounts.iter().position(|a| a.account.za == *za).unwrap() }
    pub fn address(&mut self, p: usize, account: usize) -> Address { self.people[p].host.address(account) }
    pub fn sync(&mut self, p: usize) { self.people[p].host.sync(&self.chain); }
    pub fn balance(&mut self, p: usize, account: usize) -> u64 { self.sync(p); self.people[p].host.view.balance(account) }

    /// The coinbase pays these mints and outputs, and the rest to the miner's key.
    pub fn coinbase(&mut self, txs: &[Tx], mints: &[(Address, u64)], outs: &[XOut]) -> Tx {
        let mints = self.people[MINER].host.mints(&self.chain, 0, mints);
        let given = mints.iter().map(|m| m.vm).chain(outs.iter().map(|o| o.amount)).sum::<u64>();
        let rest = (self.rules.issuance as i128 + self.chain.fees(txs) - given as i128) as u64;
        let outs = [outs, &[XOut { kind: SINGLE_KEY, script: xsig::script(&self.miner_key), amount: rest }]].concat();
        Tx { version: VERSION, branch: self.chain.next().id, x: X { expiry: self.chain.tip() as u32 + 1, outs, ..Default::default() }, mints, ..Default::default() }
    }
    pub fn facts(&self, t: &Tx) -> Facts {
        let prev = self.chain.prevouts(t).unwrap_or_default();
        self.chain.facts(t, &self.chain.derive(self.chain.next(), t, prev))
    }
    pub fn seal(&self, list: &[&Bundle]) -> R<Vec<u8>> {
        let mut l: Vec<_> = list.iter().map(|b| (self.facts(&b.tx), b.objects.clone())).collect();
        l.sort_by_key(|x| base::bytes(&x.0.txid));
        self.setup.proofs.seal(&l)
    }
    /// A block of bundles, each with its stamp; transactions without cells take none.
    pub fn block(&mut self, coinbase: Tx, items: &[(&Bundle, u8)], seals: Vec<Vec<u8>>) -> Block {
        let mut b = Block { txs: vec![coinbase.encode()], seals, ..Default::default() };
        b.header.nonce = self.rng.below(1 << 60);
        for (x, s) in items {
            b.txs.push(x.tx.encode());
            if x.tx.c() > 0 { b.stamps.push(*s); if *s == 0 { b.bare.extend(x.objects.clone()); } }
        }
        self.chain.seal_header(&mut b);
        b
    }
    /// A block that seals each nonzero stamp's list and carries the others bare.
    pub fn template(&mut self, items: &[(&Bundle, u8)]) -> R<Block> {
        let n = items.iter().map(|x| x.1).max().unwrap_or(0);
        let seals = (1..=n).map(|s| self.seal(&items.iter().filter(|x| x.1 == s).map(|x| x.0).collect::<Vec<_>>())).collect::<R<_>>()?;
        let cb = self.coinbase(&items.iter().map(|x| x.0.tx.clone()).collect::<Vec<_>>(), &[], &[]);
        Ok(self.block(cb, items, seals))
    }
    pub fn mine(&mut self, items: &[(&Bundle, u8)]) -> R<()> { let b = self.template(items)?; one(self.chain.apply(&b)) }
    pub fn empty(&mut self, n: u64) { for _ in 0..n { self.mine(&[]).unwrap(); } }
    /// Mines empty blocks until notes of the tip can be spent.
    pub fn ripen(&mut self) { let t = self.chain.tip(); while default_height(self.chain.tip()) < t { self.empty(1); } }
    pub fn wait_until(&mut self, tip: u64) { while self.chain.tip() < tip { self.empty(1); } }
    pub fn mint(&mut self, to: &[(Address, u64)], outs: &[XOut]) -> Dg {
        let mut id = Dg::default();
        for (i, m) in to.chunks(MAX_MINTS).chain(to.is_empty().then_some(to)).enumerate() {
            let cb = self.coinbase(&[], m, if i == 0 { outs } else { &[] });
            if i == 0 { id = cb.txid(); }
            let b = self.block(cb, &[], vec![]);
            self.chain.apply(&b).unwrap();
        }
        id
    }
    /// Mints these values to an account of p.
    pub fn fund(&mut self, p: usize, account: usize, values: &[u64]) {
        let to: Vec<_> = values.iter().map(|v| (self.address(p, account), *v)).collect();
        self.mint(&to, &[]);
    }
    /// A transparent coin under key number i of p.
    pub fn fund_coin(&mut self, p: usize, i: u32, amount: u64) -> Coin {
        let prev = XOut { kind: SINGLE_KEY, script: self.people[p].device.x_script(0, 0, i), amount };
        Coin { outpoint: outpoint(&self.mint(&[], &[prev]), 0), prev, path: (0, i) }
    }
    pub fn payment(&mut self, p: usize, account: usize, v: u64) -> Payment { Payment { to: self.address(p, account), v, text: b"memo".to_vec(), record: true } }

    /// The device of p approves the plan, with no check by p's host.
    pub fn press(&mut self, p: usize, s: &mut Session) -> Result<(), E> {
        let Person { device, pages, .. } = &mut self.people[p];
        let reply = device.approve(&s.plan.approve.encode(self.rules.design), &mut |g| { pages.push(g.clone()); true })?;
        let Some(Page::Closing(c)) = pages.last() else { unreachable!() };
        s.file(c.refs[0].banner.seat, reply);
        Ok(())
    }
    /// Build and W2 on the builder's host; then W2 and APPROVE for each signer.
    pub fn approve(&mut self, p: usize, r: &Request, signers: &[usize]) -> Result<Session, E> {
        self.sync(p);
        let mut s = self.people[p].host.build(&self.chain, r, None)?;
        self.sign(p, &mut s, signers)?;
        Ok(s)
    }
    pub fn sign(&mut self, p: usize, s: &mut Session, signers: &[usize]) -> Result<(), E> {
        s.id = self.people[p].host.before_signing(&self.chain, &s.plan, s.redo, s.unattended, &mut |_| true)?;
        for q in signers {
            if *q != p { self.sync(*q); self.people[*q].host.before_signing(&self.chain, &s.plan, None, false, &mut |_| true)?; }
            self.press(*q, s)?;
        }
        Ok(())
    }
    pub fn release(&mut self, p: usize, s: &Session) -> R<Bundle> {
        self.wait_until(s.plan.height() + 10);
        self.sync(p);
        self.people[p].host.release(&self.chain, &*self.setup.proofs, s)
    }
    pub fn pay(&mut self, p: usize, r: &Request, signers: &[usize]) -> R<Bundle> { let s = one(self.approve(p, r, signers))?; self.release(p, &s) }

    /// A party checks the joint authority against the root of its own subject.
    pub fn accept_joined(&self, s: &Subject, authority: &[u8]) -> Result<(), E> {
        crate::req!("joint.authority", self.setup.proofs.check(Kind::Authority, &s.root(full_mask(s.rk.len())), authority));
        Ok(())
    }
    /// A joint transaction: each party gives its request, its number of cells and its signers. The first proposes and joins.
    pub fn joint(&mut self, parties: &[(usize, Request, usize, Vec<usize>)], e: u8) -> R<(Bundle, Vec<Session>)> {
        let (first, h) = (&parties[0].1, default_height(self.chain.tip()) + 16);
        let x = X { lock: 0, expiry: (h + WINDOW as u64) as u32, outs: first.outs.clone(),
            ins: first.coins.iter().map(|i| XIn { kind: i.prev.kind, outpoint: i.outpoint }).collect() };
        let mut a = Agreed { x, prev: first.coins.iter().map(|i| i.prev).collect(), e, cells: parties.iter().map(|p| p.2).collect(), nonces: vec![] };
        for (i, p) in parties.iter().enumerate() {
            self.sync(p.0);
            let n = one(self.people[p.0].host.agree(&self.chain, &p.1.accounts, &a, i))?;
            a.nonces.push(n);
        }
        let mut s = vec![];
        for (i, p) in parties.iter().enumerate() { s.push(one(self.people[p.0].host.build(&self.chain, &p.1, Some((&a, i))))?); }
        let drafts: Vec<Draft> = s.iter().map(|x| x.draft()).collect();
        let (mut parts, prover) = (vec![], self.prover());
        for (i, p) in parties.iter().enumerate() {
            one(s[i].complete(&self.rules, &a, i, &drafts))?;
            one(self.sign(p.0, &mut s[i], &p.3))?;
            parts.push((a.mask(i), self.people[p.0].host.authorize(&self.chain, &*prover, &s[i], Kind::Part)?));
        }
        let authority = prover.join(&one(Host::<K>::subject(&self.chain, &s[0]))?, &parts, &s[0].hedge)?;
        self.wait_until(h + 10);
        let mut b = Bundle { tx: s[0].transaction(), objects: vec![] };
        for (i, p) in parties.iter().enumerate() {
            self.sync(p.0);
            one(self.accept_joined(&one(Host::<K>::subject(&self.chain, &s[i]))?, &authority))?;
            if i > 0 { one(accept_proposer(&self.chain, &s[i], &b.tx.cells[..a.cells[0]], &b.tx.xauth, &b.objects))?; }
            one(self.people[p.0].host.may_send(&self.chain, &s[i]))?;
            self.people[p.0].host.log.mark_sent(&s[i].plan.outline().txid());
            if i > 0 { b.tx.cells.extend(s[i].transaction().cells); }
            b.objects.extend(Host::<K>::values(&self.chain, &*prover, &s[i])?);
        }
        b.objects.push(authority);
        one(check_bundle(&self.chain, &b))?;
        Ok((b, s))
    }
}
