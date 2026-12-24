//! Random histories with an adversary who holds every approved session, controls hosts at times, and mines.
use crate::{attack::whole, device::*, host::*, mempool::{split, Mempool}, proofs::*, rules::*, scan::View, tx::*, world::*};
use base::Dg;
use kem::Kem;
use std::collections::HashMap;

const K1: u64 = 1_000_000;
/// An approval: who built it, the tip at which it was given, and what the closing screen showed the accounts to keep.
struct Given { by: usize, session: Session, tip: u64, request: Request, kept: i128 }
#[derive(Default, Debug)]
pub struct Tally { pub blocks: u64, pub mined: u64, pub joint: u64, pub retries: u64, pub undone: u64, pub refused: u64, pub twice_after_loss: u64 }

struct Run<K: Kem> { w: World<K>, pool: Mempool, given: Vec<Given>, seen: Vec<Bundle>, coins: Vec<(usize, Coin)>, lost: Vec<Dg>, members: Vec<usize>, t: Tally }
impl<K: Kem> Run<K> {
    fn below(&mut self, n: u64) -> u64 { self.w.rng.below(n) }
    fn person(&mut self) -> usize { 1 + self.below(3) as usize }
    fn request(&mut self, p: usize) -> Request {
        let account = self.below(3) as usize;
        let pays = (0..self.below(3)).map(|_| {
            let (q, a, v) = (self.person(), self.below(3) as usize, self.below(K1));
            Payment { record: v % 2 == 0, ..self.w.payment(q, a, v) }
        }).collect();
        let mut r = Request { accounts: vec![account], pays, e: self.below(8) as u8 / 6, waive_reserve: self.below(2) == 0, ..Default::default() };
        if account == 0 && self.below(3) == 0 { r.accounts.push(2); }
        if account == 0 && self.below(3) == 0 { r.coins.extend(self.coins.iter().find(|c| c.0 == p && self.w.chain.coin(&c.1.outpoint).is_some()).map(|c| c.1)); }
        if self.below(6) == 0 { r.outs.push(XOut { amount: self.below(K1 / 4), ..Default::default() }); }
        if self.below(6) == 0 { r.height = Some(default_height(self.w.chain.tip()) + 8 * self.below(3)); }
        r
    }
    fn signers(&mut self, p: usize, r: &Request) -> Vec<usize> {
        if r.accounts[0] != 1 { return vec![p]; }
        vec![p, self.members.iter().copied().filter(|m| *m != p).nth(self.w.rng.below(2) as usize).unwrap()]
    }
    fn record(&mut self, by: usize, session: Session, request: Request) {
        let Some(Page::Closing(c)) = self.w.people[by].pages.last() else { return };
        let kept = c.refs.iter().map(|r| r.kept).sum();
        self.given.push(Given { by, session, tip: self.w.chain.tip(), request, kept });
    }
    fn approve(&mut self, p: usize, r: Request) {
        let s = self.signers(p, &r);
        match self.w.approve(p, &r, &s) { Ok(x) => self.record(p, x, r), Err(_) => self.t.refused += 1 }
    }
    /// A malicious host sends the change elsewhere, or pays more than it shows.
    fn divert(&mut self) {
        let p = self.person();
        let r = Request { accounts: vec![0], pays: vec![self.w.payment(MINER, 0, 1000)], ..Default::default() };
        self.w.sync(p);
        let Ok(mut s) = self.w.people[p].host.build(&self.w.chain, &r, None) else { return };
        let more = self.below(2);
        let w = &mut s.cells[0];
        if more == 1 { w.output[0].v -= 1; w.output[1].v += 1 } else { w.output[0].pk = [1; 4] }
        w.seal_fact(self.w.rules.design.suite());
        let cm = w.fact.cm;
        whole(&mut s, 0).0.cm = cm;
        s.id = s.plan.outline().txid();
        if self.w.press(p, &mut s).is_ok() { self.record(p, s, r) }
    }
    fn bundle(&mut self, i: usize) -> Option<Bundle> {
        let (g, p) = (&self.given[i], self.w.prover());
        let mut objects = Host::<K>::values(&self.w.chain, &*p, &g.session).ok()?;
        objects.push(self.w.people[g.by].host.authorize(&self.w.chain, &*p, &g.session, Kind::Authority).ok()?);
        Some(Bundle { tx: g.session.transaction(), objects })
    }
    fn offer(&mut self, b: Bundle) {
        let named = self.w.chain.hash(b.tx.height() as u64).unwrap_or_default();
        if self.pool.offer(&self.w.chain, &named, b.clone()).is_ok() { for p in &mut self.w.people { p.host.saw(&self.w.chain, &b.tx); } }
        self.seen.push(b);
    }
    fn mine(&mut self, items: &[(&Bundle, u8)]) -> bool {
        let ok = self.w.mine(items).is_ok();
        if ok { self.t.blocks += 1; self.t.mined += items.len() as u64; self.pool.new_tip(&self.w.chain); }
        ok
    }
    fn step(&mut self) {
        let n = self.given.len() as u64;
        match self.below(20) {
            0 => { let (p, a) = (self.person(), self.below(3) as usize); self.w.fund(p, a, &[K1, K1 / 2]); self.pool.new_tip(&self.w.chain) }
            1 => { let p = self.person(); let c = self.w.fund_coin(p, 0, K1); self.coins.push((p, c)); self.pool.new_tip(&self.w.chain) }
            2..=4 => { let p = self.person(); let r = self.request(p); self.approve(p, r) }
            5..=7 if n > 0 => {
                let i = (n - 1 - self.below(n.min(3))) as usize;
                let (p, prover) = (self.given[i].by, self.w.prover());
                self.w.sync(p);
                if self.given[i].session.plan.own().count() < self.given[i].session.rk.len() { return; }
                if let Ok(b) = self.w.people[p].host.release(&self.w.chain, &*prover, &self.given[i].session) { self.offer(b) }
            }
            8 | 9 if n > 0 => {
                let i = (n - 1 - self.below(n.min(8))) as usize;
                let (p, id, mut r) = (self.given[i].by, self.given[i].session.id, self.given[i].request.clone());
                let known = self.w.people[p].host.log.named(Some(id)).next().is_some();
                if !known && !self.lost.contains(&id) { return; }
                (r.redo, r.height) = (known.then_some(id), None);
                if self.below(4) == 0 && known { (r.pays, r.outs) = (vec![], vec![]) }
                if self.below(2) == 0 { let scale = 1 + self.below(6); for x in &mut r.pays { x.v = x.v * scale / 3 } }
                let before = self.given.len();
                self.approve(p, r);
                if self.given.len() > before { self.t.retries += 1; self.given[before].session.id = id; }
            }
            10 if n > 0 => { let i = (n - 1 - self.below(n.min(8))) as usize; if let Some(b) = self.bundle(i) { self.mine(&[(&b, 0)]); } }
            11 if !self.seen.is_empty() => { let i = self.below(self.seen.len() as u64); let b = self.seen[i as usize].clone(); self.mine(&[(&b, 0)]); }
            12 if n > 0 => {
                let (i, j) = (self.below(n) as usize, 1 + self.below(2) as u8);
                let s = &self.given[i].session;
                let _ = self.pool.token(&self.w.chain, &s.plan.outline().txid(), s.token(self.w.rules.design.suite(), j));
            }
            13 => {
                for _ in 0..1 + self.below(12) { if self.w.chain.tip() > GENESIS + 20 && self.w.chain.undo().is_ok() { self.t.undone += 1 } }
                for _ in 0..13 { self.w.empty(1); }
                self.pool.new_tip(&self.w.chain)
            }
            14 => { let p = self.person(); self.w.people[p].host.view = View::new(0) }
            15 if self.below(4) == 0 => {
                let p = self.person();
                self.lost.extend(self.w.people[p].host.log.0.drain(..).map(|e| e.id));
            }
            16 => self.divert(),
            17 if !self.w.rules.design.flat() => {
                let parties: Vec<_> = [1, 2].map(|p| (p, Request { accounts: vec![0], pays: vec![self.w.payment(3, 0, 1000)], ..Default::default() }, 1, vec![p])).into();
                if let Ok((b, _)) = self.w.joint(&parties, 0) { self.t.joint += 1; self.pool.new_tip(&self.w.chain); self.offer(b) }
            }
            18 => { for _ in 0..self.below(30) { self.mine(&[]); } }
            _ => {
                let parts = split(self.pool.list(&self.w.chain, BARE_ALLOWANCE), [40, 8]);
                let mut list: Vec<(Bundle, u8)> = parts.iter().zip(1..).flat_map(|(l, n)| l.iter().map(move |p| (p.bundle.clone(), n))).collect();
                list.retain(|b| b.1 <= 2);
                let sealed = self.w.setup.form != Form::Bare && self.below(2) == 0;
                let ok = self.mine(&list.iter().map(|b| (&b.0, b.1 * sealed as u8)).collect::<Vec<_>>());
                if !ok { self.t.refused = u64::MAX }
            }
        }
    }
    /// The first property that fails.
    fn broken(&mut self) -> Option<E> {
        if self.t.refused == u64::MAX { return Some("a template from the mempool is refused"); }
        for p in 0..self.w.people.len() { self.w.sync(p); }
        let c = &self.w.chain;
        let held: u64 = (0..4).map(|p| (0..3).filter(|a| *a != 1 || p == 1).map(|a| self.w.people[p].host.view.balance(a)).sum::<u64>()).sum();
        if held != c.pool { return Some("the pool differs from what wallets can spend"); }
        let coins: u64 = c.coins().map(|x| x.1.amount).sum();
        if coins + c.pool != ISSUANCE * (c.tip() + 1 - GENESIS) { return Some("the supply differs from the issuance"); }
        let shared = |p: usize| self.w.people[p].host.view.balance(1);
        if shared(1) != shared(2) || shared(1) != shared(3) { return Some("members see different balances"); }
        let mut paid: HashMap<Dg, Vec<Dg>> = HashMap::new();
        for g in &self.given {
            let txid = g.session.plan.outline().txid();
            let Some(at) = c.mined(&txid) else { continue };
            if g.session.plan.approve.class == 0 && at > g.tip + 96 { return Some("an approval outlived its horizon"); }
            let own: Vec<Dg> = g.session.plan.own().flat_map(|o| o.1.nf).collect();
            let kept: u64 = self.w.people[g.by].host.view.notes.iter().filter(|n| n.own && own.contains(&n.note.rho)).map(|n| n.value()).sum();
            if (kept as i128) < g.kept { return Some("an account kept less than its screen showed"); }
            if g.session.plan.pays() { let v = paid.entry(g.session.id).or_default(); if !v.contains(&txid) { v.push(txid) } }
        }
        let twice = paid.iter().filter(|x| x.1.len() > 1);
        self.t.twice_after_loss = twice.clone().count() as u64;
        if twice.into_iter().any(|x| !self.lost.contains(x.0)) { return Some("a request was paid twice with its log intact"); }
        None
    }
    /// A pruned node checks every block from height `from` on, with witnesses that the holder makes by rewinding.
    fn pruned_differs(&self, from: u64) -> bool {
        let (c, mut holder) = (&self.w.chain, self.w.chain.filed.clone());
        (from.max(GENESIS)..=c.tip()).rev().any(|h| {
            let s = c.stored(h).unwrap();
            let keys: Vec<Dg> = s.txs.iter().flat_map(|t| &t.cells).flat_map(|c| c.nf).collect();
            if keys.iter().any(|k| !holder.contains(k)) { return true; }
            holder.undo(&trie::sorted(&keys).chunk_by(|a, b| a == b).map(|c| c[0]).collect::<Vec<_>>());
            let old = c.stored(h - 1).map_or(base::Z, |p| p.block.header.nr);
            trie::check(&old, &s.block.header.nr, &keys, &holder.witness(&keys)) != trie::Verdict::Valid
        })
    }
    fn rescan_differs(&mut self) -> bool {
        (1..4).any(|p| {
            let h = &self.w.people[p].host;
            let mut v = View::new(0);
            v.sync(&self.w.chain, &h.accounts);
            let key = |v: &View| v.notes.iter().map(|n| (n.nf, n.value(), n.spent)).collect::<Vec<_>>();
            key(&v) != key(&h.view)
        })
    }
}

/// One history. Accounts of each person: 0 single, 1 the shared 2-of-3, 2 a second single one.
pub fn history<K: Kem>(s: &Setup, seed: u64, steps: usize) -> Result<Tally, E> {
    let mut w = World::<K>::new(s, seed << 20);
    let members: Vec<usize> = base::without(&[], || {
        let m: Vec<usize> = (0..3).map(|_| w.person()).collect();
        w.enrol(&m, 2, 0).unwrap();
        for p in &m { w.single(*p, 1, 1); for a in 0..3 { w.fund(*p, a, &[K1, 2 * K1]); } }
        w.empty(20);
        m
    });
    let mut r = Run { w, pool: Mempool::new(60, seed), given: vec![], seen: vec![], coins: vec![], lost: vec![], members, t: Tally::default() };
    for _ in 0..steps {
        r.step();
        if let Some(e) = r.broken() { return Err(e); }
        if r.pruned_differs(r.w.chain.tip() - 13) { return Err("a pruned node disagrees"); }
    }
    if r.pruned_differs(0) { return Err("a pruned node disagrees"); }
    if r.rescan_differs() { return Err("the cache differs from a fresh scan"); }
    crate::flows::pruned(&r.w.chain);
    Ok(r.t)
}
