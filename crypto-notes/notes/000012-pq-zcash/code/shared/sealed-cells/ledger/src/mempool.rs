//! A node's mempool: rules R1 to R4 and R7 of A.9, with every stage of an offer arriving at once.
use crate::{chain::*, host::*, req, rules::*, tx::*};
use base::{Dg, Rng};

pub struct Pending { pub bundle: Bundle, pub txid: Dg, pub facts: Facts, pub weight: u64, tie: f64, /** the hash of block h */ anchor: Option<Dg> }
impl Pending {
    fn bid(&self) -> u8 { self.bundle.tx.e + self.bundle.tx.token.j }
    fn priority(&self) -> f64 { (1 << self.bid().min(2)) as f64 / self.weight as f64 }
}
/// Form 1: the list, sorted by txid, is split wherever the next member would overflow a lane of the largest format.
pub fn split<'a>(mut list: Vec<&'a Pending>, lanes: [usize; 2]) -> Vec<Vec<&'a Pending>> {
    list.sort_by_key(|p| base::bytes(&p.txid));
    let (mut out, mut cells) = (vec![vec![]], 0);
    for p in list {
        if cells + p.bundle.tx.c() > lanes[0] || out.last().unwrap().len() == lanes[1] { out.push(vec![]); cells = 0; }
        cells += p.bundle.tx.c();
        out.last_mut().unwrap().push(p);
    }
    out
}
struct Evicted { txid: Dg, keys: Vec<Dg>, until: u64, last: u64, /** e + j at the eviction */ bid: u8, lk0: Dg, fee: i128, e: u8, token: Token }

pub struct Mempool { pub pending: Vec<Pending>, pub cap: u64, evicted: Vec<Evicted>, kept: Vec<(u64, Bundle)>, rng: Rng }
impl Mempool {
    pub fn new(cap: u64, seed: u64) -> Mempool { Mempool { pending: vec![], cap, evicted: vec![], kept: vec![], rng: Rng::new(seed) } }
    fn unit(&mut self) -> f64 { (self.rng.below(1 << 53) + 1) as f64 / (1u64 << 53) as f64 }
    pub fn weight(&self) -> u64 { self.pending.iter().map(|p| p.weight).sum() }
    pub fn has(&self, txid: &Dg) -> bool { self.pending.iter().any(|p| p.txid == *txid) }
    fn last(c: &Chain, t: &Tx) -> u64 { (t.x.expiry as u64).min(c.rules.last(t.branch)) }

    /// R1 and R2. named is the hash of block h in the offer.
    pub fn offer(&mut self, c: &Chain, named: &Dg, mut b: Bundle) -> Result<(), E> {
        let (tip, t, txid) = (c.tip(), &b.tx, b.tx.txid());
        if t.c() == 0 { return Err("R1.cells"); }
        req!("R1.anchor", u64::try_from(t.height()).ok().and_then(|h| c.hash(h)) == Some(*named));
        req!("R1.late", Self::last(c, t) >= tip + 4);
        req!("R1.policy", t.x.ins.iter().all(|i| i.kind == SINGLE_KEY));
        let keys = t.keys();
        if base::on("R4.offer") { let _ = self.token(c, &txid, t.token); }
        for v in self.evicted.iter().filter(|v| tip < v.until) {
            let best = (v.e + v.token.j).min(2);
            req!("R2.bar.txid", v.txid != txid || best > v.bid.min(2));
            req!("R2.bar.keys", v.txid == txid || tip >= v.last || t.e.min(2) > best || v.keys.iter().all(|k| !keys.contains(k)));
        }
        let facts = check_bundle(c, &b)?;
        req!("R1.conflict", self.pending.iter().all(|p| p.bundle.tx.keys().iter().all(|k| !keys.contains(k))));
        if let Some(v) = self.evicted.iter().find(|v| v.txid == txid && v.token.j > b.tx.token.j) { b.tx.token = v.token; }
        self.enter(c, b, facts);
        while self.weight() > self.cap && self.pending.len() > 1 {
            let old = self.pending.len() - 1;
            let mut x = self.unit() * self.pending[..old].iter().map(|p| 1. / p.priority()).sum::<f64>();
            let i = self.pending[..old].iter().position(|p| { x -= 1. / p.priority(); x <= 0. }).unwrap_or(old - 1);
            let p = self.pending.remove(i);
            let t = &p.bundle.tx;
            self.evicted.retain(|v| v.txid != p.txid);
            self.evicted.push(Evicted { txid: p.txid, keys: t.keys(), until: tip + 8, last: Self::last(c, t), bid: p.bid(),
                lk0: t.cells[0].lk, fee: t.fee(c.next()), e: t.e, token: t.token });
        }
        Ok(())
    }
    fn enter(&mut self, c: &Chain, bundle: Bundle, facts: Facts) {
        let weight = bundle.tx.weight(c.next());
        let tie = -self.unit().ln() * weight as f64;
        self.pending.push(Pending { txid: facts.txid, anchor: c.hash(bundle.tx.height() as u64), bundle, facts, weight, tie });
    }
    /// R4: keeps the highest valid token.
    pub fn token(&mut self, c: &Chain, txid: &Dg, k: Token) -> Result<(), E> {
        let valid = |lk0: &Dg, fee: i128| (1..=2).contains(&k.j) && opens(c.rules.design, &k, rung(k.j, fee), lk0);
        if let Some(p) = self.pending.iter_mut().find(|p| p.txid == *txid) {
            req!("R4.opens", valid(&p.bundle.tx.cells[0].lk, p.bundle.tx.fee(c.next())));
            req!("R4.higher", k.j > p.bundle.tx.token.j);
            p.bundle.tx.token = k;
        } else if let Some(v) = self.evicted.iter_mut().find(|v| v.txid == *txid) {
            if !valid(&v.lk0, v.fee) || k.j <= v.token.j { return Err("R4.evicted"); }
            v.token = k;
        } else { return Err("R4.unknown"); }
        Ok(())
    }
    /// R3, after the chain has a new tip.
    pub fn new_tip(&mut self, c: &Chain) {
        let tip = c.tip();
        let valid = |b: &Bundle, f: Option<&Facts>| {
            let d = c.check_tx(tip + 1, &b.tx).ok()?;
            let now = c.facts(&b.tx, &d);
            (b.tx.keys().iter().all(|k| c.spent(k).is_none()) && f.is_none_or(|f| *f == now)).then_some(now)
        };
        let (stay, go): (Vec<_>, Vec<_>) = std::mem::take(&mut self.pending).into_iter()
            .partition(|p| base::need("R3.anchor", c.hash(p.bundle.tx.height() as u64) == p.anchor)
                && (valid(&p.bundle, Some(&p.facts)).is_some() || !base::on("R3.leave")));
        self.pending = stay;
        for p in go { if p.bundle.tx.keys().iter().any(|k| c.spent(k).is_some()) { self.kept.push((tip + 10, p.bundle)); } }
        let mut room = self.cap;
        self.kept.retain(|k| { let w = k.1.tx.weight(c.next()); k.0 >= tip && w <= room && { room -= w; true } });
        self.evicted.retain(|v| v.last >= tip);
        for (until, b) in std::mem::take(&mut self.kept) {
            let keys = b.tx.keys();
            let clear = self.pending.iter().all(|p| p.bundle.tx.keys().iter().all(|k| !keys.contains(k)));
            match check_bundle(c, &b) {
                Ok(f) if clear && valid(&b, None).is_some() => self.enter(c, b, f),
                _ => self.kept.push((until, b)),
            }
        }
        if tip % 8 == 0 { for i in 0..self.pending.len() { self.pending[i].tie = -self.unit().ln() * self.pending[i].weight as f64; } }
    }
    /// R7: the miner's list, under a cap on weight. It leaves a tenth of the transparent limit to the coinbase.
    pub fn list(&self, c: &Chain, room: u64) -> Vec<&Pending> {
        let mut o: Vec<&Pending> = self.pending.iter().collect();
        o.sort_by(|a, b| b.bid().cmp(&a.bid()).then(a.tie.total_cmp(&b.tie)));
        let (mut w, mut cells, mut bytes) = (0, 0, X_BYTES / 10);
        o.retain(|p| {
            let t = &p.bundle.tx;
            let fits = w + p.weight <= room && cells + t.c() <= ((1 << c.next().d) - 16) / 2 && bytes + t.x_bytes() <= X_BYTES;
            if fits { w += p.weight; cells += t.c(); bytes += t.x_bytes(); }
            fits
        });
        o
    }
}
