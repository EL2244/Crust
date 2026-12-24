//! The attacker (Appendix A, line 8) and its scripts.
use crate::base::*;
use crate::relay::refill;
use crate::sim::*;
use std::rc::Rc;

/// Shut addresses do nothing. Mute ones link and take hand-ins. Active ones link and refuse hand-ins. None passes an
/// honest payment on.
#[derive(Clone, Copy, PartialEq, Default)]
pub enum Mode {
    #[default]
    Shut,
    Mute,
    Active,
}
/// What the attacker's mergers do with a request for a stamp.
#[derive(Clone, Copy, PartialEq, Default, Debug)]
pub enum Serve {
    #[default]
    None,
    /// Offer every id heard of, and never answer.
    Stall,
    /// The same, and refuse at once.
    Refuse,
    /// Serve a true stamp on all payments, padded with junk words, as late as allowed.
    Pad,
    /// Win the round with invented heads, serve the first true bodies late, then fall silent.
    Tease,
    /// Merge and serve promptly, with the attacker's own payments in the list.
    Fair,
    /// Serve a true stamp on the few newest payments.
    Drip,
}
#[derive(Clone, Default)]
pub struct Attack {
    pub level: u32,
    pub mode: Mode,
    pub mergers: usize,
    pub early: bool,
    pub serve: Serve,
    /// Seconds between offers of one address; invented heads behind an offer; payments in a drip.
    pub every: f64,
    pub lure: usize,
    pub drip: usize,
    /// Offer only when the miner's cooling of the address has run out.
    pub patient: bool,
    pub junk_heads: bool,
    pub push: bool,
    /// Visits that send nothing, in place of invalid hand-ins.
    pub loiter: bool,
    /// Ask every merger for every wallet proof, to use up its credit for serving.
    pub drain: bool,
    /// Vouch for honest payments at the miners, and serve their wallet proofs just in time.
    pub slow: bool,
    /// Per block: invalid hand-ins at one merger, valid payments, keys with a rival at every node, chains of bumps,
    /// pairs of rivals at different mergers, large payments that small ones kill at the miners.
    pub junk: u32,
    pub flood: u32,
    pub rivals: u32,
    pub bumps: u32,
    pub pairs: u32,
    pub killed: u32,
    /// Per block: payments that the relays hold and that no merger's list can bring to a miner.
    pub snares: f64,
    /// Per block: valid payments whose wallet proofs are served on request at older anchors, up to this many grid steps
    /// back, and their fee.
    pub stale: u32,
    pub back: u32,
    pub fee: u32,
}
#[derive(Default)]
pub struct Attacker {
    pub messages: u64,
    pub swap: u32,
    notes: i64,
    cores: (f64, f64),
    handed: f64,
    rng: Option<Rng>,
    stamp: Option<Rc<Stamp>>,
    next: Option<(f64, Rc<Stamp>)>,
    heard: Vec<Id>,
    seen: Set<Id>,
    junk: Vec<Id>,
    lures: Map<(Addr, Addr), Vec<Id>>,
    offered: Map<(Addr, Addr), f64>,
    cold: Map<(Addr, Addr), f64>,
    own: Vec<Id>,
    chains: Vec<(f64, Id)>,
    spare: Vec<Vec<u32>>,
    waiting: Vec<(Id, Id, Role, bool)>,
    snare: f64,
    due: [f64; 6],
    pushed: Id,
    behind: Map<Id, u32>,
}

impl Sim {
    pub fn passes(&self, x: Addr, y: Addr, i: Id) -> bool {
        !self.n[x].atk
            || self.l.at(i).pay.is_none()
            || (self.c.attack.slow && self.active() && self.n[y].role == Role::Miner && self.n[x].role == Role::Relay)
    }
    fn active(&self) -> bool {
        self.c.attack.mode == Mode::Active && self.metered()
    }
    fn mine(&self) -> Vec<Addr> {
        (23..LISTED).filter(|&x| self.n[x].alive).collect()
    }
    fn spend(&mut self, cost: f64) -> bool {
        let cores = if self.c.attack.level == 1 { 10.0 } else { 40.0 };
        let ok = refill(&mut self.a.cores, self.t, cores, cores * 10.0) >= cost;
        if ok {
            self.a.cores.0 -= cost
        }
        ok
    }
    fn invent(&mut self, fee: u32, keys: Option<Vec<u32>>) -> Id {
        let keys = keys.unwrap_or_else(|| self.l.keys(2));
        self.l.add(Body { u: 1, keys, fee, real: false, pay: None, born: self.t })
    }
    fn notes(&mut self, k: u32) -> Option<Vec<u32>> {
        if self.a.notes < k as i64 {
            return None;
        }
        self.a.notes -= k as i64;
        Some(self.l.keys(k))
    }
    fn pay(&mut self, keys: Vec<u32>, fee: u32) -> Option<Id> {
        if !self.spend(STEP) {
            return None;
        }
        Some(self.l.add(Body { u: keys.len() as u32 / 2, keys, fee, real: true, pay: None, born: self.t }))
    }
    fn hand(&mut self, to: Addr, i: Id) {
        if self.a.handed < 1.0 || self.a.messages == 0 || !self.visit(to) {
            return;
        }
        self.a.handed -= 1.0;
        if self.c.attack.loiter {
            return self.idle_visit(to);
        }
        self.send(ADDRS - 1, to, Msg::HandIn(i, anchor(self.l.height)));
    }
    fn pick(&mut self, role: Option<Role>) -> Addr {
        let v: Vec<Addr> = (4..23).filter(|&x| self.n[x].alive && role.is_none_or(|r| self.n[x].role == r)).collect();
        if v.is_empty() {
            return self.pick(None);
        }
        v[self.a.rng.as_mut().unwrap().below(v.len())]
    }
    pub fn attack_block(&mut self) {
        let c = self.c.attack.clone();
        if !self.active() {
            return;
        }
        let l = &self.l;
        self.a.own.retain(|&i| l.live(i));
        self.a.heard.retain(|&i| l.live(i));
        // Unlisted addresses: four in all at level 1, and 127 new ones in each block at level 2.
        if c.push {
            for x in LISTED..LISTED + if c.level == 1 { 4 } else { 127 } {
                if c.level == 2 {
                    for y in self.n[x].links.clone() {
                        self.unlink(x, y)
                    }
                    for y in 0..4 {
                        self.n[y].peer[x] = Peer::default();
                        self.n[x].peer[y].tried = -99.0
                    }
                }
                for y in 0..4 {
                    self.try_link(x, y);
                }
            }
        }
        // Each killer spends one note of each of two large payments, which then wait at the relays until it is mined.
        if self.a.own.is_empty() {
            for j in 0..c.killed as usize / 2 {
                let Some(k) = self.notes(2) else { break };
                let Some(killer) = self.pay(k.clone(), 2) else { break };
                self.a.own.push(killer);
                for y in 0..4 {
                    for x in self.mine() {
                        if self.n[x].peer[y].linked && !self.roll() {
                            self.n[x].peer[y].bodies.insert(killer, 1);
                            self.send(x, y, Msg::Proof(killer, anchor(self.l.height)));
                            break;
                        }
                    }
                }
                for s in 0..2 {
                    if self.a.spare.len() <= 2 * j + s {
                        let Some(v) = self.notes(119) else { break };
                        self.a.spare.push(v)
                    }
                    let keys = [vec![k[s]], self.a.spare[2 * j + s].clone()].concat();
                    if let Some(v) = self.pay(keys, 120) {
                        let all = !self.roll();
                        self.a.waiting.push((killer, v, Role::Relay, all))
                    }
                }
            }
        }
    }
    pub fn attack_tick(&mut self, second: bool) {
        let (c, t) = (self.c.attack.clone(), self.t);
        if self.a.rng.is_none() {
            (self.a.rng, self.a.messages, self.a.notes) = (Some(Rng(self.c.seed + 77)), 300_000, 4000)
        }
        if c.mode == Mode::Shut {
            return;
        }
        if second {
            for x in self.mine() {
                for y in 0..23 {
                    if self.n[y].alive {
                        self.try_link(x, y);
                    }
                }
            }
        }
        if !self.active() {
            return;
        }
        let hand = if c.level == 1 { 1000.0 } else { 4000.0 };
        self.a.handed = (self.a.handed + hand / BLOCK / 10.0).min(hand);
        for (k, rate) in [c.junk, c.flood, c.rivals, c.bumps, c.pairs, c.stale].into_iter().enumerate() {
            self.a.due[k] += rate as f64 / BLOCK / 10.0;
            while self.a.due[k] >= 1.0 {
                self.a.due[k] -= 1.0;
                if k == 0 {
                    let (i, to) = (self.invent(128, None), (4..23).find(|&x| self.n[x].alive).unwrap());
                    self.hand(to, i);
                    continue;
                }
                let Some(keys) = self.notes(2) else { break };
                if k == 5 {
                    if let Some(i) = self.pay(keys, c.fee) {
                        self.a.behind.insert(i, 8 * (1 + self.a.behind.len() as u32 % c.back));
                        for x in self.mine() {
                            for y in self.n[x].links.clone() {
                                if y >= 4 {
                                    self.send(x, y, Msg::Heads(vec![i]))
                                }
                            }
                        }
                    }
                    continue;
                }
                let to: Vec<Addr> = match k {
                    2 => (4..23).filter(|&x| self.n[x].alive).collect(),
                    4 => (4..23).filter(|&x| self.n[x].alive && self.n[x].role == Role::Merger).collect(),
                    _ => vec![self.pick(None)],
                };
                for y in to {
                    if let Some(i) = self.pay(keys.clone(), 1) {
                        self.hand(y, i);
                        if k == 3 {
                            self.a.chains.push((t + 20.0, i))
                        }
                    }
                }
            }
        }
        for (when, i) in std::mem::take(&mut self.a.chains) {
            if t < when {
                self.a.chains.push((when, i));
                continue;
            }
            let (keys, fee) = (self.l.at(i).keys.clone(), self.l.at(i).fee);
            if !self.l.live(i) || fee >= 4 {
                continue;
            }
            if let Some(j) = self.pay(keys, 2 * fee) {
                let y = self.pick(Some(Role::Merger));
                self.hand(y, j);
                self.a.chains.push((t + 20.0, j))
            }
        }
        // A snare: C = (k0, k1) goes to the miners under the attacker's stamp, then A = (k1, k2) to the mergers and B =
        // (k2, k3) to the relays.
        self.a.snare += c.snares / BLOCK / 10.0;
        if self.a.snare >= 1.0 {
            if let Some(k) = self.notes(4) {
                self.a.snare -= 1.0;
                if let (Some(x), Some(a), Some(b)) =
                    (self.pay(k[..2].to_vec(), 1), self.pay(k[1..3].to_vec(), 1), self.pay(k[2..].to_vec(), 1))
                {
                    self.a.own.push(x);
                    self.a.waiting.extend([(x, a, Role::Merger, true), (x, b, Role::Relay, true)]);
                }
            }
        }
        for w in std::mem::take(&mut self.a.waiting) {
            if !self.l.live(w.0) {
                continue;
            }
            let served = |y: Addr| (23..LISTED).any(|x| self.n[x].peer[y].bodies.contains_key(&w.0));
            if !(0..4).all(served) {
                self.a.waiting.push(w);
                continue;
            }
            let to: Vec<Addr> = if w.3 {
                (4..23).filter(|&y| self.n[y].alive && self.n[y].role == w.2).collect()
            } else {
                vec![self.pick(Some(w.2))]
            };
            for y in to {
                self.hand(y, w.1)
            }
        }
        if c.push {
            self.push()
        }
        if !second {
            return;
        }
        if c.junk_heads {
            for x in self.mine() {
                for y in self.n[x].links.clone() {
                    // Invented heads, which copy the keys of the newest payment heard of, up to the reader's credit.
                    let k = if self.n[y].role == Role::Miner && self.roll() {
                        ((refill(&mut self.n[x].peer[y].sent, t, 1500.0, 20e3) - 8.0) / 34.0) as usize
                    } else {
                        6
                    };
                    if k == 0 {
                        continue;
                    }
                    self.n[x].peer[y].sent.0 -= 8.0 + 34.0 * k as f64;
                    let copy = self.a.heard.last().map(|&i| self.l.at(i).keys[..2].to_vec());
                    let v = (0..k).map(|j| self.invent(128, if j == 0 { copy.clone() } else { None })).collect();
                    self.send(x, y, Msg::Heads(v));
                }
            }
        }
        if c.serve != Serve::None {
            self.restamp();
            for x in self.mine() {
                for y in 0..4 {
                    self.tempt(x, y)
                }
            }
        }
    }
    /// An unrequested proof on every link to a miner, every 3.2 s: a valid payment with no fee, which the pool refuses.
    fn push(&mut self) {
        if self.a.pushed == 0 {
            if let Some(k) = self.notes(2) {
                self.a.pushed = self.pay(k, 0).unwrap_or(0)
            }
        }
        for y in 0..4 {
            for x in self.n[y].links.clone() {
                let p = &self.n[y].peer[x];
                if !self.n[x].atk || p.fails >= 4 || p.refused >= 7.6e6 || (self.t * 10.0) as usize % 32 != x % 32 {
                    continue;
                }
                self.send(x, y, Msg::Proof(self.a.pushed, anchor(self.l.height)));
            }
        }
    }
    /// The attacker merges the wallet proofs that it has fetched, every few seconds, on up to four cores a stamp.
    fn restamp(&mut self) {
        if matches!(self.c.attack.serve, Serve::Stall | Serve::Refuse) {
            return;
        }
        if let Some((when, s)) = self.a.next.take() {
            if self.t < when {
                self.a.next = Some((when, s));
                return;
            }
            self.a.stamp = Some(s)
        }
        if self.a.junk.is_empty() {
            self.a.junk = (0..1200).map(|_| self.invent(1, None)).collect()
        }
        let mut keys = Set::default();
        let mut all: Vec<Id> = self.a.own.clone();
        for x in self.mine() {
            all.extend(self.n[x].pool.ids().filter(|&i| self.l.at(i).pay.is_some()))
        }
        all.retain(|&i| self.l.live(i) && self.l.at(i).keys.iter().all(|&k| keys.insert(k)));
        let new = all.iter().filter(|&&i| !self.a.stamp.as_ref().is_some_and(|s| s.has(i))).count();
        let cost = gather(new) + cut(99);
        if new > 0 && self.spend(cost) {
            self.a.next = Some((self.t + gather(new) / 4.0 + cut(99), Stamp::new(all, anchor(self.l.height))))
        }
    }
    fn tempt(&mut self, x: Addr, y: Addr) {
        let (c, t) = (self.c.attack.clone(), self.t);
        if !self.n[x].peer[y].linked || (self.roll() && self.n[x].role != Role::Merger) {
            return;
        }
        if t < *self.a.offered.get(&(x, y)).unwrap_or(&0.0) + c.every
            || (c.patient && t < *self.a.cold.get(&(x, y)).unwrap_or(&0.0))
        {
            return;
        }
        let mut ids: Vec<Id> = match (c.serve, &self.a.stamp) {
            (Serve::Stall | Serve::Refuse, _) => self.a.heard.iter().rev().copied().collect(),
            (_, Some(s)) => s.words.iter().rev().copied().filter(|&i| self.l.live(i)).collect(),
            _ => return,
        };
        if !self.roll() {
            ids.retain(|&i| self.n[y].pool.has(i));
            if c.serve == Serve::Drip {
                ids.retain(|&i| !self.n[y].held.iter().any(|s| s.has(i)));
                ids.truncate(2);
                if !self.spend(cut(99)) {
                    return;
                }
            }
            ids.sort();
            self.a.offered.insert((x, y), t);
            let stamp = Some(Stamp::new(ids.clone(), if c.serve == Serve::Drip { 1 } else { 0 }));
            return self.send(x, y, Msg::Offer(Rc::new(Offer { stamp, ids })));
        }
        if c.serve == Serve::Drip {
            ids.truncate(c.drip)
        }
        if c.serve == Serve::Tease {
            let served = &self.n[x].peer[y].bodies;
            ids.retain(|i| !served.contains_key(i));
            ids.truncate(c.drip)
        }
        let mut credit = refill(&mut self.n[x].peer[y].sent, t, 1500.0, 20e3) - 16.0;
        // Heads for the attacker's own payments and for its invented ones go first.
        let mut heads: Vec<Id> = self.a.own.iter().copied().filter(|i| ids.contains(i)).collect();
        let have = self.a.lures.entry((x, y)).or_default().len();
        let fee = if c.serve == Serve::Tease { 1 } else { 128 };
        for _ in have..c.lure {
            if credit > 34.0 * (heads.len() + 1) as f64 {
                let i = self.invent(fee, None);
                self.a.lures.get_mut(&(x, y)).unwrap().push(i);
                heads.push(i)
            }
        }
        if !heads.is_empty() {
            credit -= 34.0 * heads.len() as f64;
            self.send(x, y, Msg::Heads(heads))
        }
        let lures = self.a.lures[&(x, y)].clone();
        ids.truncate(850.min((credit / ID).max(0.0) as usize).saturating_sub(lures.len()));
        ids.extend(lures);
        self.n[x].peer[y].sent.0 = credit - ID * ids.len() as f64;
        if ids.is_empty() || self.n[x].peer[y].sent.0 < 0.0 {
            self.n[x].peer[y].sent.0 = credit;
            return;
        }
        self.a.offered.insert((x, y), t);
        let stamp = self.a.stamp.clone().map(|s| {
            let all = c.serve == Serve::Fair || (c.serve == Serve::Pad && self.c.rule != Rule::NeverCut);
            let mut w = if all { [s.words.clone(), ids.clone()].concat() } else { ids.clone() };
            if c.serve == Serve::Pad && all {
                w.extend(self.a.junk.iter().take(2000usize.saturating_sub(w.len())))
            }
            Stamp::new(w, s.anchor)
        });
        self.send(x, y, Msg::Offer(Rc::new(Offer { stamp, ids })));
    }
    pub fn attacker_gets(&mut self, s: Addr, d: Addr, m: Msg) {
        let (c, t) = (self.c.attack.clone(), self.t);
        let late = if matches!(c.serve, Serve::Pad | Serve::Tease) { 1.9 } else { 0.0 };
        match m {
            Msg::Heads(ref h) if self.active() => {
                for &i in h {
                    if self.a.seen.insert(i) {
                        self.a.heard.push(i)
                    }
                }
                if c.drain && self.n[s].role == Role::Merger {
                    for &i in h {
                        self.send(d, s, Msg::GetProof(i))
                    }
                }
                self.receive(s, d, m, 0.0)
            }
            Msg::Proof(i, _) if !self.n[d].req.contains_key(&i) => {}
            Msg::Proof(..) | Msg::Refuse => self.receive(s, d, m, 0.0),
            Msg::GetProof(i) => {
                if self.l.at(i).real && self.l.at(i).pay.is_none() {
                    self.send(d, s, Msg::Proof(i, anchor(self.l.height) - self.a.behind.get(&i).unwrap_or(&0)))
                } else if let (true, Some(&a)) = (self.passes(d, s, i), self.n[d].wp.get(&i)) {
                    self.send_later(1.35, d, s, Msg::Proof(i, a))
                }
            }
            Msg::GetStamp(o, mut want) => match c.serve {
                Serve::Stall => {
                    self.a.cold.insert((d, s), t + 152.1);
                }
                Serve::Refuse => {
                    self.a.cold.insert((d, s), t + 30.6);
                    self.send_later(0.45, d, s, Msg::Refuse)
                }
                // A stamp on another list than the running one costs a cut.
                _ => {
                    if !self.roll() || self.spend(cut(99)) {
                        want.retain(|&i| self.l.at(i).real);
                        for &i in &want {
                            self.n[d].peer[s].bodies.insert(i, 1);
                        }
                        if c.serve == Serve::Tease {
                            self.a.cold.insert((d, s), t + 154.5);
                        }
                        self.send_later(late, d, s, Msg::Stamp(o.stamp.clone().unwrap(), want))
                    }
                }
            },
            Msg::GetBodies(want) => {
                if want.iter().all(|&i| self.l.at(i).real) {
                    for &i in &want {
                        self.n[d].peer[s].bodies.insert(i, 1);
                    }
                    self.send_later(late, d, s, Msg::Bodies(want))
                }
            }
            _ => {}
        }
    }
}
