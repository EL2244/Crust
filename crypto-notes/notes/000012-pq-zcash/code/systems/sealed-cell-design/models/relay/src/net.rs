//! Nodes under relay rules R1 to R7 of A.9, on a clock of one second.
use crate::rng::Rng;
use std::collections::BTreeMap;
use std::hash::{BuildHasherDefault, Hasher};

/// A multiplicative hash for small integer keys.
#[derive(Default)]
pub struct Quick(u64);

impl Hasher for Quick {
    fn write(&mut self, bytes: &[u8]) {
        let mut x = [0; 8];
        x[..bytes.len()].copy_from_slice(bytes);
        self.0 = u64::from_le_bytes(x).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(32);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Quick>>;

pub const BLOCK: f64 = 75.;
pub const RELAYS: usize = 11;
pub const MINERS: usize = 4;
const CHOSEN: usize = 3;
const BW: u32 = 50;
pub const BARE: u32 = 20;
const POOL: u32 = 16 * BW;
const RHO: f64 = 2. * BW as f64;
/// Mean delay before an announcement, in seconds.
const DELAY: f64 = 4.;

pub type Id = usize;
pub type Key = u32;

pub struct Tx {
    pub keys: Vec<Key>,
    pub cells: u32,
    pub e: u32,
    pub h: u32,
    /// The version of block h on which the proofs were made.
    pub anchor: u32,
}

impl Tx {
    pub fn w(&self) -> u32 {
        2 * self.cells + 3
    }
    pub fn x(&self) -> u32 {
        self.h + 64
    }
    fn level(&self, j: u32) -> u32 {
        (self.e + j).min(2)
    }
    fn priority(&self, j: u32) -> f64 {
        (1 << self.level(j)) as f64 / self.w() as f64
    }
}

/// Clauses that a run can switch off.
#[derive(Clone, Copy)]
pub struct Rules {
    pub key_bar: bool,
    /// Share of blocks whose miner has a seal of its list.
    pub sealed: f64,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Peer {
    Node(usize),
    /// A wallet or an attacker, which always serves what it offers.
    Outside,
}

pub struct Conn {
    peer: Peer,
    chosen: bool,
    waiting: Vec<(Id, u32)>,
    drawn: Option<(Id, u32)>,
}

struct Entry {
    id: Id,
    j: u32,
    public: bool,
    tie: f64,
}

#[derive(Default)]
pub struct Node {
    pool: Vec<Entry>,
    weight: u32,
    holder: HashMap<Key, Id>,
    tx_bar: HashMap<Id, (u32, u32)>,
    key_bar: HashMap<Key, (u32, u32, Id)>,
    token: HashMap<Id, u32>,
    store: Vec<(Id, u32)>,
    pub conns: Vec<Conn>,
    budget: [f64; 2],
    pub swallows: bool,
    /// Set whenever the mempool, a bar or a queue may have changed.
    pub changed: bool,
}

/// What became of an offer on an outside connection.
#[derive(Clone, Copy, PartialEq)]
pub enum Fate {
    Entered { elsewhere: bool },
    Dropped,
}

pub struct Net {
    pub rng: Rng,
    pub rules: Rules,
    pub now: u64,
    pub txs: Vec<Tx>,
    pub nodes: Vec<Node>,
    pub base: u32,
    pub chain: Vec<(u32, Vec<Id>)>,
    pub spent: HashMap<Key, Id>,
    pub mined: HashMap<Id, u32>,
    pub fates: Vec<(usize, usize, Id, Fate)>,
    due: BTreeMap<(u64, usize, Id), ()>,
    keys: Key,
    versions: u32,
}

impl Net {
    pub fn new(seed: u64, rules: Rules) -> Net {
        let mut rng = Rng(seed);
        let n = RELAYS + MINERS;
        let mut nodes: Vec<Node> = (0..n).map(|_| Node { budget: [RHO; 2], ..Default::default() }).collect();
        for a in 0..n {
            while nodes[a].conns.iter().filter(|c| c.chosen).count() < CHOSEN {
                let b = rng.below(n);
                if a != b && !nodes[a].conns.iter().any(|c| c.peer == Peer::Node(b)) {
                    nodes[a].conns.push(Conn { peer: Peer::Node(b), chosen: true, waiting: vec![], drawn: None });
                    nodes[b].conns.push(Conn { peer: Peer::Node(a), chosen: false, waiting: vec![], drawn: None });
                }
            }
        }
        let (spent, mined, due) = Default::default();
        let chain = vec![(0, vec![]); 65];
        Net { rng, rules, now: 0, txs: vec![], nodes, base: 8192, chain, spent, mined, fates: vec![], due, keys: 0, versions: 0 }
    }
    pub fn tip(&self) -> u32 {
        self.base + self.chain.len() as u32 - 1
    }
    pub fn h0(&self) -> u32 {
        (self.tip() - 10) / 8 * 8
    }
    pub fn fresh_keys(&mut self, n: u32) -> Vec<Key> {
        self.keys += n;
        (self.keys - n..self.keys).collect()
    }
    pub fn make(&mut self, keys: Vec<Key>, e: u32, h: u32) -> Id {
        let anchor = self.chain[(h - self.base) as usize].0;
        self.txs.push(Tx { cells: keys.len() as u32 / 2, keys, e, h, anchor });
        self.txs.len() - 1
    }
    pub fn connect(&mut self, node: usize) -> usize {
        self.nodes[node].conns.push(Conn { peer: Peer::Outside, chosen: false, waiting: vec![], drawn: None });
        self.nodes[node].conns.len() - 1
    }
    pub fn anchored(&self, id: Id) -> bool {
        self.chain[(self.txs[id].h - self.base) as usize].0 == self.txs[id].anchor
    }
    pub fn unspent(&self, id: Id) -> bool {
        self.txs[id].keys.iter().all(|k| !self.spent.contains_key(k))
    }
    pub fn key_held(&self, n: usize, k: Key) -> bool {
        self.nodes[n].holder.contains_key(&k)
    }
    pub fn holds(&self, n: usize, id: Id) -> bool {
        self.nodes[n].holder.get(&self.txs[id].keys[0]) == Some(&id)
    }
    pub fn waiting(&self, n: usize, c: usize) -> usize {
        self.nodes[n].conns[c].waiting.len() + self.nodes[n].conns[c].drawn.is_some() as usize
    }
    pub fn is_waiting(&self, n: usize, c: usize, id: Id) -> bool {
        let c = &self.nodes[n].conns[c];
        c.drawn.is_some_and(|d| d.0 == id) || c.waiting.iter().any(|d| d.0 == id)
    }

    /// The tests of R1 that an offer alone allows.
    fn offer_passes(&self, n: usize, id: Id, j: u32) -> bool {
        let (t, tip) = (&self.txs[id], self.tip());
        let barred = self.nodes[n].tx_bar.get(&id).is_some_and(|b| tip < b.0 && t.level(j) <= b.1);
        self.anchored(id) && tip >= t.h + 10 && t.x() >= tip + 4 && !barred && !self.mined.contains_key(&id)
    }
    /// The tests of R1 on the keys, which come with the body.
    fn body_passes(&self, n: usize, id: Id) -> bool {
        let (t, node) = (&self.txs[id], &self.nodes[n]);
        let barred = |k| node.key_bar.get(k).is_some_and(|b: &(u32, u32, Id)| self.tip() < b.0 && b.2 != id && t.e.min(2) <= b.1);
        self.unspent(id) && t.keys.iter().all(|k| !node.holder.contains_key(k) && !barred(k))
    }
    /// Whether the node would admit the transaction now.
    pub fn would_enter(&self, n: usize, id: Id, j: u32) -> bool {
        self.offer_passes(n, id, j) && self.body_passes(n, id)
    }
    pub fn offer(&mut self, n: usize, c: usize, id: Id, j: u32) {
        let known = self.nodes[n].token.get(&id).copied();
        let j = j.max(known.unwrap_or(0));
        if known.is_some() {
            self.nodes[n].token.insert(id, j); // R4
        }
        if self.holds(n, id) {
            let e = self.nodes[n].pool.iter_mut().find(|e| e.id == id).unwrap();
            if j > e.j {
                e.j = j;
                self.schedule(n, id);
            }
            return;
        }
        let room = self.waiting(n, c) < POOL as usize / 5;
        if !self.offer_passes(n, id, j) || !room {
            return self.tell(n, c, id, Fate::Dropped);
        }
        let conn = &mut self.nodes[n].conns[c];
        match conn.waiting.iter_mut().chain(conn.drawn.as_mut()).find(|o| o.0 == id) {
            Some(o) => o.1 = o.1.max(j),
            None => conn.waiting.push((id, j)),
        }
    }
    fn tell(&mut self, n: usize, c: usize, id: Id, fate: Fate) {
        if self.nodes[n].conns[c].peer == Peer::Outside {
            self.fates.push((n, c, id, fate));
        }
    }
    fn schedule(&mut self, n: usize, id: Id) {
        let at = self.now + 1 + (DELAY * self.rng.exp()) as u64;
        self.due.insert((at, n, id), ());
    }
    fn enter(&mut self, n: usize, id: Id, j: u32) {
        let tie = self.rng.exp();
        let (t, node) = (&self.txs[id], &mut self.nodes[n]);
        // R2
        while node.weight + t.w() > POOL {
            let i = self.rng.pick(node.pool.iter().map(|e| 1. / self.txs[e.id].priority(e.j))).unwrap();
            let (out, until) = (node.pool.swap_remove(i), self.base + self.chain.len() as u32 - 1 + 8);
            let o = &self.txs[out.id];
            node.weight -= o.w();
            node.tx_bar.insert(out.id, (until, o.level(out.j)));
            for k in &o.keys {
                node.holder.remove(k);
                if self.rules.key_bar {
                    node.key_bar.insert(*k, (until.min(o.x()), o.level(out.j), out.id));
                }
            }
        }
        node.weight += t.w();
        node.holder.extend(t.keys.iter().map(|k| (*k, id)));
        node.token.insert(id, j);
        node.pool.push(Entry { id, j, public: false, tie });
        self.schedule(n, id);
    }
    fn send(&mut self, from: usize, to: usize, id: Id, j: u32) {
        let c = self.nodes[to].conns.iter().position(|c| c.peer == Peer::Node(from)).unwrap();
        self.offer(to, c, id, j);
    }
    /// R6: announcements whose delay has passed.
    fn announce(&mut self) {
        while let Some(((at, n, id), _)) = self.due.first_key_value().map(|(k, v)| (*k, *v)) {
            if at > self.now {
                break;
            }
            self.due.pop_first();
            let swallows = self.nodes[n].swallows;
            let Some(e) = self.nodes[n].pool.iter_mut().find(|e| e.id == id).filter(|_| !swallows) else { continue };
            e.public = true;
            let j = e.j;
            for c in 0..self.nodes[n].conns.len() {
                if let Peer::Node(p) = self.nodes[n].conns[c].peer {
                    self.send(n, p, id, j);
                }
            }
        }
    }
    /// R5, with fetches that end within the second.
    fn fetch(&mut self, n: usize, chosen: bool) {
        let b = chosen as usize;
        self.nodes[n].budget[b] = (self.nodes[n].budget[b] + RHO / BLOCK).min(RHO);
        let idle = |c: &Conn| c.chosen != chosen || c.drawn.is_none() && c.waiting.is_empty();
        while self.nodes[n].budget[b] > 0. && !self.nodes[n].conns.iter().all(idle) {
            for c in self.nodes[n].conns.iter_mut().filter(|c| c.chosen == chosen && c.drawn.is_none() && !c.waiting.is_empty()) {
                let i = self.rng.pick(c.waiting.iter().map(|o| self.txs[o.0].priority(o.1)));
                c.drawn = i.map(|i| c.waiting.swap_remove(i));
            }
            let share = |c: &Conn| c.drawn.filter(|_| c.chosen == chosen).map_or(0., |o| 1. / self.txs[o.0].w() as f64);
            let Some(c) = self.rng.pick(self.nodes[n].conns.iter().map(share)) else { return };
            let (id, j) = self.nodes[n].conns[c].drawn.take().unwrap();
            self.nodes[n].changed = true;
            let served = match self.nodes[n].conns[c].peer {
                Peer::Node(p) => self.holds(p, id),
                Peer::Outside => true,
            };
            if !served || self.holds(n, id) || !self.offer_passes(n, id, j) {
                self.tell(n, c, id, Fate::Dropped);
            } else if !self.body_passes(n, id) {
                self.nodes[n].budget[b] -= self.txs[id].cells.div_ceil(8) as f64;
                self.tell(n, c, id, Fate::Dropped);
            } else {
                self.nodes[n].budget[b] -= self.txs[id].w() as f64;
                let elsewhere = (0..self.nodes.len()).any(|m| self.holds(m, id));
                self.enter(n, id, j);
                self.tell(n, c, id, Fate::Entered { elsewhere });
            }
        }
    }
    pub fn second(&mut self) {
        self.now += 1;
        self.announce();
        for n in 0..self.nodes.len() {
            self.fetch(n, true);
            self.fetch(n, false);
        }
    }

    /// R7.
    fn template(&mut self, n: usize) -> Vec<Id> {
        let key = |e: &Entry, tie: f64| (self.txs[e.id].e + e.j, self.txs[e.id].w() as f64 * tie, e.id);
        let order = |v: &mut Vec<(u32, f64, Id)>| v.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.total_cmp(&b.1)));
        let mut all: Vec<_> = self.nodes[n].pool.iter().map(|e| key(e, e.tie)).collect();
        order(&mut all);
        let mut room = BW;
        let (mut list, mut rest): (Vec<_>, Vec<_>) = all.into_iter().partition(|t| {
            let fits = self.txs[t.2].w() <= room;
            room -= fits as u32 * self.txs[t.2].w();
            fits
        });
        let (mut block, mut total, mut bare) = (vec![], 0, 0);
        if self.rng.chance(self.rules.sealed) {
            total = BW - room;
            block.extend(list.drain(..).map(|t| t.2));
        }
        for part in [&mut list, &mut rest] {
            part.iter_mut().for_each(|t| t.1 = self.txs[t.2].w() as f64 * self.rng.exp());
            order(part);
            for t in part.iter() {
                let w = self.txs[t.2].w();
                if bare + w <= BARE && total + w <= BW {
                    (bare, total) = (bare + w, total + w);
                    block.push(t.2);
                }
            }
        }
        block
    }
    pub fn mine(&mut self) {
        let n = RELAYS + self.rng.below(MINERS);
        let block = self.template(n);
        let height = self.tip() + 1;
        for id in &block {
            assert!(self.unspent(*id) && self.anchored(*id) && (self.txs[*id].h + 11..=self.txs[*id].x()).contains(&height));
            self.spent.extend(self.txs[*id].keys.iter().map(|k| (*k, *id)));
            self.mined.insert(*id, height);
        }
        self.chain.push((self.versions, block));
        self.new_tip(false);
    }
    /// The last `depth` blocks give way to one more than that, with no cells.
    pub fn reorganize(&mut self, depth: usize) {
        for (_, block) in self.chain.split_off(self.chain.len() - depth) {
            for id in block {
                for k in &self.txs[id].keys {
                    self.spent.remove(k);
                }
                self.mined.remove(&id);
            }
        }
        self.versions += 1;
        self.chain.extend(vec![(self.versions, vec![]); depth + 1]);
        self.new_tip(true);
    }
    /// R3, the new ties of R7 and the lists of R6.
    fn new_tip(&mut self, reorganized: bool) {
        let tip = self.tip();
        for n in 0..self.nodes.len() {
            self.nodes[n].changed = true;
            for e in std::mem::take(&mut self.nodes[n].pool) {
                let (alive, unspent) = (self.anchored(e.id) && self.txs[e.id].x() > tip, self.unspent(e.id));
                let node = &mut self.nodes[n];
                if alive && unspent {
                    let tie = if tip % 8 == 0 { self.rng.exp() } else { e.tie };
                    node.pool.push(Entry { tie, ..e });
                    continue;
                }
                node.weight -= self.txs[e.id].w();
                for k in &self.txs[e.id].keys {
                    node.holder.remove(k);
                }
                if alive {
                    node.store.push((e.id, tip));
                }
            }
            let node = &mut self.nodes[n];
            node.store.retain(|s| s.1 + 10 >= tip);
            while node.store.iter().map(|s| self.txs[s.0].w()).sum::<u32>() > POOL {
                node.store.remove(0);
            }
            for (id, at) in if reorganized { std::mem::take(&mut node.store) } else { vec![] } {
                let t = &self.txs[id];
                let free = t.keys.iter().all(|k| !self.nodes[n].holder.contains_key(k));
                if self.anchored(id) && self.unspent(id) && t.x() > tip && free {
                    let j = self.nodes[n].token[&id];
                    self.enter(n, id, j);
                } else {
                    self.nodes[n].store.push((id, at));
                }
            }
        }
        if tip % 8 == 3 {
            for n in 0..self.nodes.len() {
                let list: Vec<_> = self.nodes[n].pool.iter().filter(|e| e.public).map(|e| (e.id, e.j)).collect();
                for c in 0..self.nodes[n].conns.len() {
                    if let (Peer::Node(p), false) = (self.nodes[n].conns[c].peer, self.nodes[n].conns[c].chosen) {
                        list.iter().for_each(|o| self.send(n, p, o.0, o.1));
                    }
                }
            }
        }
    }
}
