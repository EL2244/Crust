//! The network, the chain, the wallets and the meters (Appendix A, lines 4 to 10).
use crate::attack::{Attack, Attacker, Mode};
use crate::base::*;
use crate::miner::Miner;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Rule {
    Reference,
    Fetch,
    Vouch,
    Scatter,
    Uncapped,
    NeverCut,
    Oracle,
    Single,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Scene {
    Plain,
    Reorg,
    Swap,
    NoMerger,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Role {
    Miner,
    Merger,
    Relay,
}

/// Addresses: 0-3 miners, 4-6 mergers, 7-19 relays, 20-22 later mergers, 23-29 the attacker's listed ones, then its
/// others.
pub const LISTED: usize = 30;
pub const ADDRS: usize = LISTED + 128;
pub const START: f64 = 225.0;
pub const BLOCKS: f64 = 20.0;
pub const STOP: f64 = START + BLOCKS * BLOCK;
pub const END: f64 = STOP + 10.0 * BLOCK;
const NEVER: f64 = f64::INFINITY;

pub struct Offer {
    pub stamp: Option<Rc<Stamp>>,
    pub ids: Vec<Id>,
}
pub enum Msg {
    Heads(Vec<Id>),
    GetProof(Id),
    /// A wallet proof at an anchor, as an answer, a hand-in or an unrequested push.
    Proof(Id, u32),
    HandIn(Id, u32),
    Refuse,
    Offer(Rc<Offer>),
    GetStamp(Rc<Offer>, Vec<Id>),
    Stamp(Rc<Stamp>, Vec<Id>),
    GetBodies(Vec<Id>),
    Bodies(Vec<Id>),
}
enum Ev {
    Tick,
    Arrive(Addr, Addr, Msg),
    Checked(Addr, Addr, Msg),
    Send(Addr, Addr, Msg),
    Done(Addr, u64),
    Pay(usize),
    Again(usize),
    Visit(Addr, Id, u32),
    Leave(Addr),
    Block,
}

#[derive(Default)]
pub struct Peer {
    pub linked: bool,
    pub outbound: bool,
    pub since: f64,
    pub tried: f64,
    pub banned: bool,
    pub cool: f64,
    pub proved: bool,
    pub read: (f64, f64),
    pub sent: (f64, f64),
    pub serve: f64,
    pub served: Set<Id>,
    pub bodies: Map<Id, u8>,
    pub stamps: Vec<Rc<Offer>>,
    pub offered: VecDeque<(Id, f64, u8)>,
    pub open: u32,
    pub owed: u32,
    pub void: Set<Id>,
    pub had: Set<Id>,
    pub out: Vec<(f64, Id)>,
    pub fails: u32,
    pub refused: f64,
}
pub enum Job {
    Gather(Vec<Id>, u32),
    Join(Vec<Id>, u32),
    Close(Vec<Id>, u32, bool),
}

pub struct Node {
    pub role: Role,
    pub atk: bool,
    pub listed: f64,
    pub alive: bool,
    pub peer: Vec<Peer>,
    pub links: Vec<Addr>,
    up: f64,
    down: f64,
    check: f64,
    pub job: Option<(u64, Job)>,
    pub pool: Pool,
    pub wp: Map<Id, u32>,
    pub handed: Set<Id>,
    pub kept: Map<Id, (f64, u32)>,
    pub later: Vec<(Id, Addr)>,
    pub req: Map<Id, (Addr, f64)>,
    pub reqkey: Map<u32, Id>,
    pub credit: f64,
    pub visits: usize,
    pub stamp: Option<Rc<Stamp>>,
    pub batch: Option<Rc<Stamp>>,
    pub last: f64,
    pub extra: bool,
    pub skip: Option<u32>,
    pub held: Vec<Rc<Stamp>>,
    pub asked: Vec<(Rc<Offer>, Addr, f64)>,
    pub m: Miner,
    pub bytes: f64,
    pub work: f64,
    pub peak: f64,
}
pub struct Pay {
    pub t: f64,
    pub u: u32,
    pub rng: Rng,
    pub cur: Id,
    pub anchor: u32,
    pub tried: u32,
    pub via: Addr,
    pub full: bool,
    pub mined: f64,
    pub raised: f64,
    pub passed: bool,
    pub undone: Option<bool>,
    pub replay: u32,
}
pub struct Block {
    pub ids: Vec<Id>,
}
#[derive(Clone)]
pub struct Setup {
    pub rule: Rule,
    pub scene: Scene,
    pub rate: f64,
    pub seed: u64,
    pub attack: Attack,
    pub replay: Vec<(f64, u32, u32)>,
}

pub struct Sim {
    pub c: Setup,
    pub t: f64,
    q: BinaryHeap<Reverse<(u64, u64, usize)>>,
    evs: Vec<Option<Ev>>,
    free: Vec<usize>,
    seq: u64,
    pub l: Ledger,
    pub n: Vec<Node>,
    pub pays: Vec<Pay>,
    pub chain: Vec<Block>,
    pub rng: Rng,
    blocks: Rng,
    delay: Vec<f64>,
    pub a: Attacker,
    pub moved: bool,
    event: f64,
    pub count_from: f64,
    pub uploads: f64,
    pub wallet: f64,
    pub proofs: f64,
    pub lost: f64,
    pub atk_mined: Vec<(f64, u32, u32)>,
}

impl Sim {
    pub fn new(c: Setup) -> Sim {
        let mut r = Rng(c.seed * 1000 + 1);
        let level = c.attack.level;
        let mut n = vec![];
        for i in 0..ADDRS {
            let atk = i >= 23;
            let role = match i {
                0..=3 => Role::Miner,
                4..=6 | 20..=22 => Role::Merger,
                23..=29 if i - 23 < c.attack.mergers => Role::Merger,
                _ => Role::Relay,
            };
            let alive = match i {
                4..=6 => c.scene != Scene::NoMerger,
                20..=22 => false,
                23 => level >= 1,
                24..=29 => level >= 2,
                _ => true,
            };
            let listed = if i < 20 {
                -1000.0 - 1000.0 * r.f()
            } else if i >= LISTED || !atk {
                NEVER
            } else if c.attack.early {
                -3000.0
            } else {
                -500.0
            } + i as f64;
            let mut pool = Pool::default();
            pool.inherit = matches!(c.rule, Rule::Fetch | Rule::Reference);
            n.push(Node {
                role,
                atk,
                listed,
                alive,
                peer: (0..ADDRS).map(|_| Peer { tried: -99.0, ..Default::default() }).collect(),
                links: vec![],
                up: 0.0,
                down: 0.0,
                check: 0.0,
                job: None,
                pool,
                wp: Map::default(),
                handed: Set::default(),
                kept: Map::default(),
                later: vec![],
                req: Map::default(),
                reqkey: Map::default(),
                credit: 0.0,
                visits: 0,
                stamp: None,
                batch: None,
                last: -11.0 * r.f(),
                extra: true,
                skip: None,
                held: vec![],
                asked: vec![],
                m: Miner::default(),
                bytes: 0.0,
                work: 0.0,
                peak: 0.0,
            });
        }
        let delay = (0..LISTED * LISTED).map(|_| 0.05 + 0.2 * r.f()).collect();
        let mut s = Sim {
            t: 0.0,
            q: BinaryHeap::new(),
            evs: vec![],
            free: vec![],
            seq: 0,
            l: Ledger { height: 100, ..Default::default() },
            n,
            pays: vec![],
            chain: vec![],
            rng: Rng(c.seed * 1000 + 2),
            blocks: Rng(c.seed * 1000 + 3),
            delay,
            a: Attacker::default(),
            moved: false,
            event: START + 8.0 * BLOCK,
            count_from: START,
            uploads: 0.0,
            wallet: 0.0,
            proofs: 0.0,
            lost: 0.0,
            atk_mined: vec![],
            c,
        };
        let (mut w, mut t) = (Rng(s.c.seed * 1000 + 4), 0.0);
        loop {
            t += w.exp(1.0 / s.c.rate);
            if t > STOP {
                break;
            }
            let x = w.f();
            let u = if x < 0.95 {
                1
            } else if x < 0.985 {
                2
            } else if x < 0.997 {
                4
            } else if x < 0.999 {
                16
            } else {
                64
            };
            let rng = Rng(w.next());
            s.new_pay(t, u, rng, 0);
        }
        for (t, u, fee) in s.c.replay.clone() {
            let rng = Rng(w.next());
            s.new_pay(t, u, rng, fee)
        }
        s.at(0.0, Ev::Tick);
        // Each phase has its mean number of blocks, at uniform times at least a second apart.
        for (a, b) in [(0.0, START), (START, STOP), (STOP, END)] {
            let k = ((b - a) / BLOCK) as usize;
            let mut v: Vec<f64> = (0..k).map(|_| (b - a - k as f64) * s.blocks.f()).collect();
            v.sort_by(f64::total_cmp);
            for (i, x) in v.into_iter().enumerate() {
                s.at(a + x + i as f64 + 0.5, Ev::Block)
            }
        }
        s
    }
    fn new_pay(&mut self, t: f64, u: u32, rng: Rng, replay: u32) {
        self.pays.push(Pay {
            t,
            u,
            rng,
            cur: 0,
            anchor: 0,
            tried: 0,
            via: 0,
            full: false,
            mined: NEVER,
            raised: NEVER,
            passed: false,
            undone: None,
            replay,
        });
        self.at(t, Ev::Pay(self.pays.len() - 1));
    }
    fn at(&mut self, t: f64, e: Ev) {
        let i = match self.free.pop() {
            Some(i) => {
                self.evs[i] = Some(e);
                i
            }
            None => {
                self.evs.push(Some(e));
                self.evs.len() - 1
            }
        };
        self.seq += 1;
        self.q.push(Reverse((t.to_bits(), self.seq, i)));
    }
    pub fn run(mut self) -> Sim {
        while let Some(Reverse((t, _, i))) = self.q.pop() {
            self.t = f64::from_bits(t);
            if self.t > END {
                break;
            }
            self.free.push(i);
            match self.evs[i].take().unwrap() {
                Ev::Tick => self.tick(),
                Ev::Arrive(s, d, m) => self.arrive(s, d, m),
                Ev::Checked(s, d, m) => {
                    if self.n[d].alive {
                        self.checked(s, d, m)
                    }
                }
                Ev::Send(s, d, m) => self.send(s, d, m),
                Ev::Done(x, k) => {
                    if self.n[x].job.as_ref().is_some_and(|j| j.0 == k) && self.n[x].alive {
                        let j = self.n[x].job.take().unwrap().1;
                        self.done(x, j)
                    }
                }
                Ev::Pay(p) => self.release(p),
                Ev::Again(p) => self.again(p),
                Ev::Visit(d, i, a) => self.upload(d, i, a),
                Ev::Leave(d) => self.n[d].visits -= 1,
                Ev::Block => self.block(),
            }
        }
        self
    }
    pub fn roll(&self) -> bool {
        !matches!(self.c.rule, Rule::Fetch | Rule::Reference)
    }
    pub fn metered(&self) -> bool {
        self.t >= START && self.t < STOP
    }
    pub fn old(&self, x: Addr) -> bool {
        self.t - self.n[x].listed >= 150.0
    }
    pub fn on_roll(&self, x: Addr) -> bool {
        x < LISTED && self.n[x].alive && self.n[x].listed <= self.t
    }

    /// Bytes that the meters count, and bytes of bodies, which only take time.
    fn size(&self, m: &Msg) -> (f64, f64) {
        let body = |ids: &[Id]| self.l.units(ids) as f64 * UNIT;
        match m {
            Msg::Heads(h) => (8.0 + h.iter().map(|&i| self.l.at(i).head()).sum::<f64>(), 0.0),
            Msg::GetProof(_) | Msg::Refuse => (8.0 + ID, 0.0),
            Msg::Proof(i, _) | Msg::HandIn(i, _) => (PROOF, body(&[*i])),
            Msg::Offer(o) => (8.0 + ID * o.ids.len() as f64, 0.0),
            Msg::GetStamp(_, w) | Msg::GetBodies(w) => (8.0 + 2.0 * w.len() as f64, 0.0),
            Msg::Stamp(s, b) => (PROOF + 32.0 * s.words.len() as f64, body(b)),
            Msg::Bodies(b) => (8.0, body(b)),
        }
    }
    fn meter(&mut self, x: Addr, other: Addr, bytes: f64) {
        let miner = self.n[x].role == Role::Miner;
        if self.metered()
            && (miner || other >= ADDRS || !self.n[other].atk)
            && (!miner || self.t < self.event || self.t >= self.count_from)
        {
            self.n[x].bytes += bytes
        }
    }
    /// A source of ADDRS is an honest wallet.
    pub fn send(&mut self, s: Addr, d: Addr, m: Msg) {
        let (counted, body) = self.size(&m);
        let len = counted + body;
        let fast = |x: Addr| x < ADDRS && self.n[x].atk;
        let delay = if fast(s) || fast(d) {
            0.01
        } else if s == ADDRS {
            0.15
        } else {
            self.delay[s.min(d) * LISTED + s.max(d)]
        };
        let (rs, rd) = (if fast(s) { 125e6 } else { 12.5e6 }, if fast(d) { 125e6 } else { 12.5e6 });
        let mut left = self.t + len / rs;
        if s < ADDRS {
            if self.n[s].atk {
                if self.a.messages == 0 {
                    return;
                }
                self.a.messages -= 1
            }
            self.n[s].up = self.n[s].up.max(self.t) + len / rs;
            left = self.n[s].up;
            self.meter(s, d, counted);
        }
        let when = (left + delay).max(self.n[d].down.max(self.t + delay) + len / rd);
        self.n[d].down = when;
        self.at(when, Ev::Arrive(s, d, m));
    }
    pub fn send_later(&mut self, dt: f64, s: Addr, d: Addr, m: Msg) {
        self.at(self.t + dt, Ev::Send(s, d, m))
    }
    fn arrive(&mut self, s: Addr, d: Addr, m: Msg) {
        if !self.n[d].alive || (!matches!(m, Msg::HandIn(..)) && !self.n[d].peer[s].linked) {
            return;
        }
        if s < ADDRS
            && !self.roll()
            && (self.n[d].peer[s].fails >= 4 || (self.n[d].peer[s].refused >= 7.6e6 && matches!(m, Msg::Proof(..))))
        {
            return;
        }
        let bytes = self.size(&m).0;
        self.meter(d, s, bytes);
        if self.n[d].atk { self.attacker_gets(s, d, m) } else { self.receive(s, d, m, bytes) }
    }
    /// Checks queue on a core of their own.
    pub fn check(&mut self, s: Addr, d: Addr, m: Msg) {
        let charged = self.metered() && (self.n[d].role == Role::Miner || s >= ADDRS || !self.n[s].atk);
        let n = &mut self.n[d];
        n.check = n.check.max(self.t) + CHECK;
        if charged {
            n.work += CHECK
        }
        let t = n.check;
        self.at(t, Ev::Checked(s, d, m));
    }
    /// The prover makes one move at a time. A gather runs on two cores.
    pub fn prove(&mut self, x: Addr, gathered: usize, steps: f64, j: Job) {
        let g = if gathered > 0 { gather(gathered) } else { 0.0 };
        let wall = g / 2.0 + steps;
        if self.metered() {
            self.n[x].work += g + steps
        }
        self.n[x].job = Some((self.seq, j));
        self.at(self.t + wall, Ev::Done(x, self.seq));
    }
    fn tick(&mut self) {
        let second = (self.t * 10.0).round() as u64 % 10 == 0;
        for x in 0..LISTED {
            if self.n[x].alive {
                self.node_tick(x, second)
            }
        }
        self.attack_tick(second);
        if second {
            for x in 0..23 {
                let n = &mut self.n[x];
                n.peak = n.peak.max(n.wp.len() as f64 * PROOF + (n.pool.total() + 1000) as f64 * UNIT);
            }
        }
        self.at(self.t + 0.1, Ev::Tick);
    }

    // Wallets.
    fn release(&mut self, p: usize) {
        let (u, fee) = (self.pays[p].u, self.pays[p].replay.max(self.pays[p].u));
        let keys = self.l.keys(2 * u);
        self.pays[p].cur = self.l.add(Body { u, keys, fee, real: true, pay: Some(p), born: self.t });
        self.pays[p].anchor = anchor(self.l.height);
        self.hand_in(p, ADDRS);
    }
    /// A random listed relay or merger, other than the last one. The rules on the roll add a second with probability
    /// 0.3.
    fn hand_in(&mut self, p: usize, not: Addr) {
        let shut = self.c.attack.mode != Mode::Mute;
        let to: Vec<Addr> = (4..LISTED)
            .filter(|&x| {
                self.on_roll(x) && x != not && !(shut && self.n[x].atk) && !(self.pays[p].replay > 0 && x >= 20)
            })
            .collect();
        let pay = &mut self.pays[p];
        let (i, j, two) = (pay.rng.below(to.len()), pay.rng.below(to.len() - 1), pay.rng.f() < 0.3);
        (pay.via, pay.tried, pay.full) = (to[i], self.l.height, false);
        let (id, an, counted) = (pay.cur, pay.anchor, pay.replay == 0);
        let mut dst = vec![to[i]];
        if two && self.roll() {
            dst.push(to[(i + 1 + j) % to.len()])
        }
        for d in dst {
            if self.metered() && counted {
                self.uploads += 1.0;
                self.wallet += 1.0
            }
            self.upload(d, id, an);
        }
    }
    fn upload(&mut self, d: Addr, id: Id, an: u32) {
        if self.visit(d) {
            return self.send(ADDRS, d, Msg::HandIn(id, an));
        }
        let next = (d + 1..20).chain(4..20).find(|&x| self.n[x].alive).unwrap();
        self.at(self.t + 0.2, Ev::Visit(next, id, an));
    }
    /// A visit holds an inbound link until its proof is checked. A wallet that finds none free tries the next address.
    pub fn visit(&mut self, d: Addr) -> bool {
        let n = &mut self.n[d];
        let ok = n.atk || n.visits + n.links.iter().filter(|&&z| !n.peer[z].outbound).count() < 32;
        if ok {
            n.visits += 1
        }
        ok
    }
    /// A visit that sends nothing is dropped after 0.5 s.
    pub fn idle_visit(&mut self, d: Addr) {
        self.at(self.t + 0.5, Ev::Leave(d))
    }
    /// Four blocks after its last try, and 30 to 90 s, a wallet sends again. It doubles its fee, up to 4m per unit, if
    /// a block was full.
    fn resend(&mut self, full: bool) {
        for p in 0..self.pays.len() {
            let pay = &mut self.pays[p];
            if pay.t > self.t || pay.mined < NEVER {
                continue;
            }
            pay.full |= full;
            if self.l.height < pay.tried + 4 {
                continue;
            }
            pay.tried = self.l.height;
            let d = 30.0 + 60.0 * pay.rng.f();
            self.at(self.t + d, Ev::Again(p));
        }
    }
    fn again(&mut self, p: usize) {
        let metered = self.metered();
        let pay = &mut self.pays[p];
        if pay.mined < NEVER {
            return;
        }
        let b = self.l.at(pay.cur);
        let bump = pay.full && b.fee * 2 <= 4 * b.u;
        if (bump || pay.anchor != anchor(self.l.height)) && metered && pay.replay == 0 {
            self.wallet += STEP / POINT
        }
        if bump {
            let nb = Body { u: b.u, keys: b.keys.clone(), fee: b.fee * 2, real: true, pay: Some(p), born: self.t };
            pay.cur = self.l.add(nb);
            pay.raised = self.t;
        }
        pay.anchor = anchor(self.l.height);
        if pay.undone == Some(false) {
            pay.undone = None;
            self.lost += 1.0
        }
        let via = pay.via;
        self.hand_in(p, via);
    }

    // The chain.
    fn block(&mut self) {
        let w = self.blocks.below(4);
        let old = anchor(self.l.height);
        if self.t >= self.event && self.count_from == START && self.c.scene == Scene::Reorg {
            // Two blocks are undone, and three empty ones take their place.
            self.count_from = self.t;
            let k = self.chain.len() - 2;
            let undone: Vec<Id> = self.chain.drain(k..).flat_map(|b| b.ids).collect();
            for &i in &undone {
                for k in self.l.at(i).keys.clone() {
                    self.l.spent[k as usize] = false
                }
                let b = self.l.at(i);
                match b.pay {
                    Some(p) => {
                        (self.pays[p].mined, self.pays[p].undone, self.pays[p].tried) =
                            (NEVER, Some(false), self.l.height + 1);
                        if self.pays[p].t >= START && self.pays[p].replay == 0 {
                            self.wallet -= (b.fee - b.u) as f64
                        }
                    }
                    None => {
                        let k = self.atk_mined.iter().position(|m| *m == (b.born, b.u, b.fee)).unwrap();
                        self.atk_mined.remove(k);
                    }
                }
            }
            for _ in 0..3 {
                self.chain.push(Block { ids: vec![] })
            }
            self.l.height += 1;
            self.moved = old != anchor(self.l.height);
            for x in 0..LISTED {
                if self.n[x].alive {
                    self.new_block(x, &undone)
                }
            }
            return self.resend(false);
        }
        let (ids, proofs) = self.n[w].m.ready.take().unwrap_or((vec![], 0));
        let low = ids.iter().map(|&i| self.l.at(i).class()).min().unwrap_or(9);
        for &i in &ids {
            assert!(self.l.live(i) && self.l.at(i).real);
            for k in self.l.at(i).keys.clone() {
                self.l.spent[k as usize] = true
            }
            let b = self.l.at(i);
            match b.pay {
                Some(p) => {
                    self.pays[p].mined = self.t;
                    if self.pays[p].undone.is_some() {
                        self.pays[p].undone = Some(true)
                    }
                    if self.pays[p].t >= START && self.pays[p].replay == 0 {
                        self.wallet += (b.fee - b.u) as f64
                    }
                }
                None => self.atk_mined.push((b.born, b.u, b.fee)),
            }
        }
        for p in &mut self.pays {
            if p.mined == NEVER && p.raised + 60.0 < self.t && self.l.at(p.cur).class() > low {
                p.passed = true
            }
        }
        let units = self.l.units(&ids);
        assert!(units <= ROOM);
        if self.metered() {
            self.proofs += proofs as f64
        }
        for x in 0..23 {
            if self.n[x].alive {
                self.meter(x, ADDRS, FINAL * proofs as f64)
            }
        }
        self.chain.push(Block { ids });
        self.l.height += 1;
        self.moved = old != anchor(self.l.height);
        if self.c.scene == Scene::Swap {
            if self.t >= self.event && self.n[4].alive {
                self.event = self.t;
                self.count_from = NEVER;
                self.a.swap = self.l.height;
                for x in 4..7 {
                    for y in self.n[x].links.clone() {
                        self.unlink(x, y)
                    }
                    self.n[x].alive = false
                }
                for x in 20..23 {
                    self.n[x].alive = true;
                    self.n[x].listed = self.t + x as f64 * 1e-3;
                    self.n[x].last = self.t + 3.0 * (x - 20) as f64
                }
            } else if self.count_from == NEVER && self.l.height == self.a.swap + 2 {
                self.count_from = self.t
            }
        }
        for x in 0..LISTED {
            if self.n[x].alive {
                self.new_block(x, &[])
            }
        }
        self.attack_block();
        self.resend(units > 436);
    }
}
