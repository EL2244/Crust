//! Random histories, and the claims of F.2 tested after every approval.
//!
//! One user has two single accounts and a seat in a 2-of-3 account, whose other members have
//! hosts of their own and of which at most one key has leaked. A world runs 120 events on a
//! tree of at most four tips. The attacker holds every signature and decides what is mined and
//! what a mempool shows.
use crate::chain::*;
use crate::host::*;
use crate::rng::Rng;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
pub struct Report {
    pub count: BTreeMap<&'static str, u64>,
    /// The greatest T + 1 - x at a refusal of a live entry, at class 0 and otherwise.
    pub live_end: [Height; 2],
    pub sent_end: Height,
}
impl Report {
    pub fn add(&mut self, what: &'static str) {
        *self.count.entry(what).or_default() += 1;
    }
    pub fn join(&mut self, o: &Report) {
        o.count.iter().for_each(|(k, v)| *self.count.entry(k).or_default() += v);
        self.live_end = [0, 1].map(|k| self.live_end[k].max(o.live_end[k]));
        self.sent_end = self.sent_end.max(o.sent_end);
    }
    /// Names of the failed checks.
    pub fn failed(&self) -> Vec<&'static str> {
        self.count.keys().copied().filter(|k| k.starts_with("FAIL")).collect()
    }
}

struct Machine {
    host: Host,
    greatest: Block,
    image: Host,
    /// Never restored, rolled back, cloned, short of an entry or left with a gap in its reading.
    intact: bool,
    empty: bool,
    approvals: Vec<(Debt, Id, TxId)>,
    /// Requests of a calling program, repeated until they pass or end.
    program: Vec<Request>,
}

pub struct World {
    pub l: Ledger,
    pub g: Rng,
    pub ids: Id,
    m: Vec<Machine>,
    tips: Vec<usize>,
    deep: bool,
    debts: Vec<Request>,
    plans: Vec<Plan>,
    sent: Vec<TxId>,
    pub report: Report,
}

pub fn fund(l: &mut Ledger, owner: Account, value: i64, transparent: bool) -> TxId {
    l.add_tx(Tx { incoming: true, ..Default::default() }, &[(owner, value, transparent)])
}

pub fn sign(l: &mut Ledger, seats: &[(Account, usize)], p: Plan) {
    for &(account, seat) in seats.iter().filter(|s| l.accounts(p.tx).contains(&s.0)).collect::<Vec<_>>() {
        l.sigs[p.tx].push(Signature { account, seat, class: p.class, pin: p.pin });
    }
}

impl World {
    pub fn new(seed: u64, rules: Rules) -> World {
        let mut g = Rng(seed);
        let single = |kmax| Policy { t: 1, n: 1, kmax, leaked: None };
        let shared = Policy { t: 2, n: 3, kmax: g.below(3), leaked: g.chance(1, 3).then_some(2) };
        let mut l = Ledger::new(20_000, vec![single(0), single(g.below(3)), shared]);
        let start: Vec<TxId> = (0..12).map(|i| fund(&mut l, i % 3, g.log_range(20, 2000), false)).collect();
        let coin = fund(&mut l, 0, g.log_range(20, 2000), true);
        l.mine(0, &[&start[..], &[coin]].concat());
        l.forks[0].tip += g.range(20, 40);
        if g.chance(1, 3) {
            l.upgrade = (l.forks[0].tip + g.range(64, 400)) / 64 * 64;
        }
        let m = [vec![(0, 0), (1, 0), (2, 0)], vec![(2, 1)], vec![(2, 2)]].map(|seats| {
            let host = Host { seats, view: l.tip(0), read_from: 0, log: vec![], sessions: vec![], rules };
            Machine { greatest: host.view, image: host.clone(), host, intact: true, empty: true, approvals: vec![], program: vec![] }
        });
        let deep = g.chance(1, 4);
        World { l, g, ids: 0, m: m.into(), tips: vec![0], deep, debts: vec![], plans: vec![], sent: vec![], report: Report::default() }
    }
    fn some_signed(&mut self) -> Vec<TxId> {
        let odds = self.g.range(0, 3) as u64;
        (0..self.l.txs.len()).filter(|id| (self.l.txs[*id].incoming || !self.l.sigs[*id].is_empty()) && self.g.chance(odds, 6)).collect()
    }
    fn grow(&mut self) {
        let f = self.g.pick(&self.tips).unwrap();
        let n = if self.g.chance(1, 40) { self.g.log_range(100, 9000) } else { self.g.log_range(1, 60) };
        let want = self.some_signed();
        let before = self.g.range(0, n - 1);
        self.l.forks[f].tip += before;
        self.l.mine(f, &want);
        self.l.forks[f].tip += n - 1 - before;
        for i in 0..self.m.len() {
            if self.g.chance(3, 4) {
                self.look(i, f);
            }
        }
    }
    fn fork(&mut self) {
        let f = self.g.pick(&self.tips).unwrap();
        let depth = self.g.log_range(1, if self.deep { 201 } else { 128 });
        let tip = self.l.forks[f].tip;
        if tip - depth > 20_001 {
            let new = self.l.fork_at(self.l.block(f, tip - depth).unwrap());
            let want = self.some_signed();
            self.l.mine(new, &want);
            self.l.forks[new].tip += self.g.range(0, depth + 2);
            if self.tips.len() == 4 {
                let lowest = (0..4).min_by_key(|i| self.l.forks[self.tips[*i]].tip).unwrap();
                self.tips.remove(lowest);
            }
            self.tips.push(new);
        }
    }
    /// The host moves to the chain of fork f, at or somewhat below its tip, if finality allows.
    fn look(&mut self, i: usize, f: usize) {
        let tip = self.l.forks[f].tip;
        let y = if self.g.chance(1, 6) { tip - self.g.log_range(1, 40) } else { tip };
        let (m, Some(view)) = (&mut self.m[i], self.l.block(f, y)) else { return };
        let fixed = self.l.block(m.greatest.fork, m.greatest.height - FINALITY).unwrap();
        if y > 20_020 && (self.deep || self.l.holds(view, fixed)) {
            m.host.view = view;
            if y >= m.greatest.height {
                m.greatest = view;
            }
            m.host.upkeep(&self.l);
            // Claim WE.
            for e in &m.host.log {
                let group = || m.host.log.iter().filter(|o| o.id == e.id);
                let (last, x) = (group().map(|o| o.written).max().unwrap(), group().map(|o| o.x).max().unwrap());
                if y >= x + FINALITY || y - last >= 8374 && group().all(|o| o.written + 8246 >= o.x) {
                    self.report.add("FAIL claim WE");
                }
            }
        }
    }
    fn trouble(&mut self) {
        let (i, room) = (self.g.below(self.m.len()), self.m.len() < 6);
        let m = &mut self.m[i];
        match self.g.below(8) {
            0 => {
                (m.host.log, m.host.sessions, m.program, m.intact, m.empty) = (vec![], vec![], vec![], false, true);
            }
            1 => m.image = m.host.clone(),
            2 => {
                let view = m.host.view;
                (m.host, m.intact) = (Host { view, ..m.image.clone() }, false);
            }
            3 if room => {
                m.intact = false;
                let clone = Machine { host: m.host.clone(), image: m.image.clone(), approvals: vec![], program: vec![], ..*m };
                self.m.push(clone);
            }
            4 => {
                if let Some(e) = self.g.pick(&m.host.log) {
                    m.host.log.retain(|o| o.id != e.id);
                    m.intact = false;
                }
            }
            5 => (m.host.read_from, m.intact, m.empty) = (m.host.view.height - self.g.range(0, 20), false, false),
            6 => m.host.read_from = 0,
            _ => m.host.sessions.clear(),
        }
    }
    fn mempool(&mut self) {
        let (i, some) = (self.g.below(self.m.len()), self.some_signed());
        let (view, mut pool) = (self.m[i].host.view, Vec::<TxId>::new());
        let s = self.l.state(view);
        for id in some {
            if !self.l.txs[id].incoming && self.l.valid(id, view, &s) && !pool.iter().any(|o| meet(&self.l, *o, id)) {
                pool.push(id);
            }
        }
        self.m[i].empty &= pool.is_empty();
        self.m[i].host.read_mempool(&self.l, &pool, &mut self.ids);
    }
    fn new_request(&mut self, i: usize) -> Request {
        let own: Vec<Account> = self.m[i].host.seats.iter().map(|s| s.0).collect();
        let from = match self.g.pick(&own).unwrap() {
            0 if self.g.chance(1, 3) => vec![0, 1],
            a => vec![a],
        };
        let ahead = match self.g.below(8) {
            0 => self.g.range(0, 40),
            1 => self.g.log_range(30, 1200),
            2 => self.g.log_range(1000, 8200),
            _ => 0,
        };
        let (list_transparent, attended) = (from[0] == 0 && self.g.chance(1, 5), self.g.chance(3, 4));
        let (value, to_transparent) = (self.g.log_range(5, 1500), self.g.chance(1, 6));
        Request { debt: self.debts.len(), value, cancel: false, to_transparent, from, list_transparent, ahead, redo: None, attended }
    }
    /// A user who keeps duty U5 asks for a new payment, a retry, a cancel or a second approval of a kept plan.
    fn user(&mut self) {
        let i = self.g.below(self.m.len());
        let mut r = self.new_request(i);
        if self.debts.is_empty() || self.g.chance(1, 3) {
            self.debts.push(r.clone());
            return self.request(i, r, None);
        }
        let old = self.debts[self.debts.len() - 1 - self.g.below(self.debts.len().min(3))].clone();
        let shared = old.from == [2];
        if shared != (r.from == [2]) {
            r.from = old.from.clone();
            r.list_transparent = false;
        }
        if !self.m[i].host.seats.iter().any(|s| s.0 == r.from[0]) {
            return;
        }
        (r.debt, r.value, r.to_transparent) = (old.debt, old.value, old.to_transparent);
        r.redo = self.m[i].host.id_of(r.debt);
        r.attended |= r.redo.is_none();
        r.cancel = r.redo.is_some() && self.g.chance(1, 8);
        if r.attended && self.m[i].host.paid(&self.l, r.debt) {
            return;
        }
        let kept: Vec<Plan> = self.plans.iter().copied().filter(|p| self.l.txs[p.tx].pays.is_some_and(|d| d.0 == r.debt)).collect();
        let again = self.g.pick(&kept).filter(|_| !r.cancel && self.g.chance(1, 5)).and_then(|p| {
            let pin = self.l.block(self.m[i].host.view.fork, p.pin.height)?;
            Some(Plan { pin, ..p })
        });
        if again.is_some_and(|p| self.m[i].host.log.iter().any(|e| e.tx == p.tx)) && self.g.chance(1, 2) {
            (r.redo, r.attended) = (None, true);
        }
        self.request(i, r, again);
    }
    /// A plan from outside: any notes of the account, any height, class and existing block as pin.
    fn malicious(&mut self) {
        let i = self.g.below(self.m.len());
        let Some(mut r) = self.g.pick(&self.debts) else { return };
        let class = self.g.below(self.l.policies[r.from[0]].kmax + 1);
        let f = self.g.pick(&self.tips).unwrap();
        let h = (self.l.forks[f].tip - self.g.log_range(1, 150) + 8 + OFFSET[class]) / 8 * 8;
        let mine: Vec<NoteId> = (0..self.l.notes.len()).filter(|n| self.l.notes[*n].owner == r.from[0] && !self.l.notes[*n].transparent).collect();
        let (Some(pin), Some(n)) = (self.l.block(f, h - OFFSET[class]), self.g.pick(&mine)) else { return };
        if !self.m[i].host.seats.iter().any(|s| s.0 == r.from[0]) || self.m[i].host.paid(&self.l, r.debt) {
            return;
        }
        let tx = Tx { h, branch: self.l.branch(h), inputs: vec![n], pays: Some((r.debt, r.to_transparent)), ..Default::default() };
        let plan = Plan { tx: self.l.add_tx(tx, &[]), class, pin };
        (r.redo, r.attended) = (self.m[i].host.id_of(r.debt), true);
        if self.g.chance(1, 6) {
            // A host that lies skips W2. Only the horizon binds it.
            sign(&mut self.l, &self.m[i].host.seats, plan);
            self.m.iter_mut().for_each(|m| m.intact = false);
            self.horizon(plan, None);
        } else {
            self.consent(i, plan, &r);
        }
    }
    fn horizon(&mut self, p: Plan, honest: Option<Height>) {
        let x = self.l.txs[p.tx].x();
        let top = self.l.forks.iter().map(|f| f.tip).max().unwrap();
        if x - top > [96, 1280, 8256][p.class] || honest.is_some_and(|t| x - t > [86, 1270, 8246][p.class]) {
            self.report.add("FAIL claim WH");
        }
    }
    fn request(&mut self, i: usize, r: Request, kept: Option<Plan>) {
        let built = kept.map_or_else(|| self.m[i].host.build(&mut self.l, &r), Ok);
        let done = built.and_then(|p| {
            self.plans.push(p);
            if kept.is_none() && !r.list_transparent && self.l.txs[p.tx].inputs.iter().any(|n| self.l.notes[*n].transparent) {
                self.report.add("FAIL a plan spends an unlisted transparent input");
            }
            let why = self.consent(i, p, &r);
            if let (Some(Refusal::Live(a)), None) = (why, kept) {
                let (host, s) = (&self.m[i].host, self.l.state(self.m[i].host.view));
                let usable = |n: &NoteId| r.from.contains(&self.l.notes[*n].owner) && !self.l.notes[*n].transparent && host.free(&self.l, &s, *n, r.redo);
                if self.l.txs[a].inputs.iter().any(usable) {
                    self.report.add("FAIL a redo waits although it could meet the live try");
                }
            }
            why.map_or(Ok(p), Err)
        });
        match done {
            Ok(p) if r.from == [2] => {
                let others: Vec<usize> = (0..self.m.len()).filter(|j| !self.m[*j].host.seats.iter().any(|s| self.m[i].host.seats.contains(s))).collect();
                let j = self.g.pick(&others).unwrap();
                let r = Request { redo: self.m[j].host.id_of(r.debt), attended: true, ..r };
                if r.cancel || !self.m[j].host.paid(&self.l, r.debt) {
                    self.consent(j, p, &r);
                }
            }
            Ok(_) => {}
            Err(why) => {
                let plain = r.ahead == 0 && r.redo.is_none() && kept.is_none();
                if self.m[i].empty && plain && ![Refusal::Funds, Refusal::Branch].contains(&why) && !self.stale_branch(i) {
                    self.report.add("FAIL claim WL, empty disk");
                }
                let over = matches!(why, Refusal::Mined | Refusal::Shown | Refusal::NoEntry | Refusal::Class);
                if !r.attended && r.redo.is_some() && !over {
                    self.m[i].program.push(r);
                }
            }
        }
    }
    /// The first blocks of a branch, while h_0 still lies on the old one.
    fn stale_branch(&self, i: usize) -> bool {
        self.l.branch(self.m[i].host.h0()) != self.l.branch(self.m[i].host.view.height + 1)
    }
    /// W2 and APPROVE on one host, and the checks on the approval.
    fn consent(&mut self, i: usize, p: Plan, r: &Request) -> Option<Refusal> {
        self.ids += 1;
        let (view, before) = (self.m[i].host.view, self.m[i].host.log.clone());
        let forks: Vec<usize> = (0..self.l.forks.len()).collect();
        let settled = self.l.block(view.fork, view.height - FINALITY).unwrap();
        let keep = if p.class == 0 { vec![p.pin] } else { vec![p.pin, settled] };
        let (id, named) = match self.m[i].host.approve(&self.l, p, r, self.ids) {
            Ok(x) => x,
            Err(why) => {
                self.report.add("refusals");
                let x = |tx: TxId| self.l.last(self.l.txs[tx].branch, self.l.txs[tx].x());
                if let Refusal::Live(a) = why {
                    let both = Search { ledger: &self.l, need_signatures: false }.runs(&[a, p.tx], &forks, &keep);
                    self.report.add(if both { "refusals of a live try, both could run" } else { "refusals of a live try, no chain found" });
                    if p.class > 0 || self.l.txs[p.tx].h == self.m[i].host.h0() {
                        let end = &mut self.report.live_end[(p.class > 0) as usize];
                        *end = (*end).max(view.height + 1 - x(a));
                    }
                }
                if why == Refusal::Sent {
                    let last = before.iter().filter(|e| meet(&self.l, e.tx, p.tx)).map(|e| x(e.tx)).max().unwrap();
                    self.report.sent_end = self.report.sent_end.max(view.height + 1 - last);
                }
                return Some(why);
            }
        };
        self.report.add("approvals");
        self.m[i].empty = false;
        sign(&mut self.l, &self.m[i].host.seats, p);
        self.horizon(p, Some(view.height));
        if self.l.txs[p.tx].pays.is_some() {
            let search = Search { ledger: &self.l, need_signatures: false };
            if named.iter().any(|a| search.runs(&[*a, p.tx], &forks, &keep)) {
                self.report.add("FAIL claim WP");
            }
            let search = Search { ledger: &self.l, need_signatures: true };
            let earlier = self.m[i].approvals.iter().filter(|a| a.0 == r.debt && a.2 != p.tx);
            let twice: Vec<Id> = earlier.filter(|a| !self.deep && search.runs(&[a.2, p.tx], &forks, &[settled])).map(|a| a.1).collect();
            if !twice.is_empty() {
                self.report.add(match (self.m[i].intact && r.from != [2], twice.contains(&id)) {
                    (true, _) => "FAIL an intact host pays twice",
                    (false, true) => "paid twice under one id, after a loss or on the shared account",
                    (false, false) => "paid twice under two ids, after a loss or on the shared account",
                });
            }
            self.m[i].approvals.push((r.debt, id, p.tx));
        }
        let s = self.l.state(view);
        let last = |tx: TxId| self.l.last(self.l.txs[tx].branch, self.l.txs[tx].x());
        let known = self.m[i].intact || r.from == [2];
        let rival = |e: &Entry| e.tx != p.tx && self.sent.contains(&e.tx) && meet(&self.l, e.tx, p.tx) && self.l.valid(e.tx, view, &s);
        if known && before.iter().any(|e| rival(e) && last(e.tx) > self.l.txs[p.tx].h + 10) {
            self.report.add("FAIL an approval clashes with a logged try that was sent and can still be mined");
        }
        let open = |e: &&Entry| self.l.last(self.l.txs[e.tx].branch, e.x) >= view.height && self.l.txs[e.tx].inputs.iter().all(|n| !s.spent.contains_key(n));
        if before.iter().filter(open).any(|e| e.id != id && e.tx != p.tx && meet(&self.l, e.tx, p.tx)) {
            self.report.add("FAIL an approval takes the notes of another pending request");
        }
        None
    }
    fn release(&mut self) {
        let i = self.g.below(self.m.len());
        let view = self.m[i].host.view;
        for (_, p) in self.m[i].host.sessions.clone() {
            let rivals: Vec<TxId> = self.m[i].host.log.iter().filter(|e| e.sent && e.tx != p.tx).map(|e| e.tx).collect();
            if self.m[i].host.release(&self.l, p) == Some(true) {
                self.report.add("releases");
                self.sent.push(p.tx);
                let s = self.l.state(view);
                if rivals.iter().any(|o| meet(&self.l, *o, p.tx) && self.l.valid(*o, view, &s)) {
                    self.report.add("FAIL a release clashes with a try that the host sent and that can still be mined");
                }
            }
        }
    }
    pub fn run(mut self) -> Report {
        for _ in 0..120 {
            match self.g.below(20) {
                0..=5 => self.grow(),
                6 => self.fork(),
                7 => {
                    let (i, f) = (self.g.below(self.m.len()), self.g.pick(&self.tips).unwrap());
                    self.look(i, f);
                }
                8 if self.g.chance(1, 3) => self.trouble(),
                8 => {
                    let (owner, value, coin) = (self.g.below(3), self.g.log_range(20, 2000), self.g.chance(1, 6));
                    fund(&mut self.l, owner, value, coin && owner == 0);
                }
                9 => self.mempool(),
                10 => self.malicious(),
                11 | 12 => self.release(),
                13 => {
                    let i = self.g.below(self.m.len());
                    for r in std::mem::take(&mut self.m[i].program) {
                        self.request(i, r, None);
                    }
                }
                14 if self.l.upgrade < NEVER && self.l.forks.iter().all(|f| f.tip + 1 < self.l.upgrade) && self.g.chance(1, 2) => {
                    self.l.upgrade += 64;
                }
                _ => self.user(),
            }
        }
        self.report
    }
}
