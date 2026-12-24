//! Links, pools, wallet proofs and mergers (Appendix C, lines 1 to 12), with the changes of the other rules.
use crate::attack::Mode;
use crate::base::*;
use crate::sim::*;
use std::rc::Rc;

/// A byte credit (level, time) that fills at this rate up to this cap.
pub fn refill(c: &mut (f64, f64), t: f64, rate: f64, cap: f64) -> f64 {
    *c = ((c.0 + (t - c.1) * rate).min(cap), t);
    c.0
}

impl Sim {
    pub fn warm(&self, x: Addr, y: Addr) -> bool {
        let p = &self.n[x].peer[y];
        !self.roll() || ((self.old(y) || p.proved) && self.t >= p.cool)
    }
    fn link(&mut self, x: Addr, y: Addr) {
        for (a, b) in [(x, y), (y, x)] {
            let (t, roll) = (self.t, self.roll());
            let n = &mut self.n[a];
            n.links.push(b);
            let p = &mut n.peer[b];
            (p.linked, p.outbound, p.since) = (true, a == x, t);
            if p.read.1 == 0.0 {
                (p.read, p.sent) = ((1500.0, t), (1500.0, t))
            }
            // A new link is offered the pool, twenty heads a second.
            if n.role != Role::Miner || !roll {
                n.peer[b].out = n.pool.ids().enumerate().map(|(k, i)| (t + k as f64 / 20.0, i)).collect()
            }
        }
    }
    pub fn unlink(&mut self, x: Addr, y: Addr) {
        for (a, b) in [(x, y), (y, x)] {
            self.cancel(a, b);
            let n = &mut self.n[a];
            n.links.retain(|&z| z != b);
            n.peer[b].linked = false;
            n.peer[b].offered.clear();
            n.m.offers.remove(&b);
        }
    }
    pub fn ban(&mut self, x: Addr, y: Addr) {
        if y >= ADDRS {
            return;
        }
        if !self.roll() {
            self.n[x].peer[y].fails += 1;
            return;
        }
        self.n[x].peer[y].banned = true;
        if self.n[x].peer[y].linked {
            self.unlink(x, y)
        }
    }
    pub fn cool(&mut self, x: Addr, y: Addr, s: f64) {
        let p = &mut self.n[x].peer[y];
        p.cool = p.cool.max(self.t + s);
        self.cancel(x, y);
    }
    fn cancel(&mut self, x: Addr, y: Addr) {
        let ids: Vec<Id> = self.n[x].req.iter().filter(|r| r.1.0 == y).map(|r| *r.0).collect();
        for i in ids {
            self.close_req(x, i)
        }
    }
    pub fn close_req(&mut self, x: Addr, id: Id) {
        let n = &mut self.n[x];
        if let Some((y, _)) = n.req.remove(&id) {
            n.peer[y].open -= 1;
            n.peer[y].void.insert(id);
            for k in &self.l.at(id).keys {
                n.reqkey.remove(k);
            }
        }
    }
    pub fn request(&mut self, x: Addr, y: Addr, id: Id) {
        let n = &mut self.n[x];
        n.req.insert(id, (y, self.t));
        n.peer[y].open += 1;
        n.peer[y].had.insert(id);
        for &k in &self.l.at(id).keys {
            n.reqkey.insert(k, id);
        }
        self.send(x, y, Msg::GetProof(id));
    }
    fn accepts(&self, y: Addr, x: Addr) -> bool {
        let (n, m) = (&self.n[y], &self.n[x]);
        if n.atk {
            return self.c.attack.mode != Mode::Shut && !m.atk;
        }
        if n.peer[x].banned || n.links.iter().filter(|&&z| !n.peer[z].outbound).count() >= 32 {
            return false;
        }
        match self.c.rule {
            Rule::Fetch | Rule::Reference => true,
            Rule::Oracle if m.atk => false,
            Rule::Single if n.role == Role::Miner => x == 4,
            _ => {
                x < LISTED
                    && (n.role != Role::Miner || m.role == Role::Merger || (m.role == Role::Relay && self.old(x)))
            }
        }
    }
    pub fn try_link(&mut self, x: Addr, y: Addr) -> bool {
        if x == y || self.n[x].peer[y].linked || self.n[x].peer[y].banned || self.t < self.n[x].peer[y].tried + 30.0 {
            return false;
        }
        self.n[x].peer[y].tried = self.t;
        let back = self.n[x].atk || self.c.rule != Rule::Oracle || !self.n[y].atk;
        if back && self.accepts(y, x) {
            self.link(x, y);
            true
        } else {
            false
        }
    }
    /// Line 1. Without the roll, eight random addresses.
    fn relink(&mut self, x: Addr) {
        let out = |s: &Sim| s.n[x].links.iter().filter(|&&z| s.n[x].peer[z].outbound).count();
        if out(self) >= 8 {
            return;
        }
        let mut all: Vec<Addr> = (0..LISTED).filter(|&y| self.on_roll(y)).collect();
        if !self.roll() {
            self.rng.shuffle(&mut all);
            for y in all {
                if out(self) < 8 {
                    self.try_link(x, y);
                }
            }
            return;
        }
        all.sort_by(|&a, &b| self.n[a].listed.total_cmp(&self.n[b].listed));
        if self.c.rule == Rule::Scatter {
            self.rng.shuffle(&mut all);
            all.sort_by_key(|&y| !self.old(y))
        }
        let plan = match self.n[x].role {
            Role::Miner => [(Role::Miner, 0), (Role::Merger, 99), (Role::Relay, 99)],
            Role::Merger => [(Role::Miner, 5), (Role::Merger, 1), (Role::Relay, 99)],
            Role::Relay => [(Role::Miner, 4), (Role::Merger, 2), (Role::Relay, 99)],
        };
        let miner = self.n[x].role == Role::Miner;
        for (role, most) in plan {
            for &y in &all {
                if self.n[y].role != role || (miner && self.c.rule == Rule::Single && y != 4) {
                    continue;
                }
                let have =
                    self.n[x].links.iter().filter(|&&z| self.n[z].role == role && self.n[x].peer[z].outbound).count();
                let spare = miner
                    && role == Role::Relay
                    && all.iter().any(|&z| {
                        self.n[z].role == Role::Merger && !self.n[x].peer[z].linked && !self.n[x].peer[z].banned
                    });
                if have < most && out(self) < 8 - spare as usize && (!miner || role == Role::Merger || self.old(y)) {
                    self.try_link(x, y);
                }
            }
        }
    }

    /// Would the node take this body? Lines 6 and 7.
    fn wants(&self, x: Addr, id: Id, handed: bool) -> bool {
        let n = &self.n[x];
        if !n.pool.admits(&self.l, id) {
            return false;
        }
        let riv = n.pool.rivals(&self.l, id);
        if riv.is_empty() || !self.roll() || n.role == Role::Miner {
            return true;
        }
        if self.c.rule == Rule::NeverCut
            && riv.iter().any(|&r| {
                n.stamp.iter().chain(&n.batch).any(|s| s.has(r))
                    || matches!(&n.job, Some((_, Job::Gather(v, _))) if v.contains(&r))
            })
        {
            return false;
        }
        let (e, merger) = (&n.pool.e[&riv[0]], n.role == Role::Merger);
        if !merger && (riv.len() > 1 || self.l.at(riv[0]).keys != self.l.at(id).keys || (!handed && e.fetched_bump)) {
            return false;
        }
        riv.iter().all(|r| {
            let e = &n.pool.e[r];
            self.t - e.since >= 180.0 || ((merger || handed) && e.swapped != self.l.height)
        })
    }
    fn anchor_ok(&self, a: u32) -> bool {
        let now = anchor(self.l.height);
        a == now || (self.moved && a + 8 == now)
    }
    /// Line 8: a wallet proof is served and taken on request at the current anchor or the one before.
    fn recent(&self, a: u32) -> bool {
        let now = anchor(self.l.height);
        !self.roll() || a == now || a + 8 == now
    }
    /// Line 9: a new body enters, and its head goes out.
    fn take(&mut self, x: Addr, from: Addr, id: Id, age: f64, handed: bool) {
        let t = self.t;
        self.n[x].pool.admit(&self.l, id, age, t, !handed);
        let roll = self.roll();
        if self.n[x].role == Role::Miner {
            self.n[x].m.loose.insert(id);
            if roll {
                return;
            }
        }
        if handed {
            self.n[x].handed.insert(id);
        }
        let wait = if roll && self.n[x].role == Role::Merger && !handed { 1.0 } else { 0.0 };
        let mut to: Vec<Addr> = self.n[x].links.iter().copied().filter(|&y| y != from).collect();
        self.rng.shuffle(&mut to);
        let mut now = 0;
        for y in to {
            if roll && self.n[y].role == Role::Miner {
                self.n[x].peer[y].out.push((t, id));
                continue;
            }
            now += 1;
            let d = wait + if now <= 4 { 0.0 } else { 1.5 * self.rng.f() };
            if d == 0.0 && self.passes(x, y, id) {
                self.send(x, y, Msg::Heads(vec![id]))
            } else {
                self.n[x].peer[y].out.push((t + d, id))
            }
        }
    }
    fn flush(&mut self, x: Addr, y: Addr, second: bool) {
        let miner = self.roll() && self.n[y].role == Role::Miner;
        if (miner && !second) || self.n[x].peer[y].out.is_empty() {
            return;
        }
        let (t, l) = (self.t, &self.l);
        let n = &mut self.n[x];
        if n.peer[y].out.iter().all(|o| o.0 > t) {
            return;
        }
        let pool = &n.pool;
        let p = &mut n.peer[y];
        p.out.retain(|o| pool.has(o.1));
        let mut due: Vec<Id> = p.out.iter().filter(|o| o.0 <= t).map(|o| o.1).collect();
        if miner {
            due.sort_by_key(|&i| std::cmp::Reverse(l.at(i).fee));
            let mut c = refill(&mut p.sent, t, 1500.0, 20e3) - 8.0;
            due.retain(|&i| {
                let ok = l.at(i).head() <= c;
                if ok {
                    c -= l.at(i).head()
                }
                ok
            });
            if !due.is_empty() {
                p.sent.0 = c
            }
        }
        let sent: Set<Id> = due.iter().copied().collect();
        p.out.retain(|o| !sent.contains(&o.1));
        due.retain(|&i| self.passes(x, y, i));
        if !due.is_empty() {
            self.send(x, y, Msg::Heads(due))
        }
    }
    /// Line 10.
    fn fetch(&mut self, x: Addr, y: Addr) {
        let (warm, t) = (self.warm(x, y), self.t);
        let mut k = 0;
        while k < self.n[x].peer[y].offered.len().min(64) && self.n[x].peer[y].open < 6 {
            let (id, when, tries) = self.n[x].peer[y].offered[k];
            if !self.wants(x, id, false) || tries >= 3 {
                self.n[x].peer[y].offered.remove(k);
                if tries < 3 && !self.n[x].pool.has(id) && self.l.live(id) {
                    self.n[x].pool.refused.insert(id);
                    self.n[x].later.push((id, y))
                }
                continue;
            }
            k += 1;
            if t < when + if warm { 0.0 } else { 0.9 } {
                continue;
            }
            let busy: Vec<Id> = self.l.at(id).keys.iter().filter_map(|k| self.n[x].reqkey.get(k).copied()).collect();
            if busy.iter().any(|b| !warm || self.warm(x, self.n[x].req[b].0)) {
                continue;
            }
            for b in busy {
                self.close_req(x, b)
            }
            self.n[x].peer[y].offered[k - 1] = (id, t, tries + 1);
            self.request(x, y, id);
        }
    }
    /// Line 11: 1 MB a second for each old address and 0.7 for a new one, and under the roll a queue below 0.3 s.
    fn may_serve(&mut self, x: Addr, y: Addr) -> bool {
        let rate = if self.old(y) { 1e6 } else { 0.7e6 };
        let (t, roll) = (self.t, self.roll());
        let p = &mut self.n[x].peer[y];
        if roll && p.serve > t + 0.3 {
            return false;
        }
        p.serve = p.serve.max(t) + PROOF / rate;
        true
    }
    pub fn receive(&mut self, s: Addr, d: Addr, m: Msg, bytes: f64) {
        let (miner, roll, t) = (self.n[d].role == Role::Miner, self.roll(), self.t);
        // Line 5.
        if let (true, Msg::Heads(_) | Msg::Offer(_)) = (roll, &m) {
            let p = &mut self.n[d].peer[s];
            let c = if miner { refill(&mut p.read, t, 1500.0, 21e3) } else { refill(&mut p.read, t, 33e3, 33e3) };
            if bytes > c + 1500.0 {
                if miner {
                    self.ban(d, s)
                }
                return;
            }
            p.read.0 -= bytes;
        }
        if let (true, Msg::Stamp(..) | Msg::Bodies(_)) = (roll && miner, &m) {
            if self.n[d].peer[s].owed == 0 {
                return self.ban(d, s);
            }
            self.n[d].peer[s].owed -= 1;
        }
        match m {
            Msg::Heads(h) if miner && roll => self.miner_heads(d, s, h),
            Msg::GetProof(_) | Msg::GetStamp(..) | Msg::GetBodies(_) if miner && roll => {}
            Msg::Heads(h) => {
                for i in h {
                    let q = &mut self.n[d].peer[s].offered;
                    if q.len() < 2000 {
                        q.push_back((i, t, 0))
                    }
                }
                self.fetch(d, s);
            }
            Msg::GetProof(i) => {
                let n = &self.n[d];
                let paid = !roll || n.role != Role::Merger || n.credit >= 1.0 || n.handed.contains(&i);
                match n.wp.get(&i).copied() {
                    Some(a) if paid && self.recent(a) && !n.peer[s].served.contains(&i) && self.may_serve(d, s) => {
                        if !self.n[d].handed.contains(&i) {
                            self.n[d].credit -= 1.0
                        }
                        self.n[d].peer[s].served.insert(i);
                        self.send(d, s, Msg::Proof(i, a))
                    }
                    _ => self.send(d, s, Msg::Refuse),
                }
            }
            Msg::Refuse => {
                let prompt = self.n[d].m.asked_at(s).is_none_or(|a| t < a + 0.6);
                self.cool(d, s, if prompt { 30.0 } else { 150.0 });
                if miner {
                    self.exchange_failed(d, s)
                }
            }
            Msg::Proof(i, a) => {
                let asked = self.n[d].req.get(&i).is_some_and(|r| r.0 == s) || self.n[d].peer[s].void.contains(&i);
                if roll && miner && !asked {
                    self.ban(d, s)
                } else if !self.recent(a) {
                    self.cool(d, s, 150.0);
                    self.n[d].peer[s].void.remove(&i);
                } else if self.n[d].req.get(&i).is_some_and(|r| r.0 == s) {
                    self.n[d].credit += 0.8;
                    self.check(s, d, m)
                } else if roll && !self.n[d].peer[s].void.remove(&i) {
                    if miner { self.ban(d, s) } else { self.cool(d, s, 150.0) }
                } else if self.wants(d, i, false) {
                    self.check(s, d, m)
                } else {
                    self.n[d].peer[s].refused += PROOF
                }
            }
            Msg::HandIn(..) if miner && roll => self.ban(d, s),
            Msg::HandIn(i, a) => {
                if (self.anchor_ok(a) || !roll) && self.wants(d, i, true) {
                    self.check(s, d, m)
                } else {
                    self.n[d].visits -= 1
                }
            }
            Msg::Offer(o) if roll => {
                if miner && self.n[s].role == Role::Merger {
                    self.n[d].m.offers.insert(s, (o, false));
                }
            }
            Msg::Offer(o) => {
                if self.c.rule == Rule::Fetch
                    && self.stamp_fits(d, &o.ids)
                    && !self.n[d].asked.iter().any(|a| a.0.ids.iter().any(|i| o.ids.binary_search(i).is_ok()))
                {
                    self.n[d].asked.push((o.clone(), s, t));
                    self.send(d, s, Msg::GetStamp(o, vec![]));
                }
            }
            Msg::GetStamp(o, want) => {
                let fresh = !self.n[d].peer[s].stamps.iter().any(|p| Rc::ptr_eq(p, &o));
                if fresh && self.may_serve(d, s) {
                    let v = &mut self.n[d].peer[s].stamps;
                    v.push(o.clone());
                    if v.len() > 8 {
                        v.remove(0);
                    }
                    let b = self.bodies(d, s, want);
                    self.send(d, s, Msg::Stamp(o.stamp.clone().unwrap(), b))
                } else {
                    self.send(d, s, Msg::Refuse)
                }
            }
            Msg::GetBodies(want) => {
                let b = self.bodies(d, s, want);
                self.send(d, s, Msg::Bodies(b))
            }
            Msg::Stamp(..) => self.check(s, d, m),
            Msg::Bodies(b) => self.miner_bodies(d, s, b),
        }
    }
    /// A body is served twice to each address.
    fn bodies(&mut self, x: Addr, y: Addr, mut want: Vec<Id>) -> Vec<Id> {
        let p = &mut self.n[x].peer[y];
        want.retain(|&i| {
            let c = p.bodies.entry(i).or_insert(0);
            *c += 1;
            *c <= 2
        });
        want
    }
    pub fn checked(&mut self, s: Addr, d: Addr, m: Msg) {
        match m {
            Msg::Proof(i, a) | Msg::HandIn(i, a) => {
                let handed = matches!(m, Msg::HandIn(..));
                if handed {
                    self.n[d].visits -= 1
                }
                if self.n[d].req.get(&i).is_some_and(|r| r.0 == s) {
                    self.close_req(d, i);
                    self.n[d].peer[s].void.remove(&i);
                }
                if !self.l.at(i).real {
                    return self.ban(d, s);
                }
                if self.wants(d, i, handed) {
                    self.n[d].wp.insert(i, a);
                    self.take(d, s, i, self.t, handed)
                }
                if !handed && self.n[d].peer[s].linked && !(self.roll() && self.n[d].role == Role::Miner) {
                    self.fetch(d, s)
                }
            }
            Msg::Stamp(st, b) if self.roll() => self.miner_stamp(d, s, st, b),
            Msg::Stamp(st, _) => {
                self.n[d].asked.retain(|a| a.0.ids != st.words);
                if st.anchor == 0 {
                    return self.ban(d, s);
                }
                if self.stamp_fits(d, &st.words) {
                    self.hold(d, s, st)
                }
            }
            _ => {}
        }
    }
    pub fn node_tick(&mut self, x: Addr, second: bool) {
        let t = self.t;
        if second && !self.n[x].atk {
            self.relink(x)
        }
        let late: Vec<Addr> = self.n[x].req.values().filter(|r| t > r.1 + 1.5).map(|r| r.0).collect();
        for y in late {
            self.cool(x, y, 150.0)
        }
        self.n[x].asked.retain(|a| t < a.2 + 2.0);
        let miner = self.n[x].role == Role::Miner;
        for y in self.n[x].links.clone() {
            if miner && self.roll() {
                break;
            }
            self.flush(x, y, second);
            self.fetch(x, y);
        }
        if self.n[x].atk {
            return;
        }
        match self.n[x].role {
            Role::Miner => self.miner_tick(x, second),
            Role::Merger => {
                if second {
                    self.merge(x)
                }
            }
            Role::Relay => {}
        }
    }
    /// Line 8, and the shelf of line 6.
    pub fn new_block(&mut self, x: Addr, undone: &[Id]) {
        let (h, t) = (self.l.height, self.t);
        let (gone, shelf) = self.n[x].pool.new_block(&self.l);
        let n = &mut self.n[x];
        n.extra = true;
        for (i, age) in gone {
            n.kept.insert(i, (age, h));
        }
        for p in &mut n.peer {
            (p.fails, p.refused) = (0, 0.0);
            for i in undone {
                p.had.remove(i);
            }
        }
        let back: Vec<(Id, f64)> = undone.iter().filter_map(|&i| n.kept.get(&i).map(|k| (i, k.0))).collect();
        n.kept.retain(|_, k| k.1 + 3 > h);
        n.held.retain(|s| s.words.iter().all(|&i| self.l.live(i)));
        if n.role == Role::Miner {
            self.miner_block(x, &back)
        }
        for &(i, age) in back.iter().chain(&shelf) {
            let n = &self.n[x];
            if !n.pool.admits(&self.l, i) || !n.pool.rivals(&self.l, i).is_empty() {
                if shelf.iter().any(|s| s.0 == i) && n.pool.total() > 1936 {
                    self.n[x].pool.shelf.push((i, age))
                }
                continue;
            }
            if n.role == Role::Miner && n.m.covers(i) {
                self.n[x].pool.admit(&self.l, i, age, t, false)
            } else if n.wp.contains_key(&i) {
                for p in &mut self.n[x].peer {
                    p.served.remove(&i);
                    p.bodies.remove(&i);
                }
                self.take(x, ADDRS, i, age, false)
            }
        }
        let n = &mut self.n[x];
        let (pool, kept) = (&n.pool, &n.kept);
        let shelved: Set<Id> = pool.shelf.iter().map(|s| s.0).collect();
        n.wp.retain(|i, _| pool.has(*i) || kept.contains_key(i) || shelved.contains(i));
        // Refused offers are tested again.
        for (i, y) in std::mem::take(&mut n.later) {
            if n.peer[y].linked && self.l.live(i) && t - self.l.at(i).born < 300.0 {
                n.peer[y].offered.push_back((i, t, 0))
            }
        }
        if self.c.rule == Rule::NeverCut && n.role == Role::Merger {
            let dead = |v: &[Id]| v.iter().any(|&i| !self.l.live(i));
            if n.stamp.as_ref().is_some_and(|s| dead(&s.words)) {
                n.stamp = None;
                n.last = t - 11.0
            }
            if n.batch.as_ref().is_some_and(|s| dead(&s.words)) {
                n.batch = None
            }
            if matches!(&n.job, Some((_, Job::Gather(v, _) | Job::Join(v, _))) if dead(v)) {
                n.job = None;
                n.last = t - 11.0
            }
        }
    }
    pub fn done(&mut self, x: Addr, j: Job) {
        if self.n[x].role == Role::Miner {
            return self.miner_done(x, j);
        }
        match j {
            Job::Gather(v, a) if !self.roll() => {
                let s = Stamp::new(v, a);
                if self.stamp_fits(x, &s.words) {
                    self.hold(x, x, s)
                }
            }
            Job::Gather(v, a) => self.n[x].batch = Some(Stamp::new(v, a)),
            Job::Join(v, a) => {
                self.n[x].stamp = Some(Stamp::new(v, a));
                self.offer(x)
            }
            Job::Close(..) => {}
        }
        self.merge(x);
    }

    /// Lines 12 and 19: the largest group of wallet proofs at one anchor. Once in a block, the next group follows
    /// without waiting.
    pub fn one_anchor(&mut self, x: Addr, ids: &mut Vec<Id>) -> u32 {
        let n = &mut self.n[x];
        let (skip, all) = (n.skip.take(), ids.len());
        let mut count: Map<u32, usize> = Map::default();
        for i in ids.iter() {
            if Some(n.wp[i]) != skip {
                *count.entry(n.wp[i]).or_default() += 1
            }
        }
        let a = count.into_iter().max_by_key(|c| (c.1, c.0)).map_or(0, |c| c.0);
        ids.retain(|i| n.wp[i] == a);
        if skip.is_none() && ids.len() < all && n.extra {
            (n.extra, n.skip) = (false, Some(a))
        }
        a
    }
    /// Line 12.
    fn merge(&mut self, x: Addr) {
        let rule = self.c.rule;
        if self.n[x].job.is_some() || rule == Rule::Reference {
            return;
        }
        if let Some(b) = self.n[x].batch.take() {
            let n = &self.n[x];
            let Some(s) = n.stamp.clone() else {
                self.n[x].stamp = Some(b);
                return self.offer(x);
            };
            let keep =
                s.words.iter().chain(&b.words).copied().filter(|&i| rule == Rule::NeverCut || n.pool.has(i)).collect();
            let lift = if s.anchor != b.anchor { STEP } else { 0.0 };
            return self.prove(
                x,
                0,
                lift + cut(s.words.len() + b.words.len()),
                Job::Join(keep, s.anchor.max(b.anchor)),
            );
        }
        let (n, l) = (&self.n[x], &self.l);
        let under = |i: Id| n.stamp.iter().chain(&n.held).any(|s| s.has(i));
        let (next, due) = (n.skip.is_some(), n.skip.is_some() || self.t >= n.last + 11.0);
        if !due && (rule == Rule::Fetch || n.pool.total() < 700) {
            return;
        }
        let mut new: Vec<Id> = if rule == Rule::Fetch { n.pool.template(l, |_| true) } else { n.pool.ids().collect() };
        let frozen: Set<u32> = n
            .stamp
            .iter()
            .filter(|_| rule == Rule::NeverCut)
            .flat_map(|s| &s.words)
            .flat_map(|&i| l.at(i).keys.iter().copied())
            .collect();
        new.retain(|&i| !under(i) && !l.at(i).keys.iter().any(|k| frozen.contains(k)));
        if !due && l.units(&new) < 700 {
            return;
        }
        let a = self.one_anchor(x, &mut new);
        if next && new.is_empty() {
            return;
        }
        let (n, l) = (&self.n[x], &self.l);
        let used = n.stamp.as_ref().map_or(0, |s| l.units(&s.words));
        let room = if rule == Rule::NeverCut { ROOM - used } else { 700 };
        new = l.fit(&new, room);
        new.retain(|&i| l.at(i).u <= room);
        let cut_due = n.stamp.clone().filter(|s| rule != Rule::NeverCut && s.words.iter().any(|&i| !n.pool.has(i)));
        if !next {
            self.n[x].last = self.t
        }
        if new.len() > (rule == Rule::Fetch) as usize {
            self.prove(x, new.len(), 0.0, Job::Gather(new, a))
        } else if let Some(s) = cut_due {
            let keep = s.words.iter().copied().filter(|&i| self.n[x].pool.has(i)).collect();
            self.prove(x, 0, cut(s.words.len()), Job::Join(keep, s.anchor))
        }
    }
    /// Up to 850 ids, those not yet requested first, as far as the credit of line 5 goes.
    fn offer(&mut self, x: Addr) {
        let s = self.n[x].stamp.clone().unwrap();
        for y in self.n[x].links.clone() {
            if self.n[y].role != Role::Miner {
                continue;
            }
            let n = &mut self.n[x];
            let mut ids: Vec<Id> = if self.c.rule == Rule::NeverCut {
                s.words.clone()
            } else {
                n.pool.ids().filter(|&i| s.has(i)).collect()
            };
            let p = &mut n.peer[y];
            ids.sort_by_key(|i| p.bodies.contains_key(i));
            ids.truncate(850.min(((refill(&mut p.sent, self.t, 1500.0, 20e3) - 8.0) / ID).max(0.0) as usize));
            if ids.is_empty() || (self.c.rule == Rule::NeverCut && ids.len() < s.words.len()) {
                continue;
            }
            p.sent.0 -= 8.0 + ID * ids.len() as f64;
            self.send(x, y, Msg::Offer(Rc::new(Offer { stamp: Some(s.clone()), ids })));
        }
    }

    /// The fetch-everything rule for strangers' stamps.
    fn stamp_fits(&self, x: Addr, ids: &[Id]) -> bool {
        let n = &self.n[x];
        let tpl: Set<Id> = n.pool.template(&self.l, |_| true).into_iter().collect();
        if ids.len() < 2 || !ids.iter().all(|i| tpl.contains(i)) {
            return false;
        }
        let (riv, rest): (Vec<_>, Vec<_>) = n.held.iter().partition(|s| ids.iter().any(|&i| s.has(i)));
        riv.iter().all(|s| s.words.len().ilog2() < ids.len().ilog2())
            && riv.iter().map(|s| 2 * s.words.len() - 1).sum::<usize>() < 2 * ids.len() - 1
            && rest.iter().map(|s| s.words.len()).sum::<usize>() + ids.len() <= 1000
    }
    fn hold(&mut self, x: Addr, from: Addr, s: Rc<Stamp>) {
        self.n[x].held.retain(|h| !s.words.iter().any(|&i| h.has(i)));
        self.n[x].held.push(s.clone());
        let o = Rc::new(Offer { ids: s.words.clone(), stamp: Some(s) });
        for y in self.n[x].links.clone() {
            if y != from {
                self.send(x, y, Msg::Offer(o.clone()))
            }
        }
    }
}
