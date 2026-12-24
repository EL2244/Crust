//! Miners: the vouching rule (Appendix C, lines 13 to 21), its variants, and the rules that fetch everything.
use crate::base::*;
use crate::sim::*;
use std::collections::VecDeque;
use std::rc::Rc;

#[derive(Default)]
pub struct Head {
    pub from: u32,
    pub first: f64,
    pub vouched: Option<f64>,
    pub ripe: f64,
    pub due: bool,
}
pub struct Exchange {
    peer: Addr,
    offer: Rc<Offer>,
    cover: bool,
    due: f64,
    until: f64,
    want: Vec<Id>,
    asked: Vec<Id>,
    fees: u32,
    entered: Vec<Id>,
    batch: u32,
    stamp: Option<Rc<Stamp>>,
    ripe: Vec<Id>,
}
/// The reply holds each body that was asked for, once.
fn answers(asked: &[Id], bodies: &[Id]) -> bool {
    bodies.len() == asked.len() && asked.iter().all(|i| bodies.contains(i))
}
#[test]
fn a_repeated_body_does_not_fill_a_reply() {
    assert!(answers(&[1, 2], &[2, 1]));
    assert!(!answers(&[1, 2], &[1]) && !answers(&[1, 2], &[1, 1]) && !answers(&[1, 2], &[1, 2, 2]));
}
#[derive(Default)]
pub struct Miner {
    pub heads: Map<Id, Head>,
    by: Map<(Addr, u32), Id>,
    fifo: Map<Addr, VecDeque<Id>>,
    recent: VecDeque<f64>,
    pub offers: Map<Addr, (Rc<Offer>, bool)>,
    ex: Option<Exchange>,
    round: f64,
    rounds: u32,
    now: bool,
    failed: bool,
    trial: f64,
    got: f64,
    counted: f64,
    merged: f64,
    own: Option<Rc<Stamp>>,
    fresh: bool,
    joins: Vec<(Rc<Stamp>, bool)>,
    old: Vec<(u32, Rc<Stamp>)>,
    pub loose: Set<Id>,
    dirty: bool,
    first: bool,
    list: Option<Rc<Stamp>>,
    closing: Option<Rc<Stamp>>,
    pub ready: Option<(Vec<Id>, u32)>,
}
impl Miner {
    pub fn asked_at(&self, y: Addr) -> Option<f64> {
        self.ex.as_ref().filter(|e| e.peer == y).map(|e| e.due - 2.0)
    }
    pub fn covers(&self, i: Id) -> bool {
        self.own.iter().chain(self.joins.iter().map(|j| &j.0)).any(|s| s.has(i))
    }
}
struct Score {
    peer: Addr,
    counted: Vec<Id>,
    fees: u32,
    cover: Vec<Id>,
}

impl Sim {
    fn fast(&self, x: Addr) -> bool {
        let m = &self.n[x].m;
        self.t > m.got + 40.0 && self.t > m.counted + 40.0
    }
    fn old_links(&self, x: Addr) -> u32 {
        self.n[x].links.iter().filter(|&&y| self.old(y)).fold(0, |a, &y| a | 1 << y)
    }
    fn is_ripe(&self, x: Addr, h: &Head) -> bool {
        h.vouched.is_some_and(|v| self.t >= h.ripe || (self.fast(x) && self.t >= v + 2.0))
    }
    fn open(&self, x: Addr, i: Id) -> bool {
        let n = &self.n[x];
        n.pool.admits(&self.l, i) && !n.m.list.as_ref().is_some_and(|s| s.has(i))
    }
    /// Line 13.
    pub fn miner_heads(&mut self, x: Addr, y: Addr, ids: Vec<Id>) {
        let (t, old) = (self.t, self.old_links(x));
        for i in ids {
            let known = self.c.rule == Rule::Oracle && self.l.at(i).real;
            let m = &mut self.n[x].m;
            let mut drop: Vec<Id> =
                self.l.at(i).keys.iter().filter_map(|&k| m.by.insert((y, k), i)).filter(|&j| j != i).collect();
            let q = m.fifo.entry(y).or_default();
            q.push_back(i);
            if q.len() > 2000 {
                drop.push(q.pop_front().unwrap())
            }
            for j in drop {
                if let Some(h) = m.heads.get_mut(&j) {
                    h.from &= !(1 << y)
                }
            }
            let h = m.heads.entry(i).or_insert(Head { first: t, ..Default::default() });
            h.from |= 1 << y;
            if h.vouched.is_none() && (known || 2 * (h.from & old).count_ones() > old.count_ones()) {
                while m.recent.front().is_some_and(|&r| r < t - 10.0) {
                    m.recent.pop_front();
                }
                m.recent.push_back(t);
                (h.vouched, h.ripe) = (Some(t), t + (19.0 + 0.04 * (m.recent.len() as f64 - 100.0).max(0.0)).min(31.0));
            }
        }
    }
    /// Line 14.
    fn score(&self, x: Addr, y: Addr, ripe: &[Id]) -> Score {
        let (m, l) = (&self.n[x].m, &self.l);
        let single = self.c.rule == Rule::Single;
        let (mut keys, mut used, mut s) =
            (Set::default(), Set::default(), Score { peer: y, counted: vec![], fees: 0, cover: vec![] });
        for &i in &m.offers[&y].0.ids {
            if m.loose.contains(&i) {
                s.cover.push(i);
                s.fees += l.at(i).fee;
                continue;
            }
            let Some(h) = m.heads.get(&i) else { continue };
            let own = h.from >> y & 1 == 1;
            if !(own || h.vouched.is_some()) {
                continue;
            }
            if self.n[x].pool.has(i) {
                keys.extend(l.at(i).keys.iter().copied())
            }
            if !self.open(x, i) || l.at(i).keys.iter().any(|k| used.contains(k)) {
                continue;
            }
            used.extend(l.at(i).keys.iter().copied());
            s.counted.push(i);
            s.fees += l.at(i).fee;
            let bump = own
                && h.vouched.is_none()
                && self.t - h.first >= if self.fast(x) { 2.0 } else { 19.0 }
                && !self.n[x].pool.rivals(l, i).is_empty();
            if single || (bump && self.warm(x, y)) {
                s.cover.push(i)
            }
        }
        s.cover.extend(ripe.iter().filter(|&&i| l.at(i).keys.iter().any(|k| used.contains(k) || keys.contains(k))));
        s
    }
    fn ripe(&self, x: Addr) -> Vec<Id> {
        self.n[x].m.heads.iter().filter(|(&i, h)| self.is_ripe(x, h) && self.open(x, i)).map(|h| *h.0).collect()
    }
    fn scores(&self, x: Addr, ripe: &[Id], fresh: bool) -> Vec<Score> {
        let mut v: Vec<Score> = self.n[x]
            .m
            .offers
            .iter()
            .filter(|o| !fresh || !o.1.1)
            .map(|o| self.score(x, *o.0, ripe))
            .filter(|s| s.fees > 0)
            .collect();
        v.sort_by(|a, b| self.n[a.peer].listed.total_cmp(&self.n[b.peer].listed));
        v
    }
    /// Lines 15 and 16.
    fn round(&mut self, x: Addr) {
        let t = self.t;
        let ripe = self.ripe(x);
        let m = &mut self.n[x].m;
        let (cover, failed) = (m.rounds % 2 == 0, m.failed);
        (m.round, m.now, m.failed) = (t, false, false);
        m.rounds += 1;
        let all = self.scores(x, &ripe, true);
        let key = |s: &&Score| (if cover { s.cover.len() } else { 0 }, s.fees);
        let best = all.iter().rev().filter(|s| self.warm(x, s.peer)).max_by_key(key);
        let m = &self.n[x].m;
        let more = |s: &Score| s.cover.len() as i64 - best.map_or(0, |b| b.cover.len()) as i64;
        let cold = all.iter().filter(|s| !self.warm(x, s.peer)).find(|s| {
            (cover && more(s) > 0 && t >= m.trial + if more(s) >= 16 { 4.0 } else { 20.0 })
                || (best.is_none() && t >= m.got + if failed { 4.0 } else { 20.0 })
        });
        let Some(s) = cold.or(best) else { return self.mark(x, cover.then_some(ripe)) };
        let y = s.peer;
        let mut want = s.counted.clone();
        if self.c.rule == Rule::NeverCut {
            want = m.offers[&y]
                .0
                .ids
                .iter()
                .copied()
                .filter(|&i| !self.n[x].pool.has(i) && !m.list.as_ref().is_some_and(|s| s.has(i)))
                .collect()
        }
        want.sort_by_key(|&i| std::cmp::Reverse(self.l.at(i).fee));
        let asked = if want.is_empty() { vec![] } else { self.l.fit(&want, 48) };
        want.retain(|i| !asked.contains(i));
        let (fees, trial) = (self.l.fees(&s.counted), cold.is_some());
        let m = &mut self.n[x].m;
        if trial {
            m.trial = t
        }
        let o = m.offers.get_mut(&y).unwrap();
        o.1 = true;
        let offer = o.0.clone();
        m.ex = Some(Exchange {
            peer: y,
            offer: offer.clone(),
            cover,
            due: t + 2.0,
            until: t + 99.0,
            want,
            asked: asked.clone(),
            fees,
            entered: vec![],
            batch: 48,
            stamp: None,
            ripe,
        });
        self.n[x].peer[y].owed += 1;
        self.send(x, y, Msg::GetStamp(offer, asked));
    }
    /// Line 17.
    pub fn miner_stamp(&mut self, x: Addr, y: Addr, s: Rc<Stamp>, bodies: Vec<Id>) {
        let t = self.t;
        let Some(e) = self.n[x].m.ex.as_mut().filter(|e| e.peer == y && e.stamp.is_none()) else {
            return self.cool(x, y, 150.0);
        };
        let whole = self.c.rule != Rule::NeverCut || s.words.len() == e.offer.ids.len();
        if s.anchor == 0 || s.words.len() > 2000 || !whole || !e.offer.ids.iter().all(|&i| s.has(i)) {
            self.ban(x, y);
            return self.exchange_failed(x, y);
        }
        if s.anchor < anchor(self.l.height - 2) || s.anchor > anchor(self.l.height) {
            self.cool(x, y, 150.0);
            return self.exchange_failed(x, y);
        }
        (e.stamp, e.until) = (Some(s), t + 6.0);
        self.miner_bodies(x, y, bodies);
    }
    pub fn miner_bodies(&mut self, x: Addr, y: Addr, bodies: Vec<Id>) {
        let (t, never) = (self.t, self.c.rule == Rule::NeverCut);
        let Some(mut e) = self.n[x].m.ex.take_if(|e| e.peer == y && e.stamp.is_some()) else { return };
        if bodies.iter().any(|i| !e.asked.contains(i) || !self.l.at(*i).real) {
            self.n[x].m.ex = Some(e);
            self.ban(x, y);
            return self.exchange_failed(x, y);
        }
        let short = !answers(&e.asked, &bodies);
        for &i in &bodies {
            if !never && self.open(x, i) {
                self.n[x].pool.admit(&self.l, i, t, t, false);
                e.entered.push(i)
            }
        }
        let closed =
            self.l.fees(&e.want.iter().copied().filter(|&i| self.l.live(i) && !self.open(x, i)).collect::<Vec<_>>());
        if !never {
            e.want.retain(|&i| self.open(x, i))
        }
        if short || (!never && 2 * closed > e.fees) {
            self.n[x].m.ex = Some(e);
            self.cool(x, y, 150.0);
            return self.exchange_failed(x, y);
        }
        if e.want.is_empty() || (t >= e.until && !never) {
            return self.finish(x, e, true);
        }
        e.batch = (2 * e.batch).clamp(64, 192);
        e.asked = self.l.fit(&e.want, e.batch);
        e.want.retain(|i| !e.asked.contains(i));
        e.due = t + 2.0;
        self.n[x].peer[y].owed += 1;
        self.send(x, y, Msg::GetBodies(e.asked.clone()));
        self.n[x].m.ex = Some(e);
    }
    pub fn exchange_failed(&mut self, x: Addr, y: Addr) {
        if let Some(e) = self.n[x].m.ex.take_if(|e| e.peer == y) {
            self.finish(x, e, false)
        }
    }
    /// Line 18.
    fn finish(&mut self, x: Addr, e: Exchange, ok: bool) {
        let (t, l) = (self.t, &self.l);
        let n = &mut self.n[x];
        if ok {
            n.peer[e.peer].proved = true;
            n.peer[e.peer].cool = 0.0;
            n.m.got = t
        } else {
            (n.m.now, n.m.failed) = (true, true)
        }
        if self.c.rule == Rule::NeverCut {
            let mut keys = Set::default();
            let s = e.stamp.clone().filter(|s| {
                ok && s.words.iter().all(|&i| l.live(i) && l.at(i).keys.iter().all(|&k| keys.insert(k)))
                    && l.units(&s.words) <= ROOM
            });
            if let Some(s) = s.filter(|s| n.m.list.as_ref().is_none_or(|o| l.fees(&o.words) < l.fees(&s.words))) {
                n.m.list = Some(s);
                n.m.dirty = true
            }
        } else if !ok && l.units(&e.entered) < 48 {
            for &i in &e.entered {
                n.pool.remove(l, i);
            }
        } else if let Some(s) = e.stamp.clone().filter(|s| !e.entered.is_empty() || n.m.loose.iter().any(|&i| s.has(i)))
        {
            n.m.loose.retain(|&i| !s.has(i));
            if n.m.joins.is_empty()
                && !matches!(n.job, Some((_, Job::Join(..))))
                && n.pool.ids().all(|i| s.has(i) || n.m.loose.contains(&i))
            {
                (n.m.own, n.m.fresh, n.m.dirty) = (Some(s), false, true)
            } else {
                n.m.joins.push((s, false))
            }
        }
        self.mark(x, (ok && e.cover).then_some(e.ripe));
        self.miner_work(x);
    }
    /// Line 19: which heads are due for a fetch of the wallet proof, after a round or (late) after 15 s.
    fn mark(&mut self, x: Addr, left: Option<Vec<Id>>) {
        for i in left.unwrap_or_default() {
            if let Some(h) = self.n[x].m.heads.get_mut(&i) {
                h.due = true
            }
        }
        self.mark_uncovered(x, false);
    }
    fn mark_uncovered(&mut self, x: Addr, late: bool) {
        let ripe = self.ripe(x);
        let m = &self.n[x].m;
        let idle =
            late && self.t < m.got + 30.0 && ripe.iter().all(|i| m.heads[i].due || self.t < m.heads[i].ripe + 15.0);
        let all = if idle { vec![] } else { self.scores(x, &ripe, false) };
        let warm: Vec<&Score> = all.iter().filter(|s| self.warm(x, s.peer)).collect();
        let best: Set<Id> =
            warm.iter().max_by_key(|s| s.cover.len()).map_or(Set::default(), |s| s.cover.iter().copied().collect());
        let t = self.t;
        let m = &mut self.n[x].m;
        if !warm.is_empty() {
            m.counted = t
        }
        for i in ripe {
            let h = m.heads.get_mut(&i).unwrap();
            if !best.contains(&i) && (!late || t >= h.ripe + 15.0) {
                h.due = true
            }
        }
        if !late {
            return;
        }
        let stale: Vec<Id> = self.n[x]
            .m
            .heads
            .iter()
            .filter(|(&i, h)| h.vouched.is_none() && t - h.first >= 29.0 && self.open(x, i))
            .map(|h| *h.0)
            .collect();
        let n = &self.n[x];
        let full = n
            .links
            .iter()
            .filter(|&&y| {
                stale.iter().filter(|i| n.m.heads[i].from >> y & 1 == 1).map(|&i| self.l.at(i).u).sum::<u32>() >= 60
            })
            .count();
        if 2 * full <= n.links.len() {
            return;
        }
        let listed: Set<Id> = n.m.offers.values().flat_map(|o| o.0.ids.iter().copied()).collect();
        for i in stale {
            if !listed.contains(&i) {
                self.n[x].m.heads.get_mut(&i).unwrap().due = true
            }
        }
    }
    fn fallback(&mut self, x: Addr) {
        if self.n[x].req.len() >= 4 || self.n[x].m.heads.values().all(|h| !h.due) {
            return;
        }
        let mut due: Vec<Id> =
            self.n[x].m.heads.iter().filter(|(&i, h)| h.due && !self.n[x].req.contains_key(&i)).map(|h| *h.0).collect();
        due.sort_by_key(|&i| (std::cmp::Reverse(self.l.at(i).class()), i));
        for i in due {
            if self.n[x].req.len() >= 4 {
                break;
            }
            if !self.open(x, i) {
                self.n[x].m.heads.get_mut(&i).unwrap().due = false;
                continue;
            }
            if !self.fast(x) && self.c.rule != Rule::Uncapped && self.n[x].pool.ahead(self.l.at(i).class()) >= 2 * ROOM
            {
                break;
            }
            if self.l.at(i).keys.iter().any(|k| self.n[x].reqkey.contains_key(k)) {
                continue;
            }
            let from = self.n[x].m.heads[&i].from;
            let v: Vec<Addr> = self.n[x]
                .links
                .iter()
                .copied()
                .filter(|&y| {
                    from >> y & 1 == 1
                        && self.n[y].role == Role::Relay
                        && self.warm(x, y)
                        && self.n[x].peer[y].open < 2
                        && !self.n[x].peer[y].had.contains(&i)
                })
                .collect();
            if !v.is_empty() {
                let y = v[self.rng.below(v.len())];
                self.request(x, y, i)
            }
        }
    }
    pub fn miner_tick(&mut self, x: Addr, second: bool) {
        let t = self.t;
        if self.roll() {
            if let Some(y) = self.n[x].m.ex.as_ref().filter(|e| t > e.due).map(|e| e.peer) {
                self.cool(x, y, 150.0);
                self.exchange_failed(x, y)
            }
            let m = &self.n[x].m;
            let wait = if !m.offers.values().any(|o| !o.1) {
                13.0
            } else if self.fast(x) {
                2.0
            } else {
                10.0
            };
            if m.ex.is_none() && (m.now || t >= m.round + wait) {
                self.round(x)
            }
            if self.c.rule != Rule::Single {
                if second {
                    self.mark_uncovered(x, true)
                }
                self.fallback(x);
            }
        } else if self.c.rule == Rule::Fetch && t >= self.n[x].m.round + 10.0 {
            let n = &mut self.n[x];
            n.m.round = t;
            for s in n.held.clone() {
                if s.words.iter().filter(|i| n.m.loose.contains(i)).count() >= 16 {
                    n.m.loose.retain(|&i| !s.has(i));
                    n.m.joins.push((s, false))
                }
            }
        }
        self.miner_work(x);
    }
    pub fn miner_block(&mut self, x: Addr, back: &[(Id, f64)]) {
        let (l, h) = (&self.l, self.l.height);
        let n = &mut self.n[x];
        let m = &mut n.m;
        m.heads.retain(|&i, hd| hd.from != 0 && l.live(i));
        let heads = &m.heads;
        m.by.retain(|_, i| heads.contains_key(i));
        let dead = |v: &[Id]| v.iter().any(|&i| !l.live(i));
        if m.ready.as_ref().is_some_and(|r| dead(&r.0)) {
            m.ready = None
        }
        if matches!(&n.job, Some((_, Job::Close(..)))) {
            n.job = None
        }
        (m.now, m.dirty, m.first) = (true, true, true);
        if self.c.rule == Rule::NeverCut {
            if m.list.as_ref().is_some_and(|s| dead(&s.words)) {
                m.list = None
            }
            if m.own.as_ref().is_some_and(|s| dead(&s.words)) {
                m.own = None
            }
            if matches!(&n.job, Some((_, Job::Gather(v, _))) if dead(v)) {
                n.job = None
            }
            return;
        }
        // The stamps of the last three blocks are kept, and are joined again for the bodies of an undone block.
        for (_, s) in m.old.clone().iter().rev() {
            if back.iter().any(|b| s.has(b.0) && !m.covers(b.0)) {
                m.joins.push((s.clone(), false))
            }
        }
        m.old.retain(|o| o.0 + 3 > h);
        if let Some(s) = &m.own {
            m.old.push((h, s.clone()))
        }
        let pool = &n.pool;
        m.loose.retain(|&i| pool.has(i));
    }
    /// The prover: the cut after a block first, then joins, then the template, then wallet proofs.
    fn miner_work(&mut self, x: Addr) {
        let (t, l, rule, fast) = (self.t, &self.l, self.c.rule, self.fast(x));
        let n = &mut self.n[x];
        if n.job.is_some() {
            return;
        }
        let (pool, m) = (&n.pool, &mut n.m);
        m.loose.retain(|&i| pool.has(i));
        if rule == Rule::NeverCut {
            return self.never_cut_work(x);
        }
        if !m.first && !m.joins.is_empty() {
            let (s, mine) = m.joins[0].clone();
            let Some(o) = m.own.clone() else {
                m.joins.remove(0);
                (m.own, m.fresh, m.dirty) = (Some(s), mine, true);
                return self.miner_work(x);
            };
            let keep = o.words.iter().chain(&s.words).copied().filter(|&i| pool.has(i)).collect();
            let lift = if o.anchor != s.anchor { STEP } else { 0.0 };
            return self.prove(
                x,
                0,
                lift + cut(o.words.len() + s.words.len()),
                Job::Join(keep, o.anchor.max(s.anchor)),
            );
        }
        m.first = false;
        if let (true, Some(o)) = (std::mem::take(&mut m.dirty), m.own.clone()) {
            let tpl = pool.template(l, |i| o.has(i));
            if !tpl.is_empty() && m.ready.as_ref().is_none_or(|r| r.0 != tpl) {
                let whole = tpl.len() == o.words.len();
                let cost = if !whole {
                    cut(o.words.len())
                } else if m.fresh {
                    0.0
                } else {
                    STEP
                };
                let keep = tpl.len() == o.words.iter().filter(|&&i| pool.has(i)).count();
                m.closing = Some(o);
                return self.prove(x, 0, cost + WRAP, Job::Close(tpl, 1, keep));
            }
        }
        let every = match rule {
            Rule::Reference => 10.0,
            Rule::Fetch => 20.0,
            _ if fast => 10.0,
            _ if m.loose.len() < 30 => 60.0,
            _ => 20.0,
        };
        if m.loose.is_empty() || (t < m.merged + every && n.skip.is_none()) || !m.joins.is_empty() {
            return;
        }
        let mut v: Vec<Id> = pool.ids().filter(|i| m.loose.contains(i)).collect();
        if n.skip.is_none() {
            m.merged = t
        }
        let a = self.one_anchor(x, &mut v);
        if v.is_empty() {
            return;
        }
        v.truncate(300);
        self.prove(x, v.len(), 0.0, Job::Gather(v, a));
    }
    /// The merger's list is mined whole, with a second proof for wallet proofs that fit beside it.
    fn never_cut_work(&mut self, x: Addr) {
        let (t, l, fast) = (self.t, &self.l, self.fast(x));
        let n = &mut self.n[x];
        let list: Vec<Id> = n.m.list.as_ref().map_or(vec![], |s| s.words.clone());
        let keys: Set<u32> = list.iter().flat_map(|&i| l.at(i).keys.iter().copied()).collect();
        let clash = |i: Id| l.at(i).keys.iter().any(|k| keys.contains(k));
        if n.m
            .own
            .as_ref()
            .is_some_and(|o| o.words.iter().any(|&i| clash(i)) || l.units(&o.words) + l.units(&list) > ROOM)
        {
            n.m.own = None
        }
        if std::mem::take(&mut n.m.dirty) {
            let own = n.m.own.as_ref().map_or(vec![], |s| s.words.clone());
            let (a, b) = (!list.is_empty(), !own.is_empty());
            let tpl = [list, own].concat();
            if (a || b) && n.m.ready.as_ref().is_none_or(|r| r.0 != tpl) {
                return self.prove(
                    x,
                    0,
                    if a { STEP + WRAP } else { 0.0 } + if b { WRAP } else { 0.0 },
                    Job::Close(tpl, a as u32 + b as u32, false),
                );
            }
            return;
        }
        let own = n.m.own.as_ref().map_or(vec![], |s| s.words.clone());
        let taken: Set<u32> = own.iter().flat_map(|&i| l.at(i).keys.iter().copied()).collect();
        let room = ROOM - l.units(&list) - l.units(&own);
        let mut v: Vec<Id> = n
            .pool
            .ids()
            .filter(|&i| !clash(i) && l.at(i).u <= room && !l.at(i).keys.iter().any(|k| taken.contains(k)))
            .collect();
        if v.is_empty()
            || (n.skip.is_none()
                && t < n.m.merged
                    + if fast {
                        10.0
                    } else if v.len() < 30 {
                        60.0
                    } else {
                        20.0
                    })
        {
            return;
        }
        if n.skip.is_none() {
            n.m.merged = t
        }
        let a = self.one_anchor(x, &mut v);
        if v.is_empty() {
            return;
        }
        v = self.l.fit(&v, room);
        // The new batch is joined to the last, with nothing dropped.
        let old = self.n[x].m.own.as_ref().map_or(a, |s| s.anchor);
        let join = if own.is_empty() { 0.0 } else { cut(own.len() + v.len()) } + if old != a { STEP } else { 0.0 };
        self.prove(x, v.len(), join, Job::Gather([own, v].concat(), a.max(old)))
    }
    pub fn miner_done(&mut self, x: Addr, j: Job) {
        let (pool, m) = {
            let n = &mut self.n[x];
            (&n.pool, &mut n.m)
        };
        match j {
            Job::Gather(v, a) if self.c.rule == Rule::NeverCut => (m.own, m.dirty) = (Some(Stamp::new(v, a)), true),
            Job::Gather(v, a) => {
                for i in &v {
                    m.loose.remove(i);
                }
                m.joins.push((Stamp::new(v, a), true))
            }
            Job::Join(v, a) => {
                m.joins.remove(0);
                (m.own, m.fresh, m.dirty) = (Some(Stamp::new(v, a)), true, true)
            }
            Job::Close(v, k, keep) => {
                let cut = Stamp::new(v.clone(), m.own.as_ref().map_or(0, |o| o.anchor));
                if keep
                    && Rc::ptr_eq(m.own.as_ref().unwrap(), m.closing.as_ref().unwrap())
                    && m.own.as_ref().unwrap().words.iter().all(|&w| cut.has(w) || !pool.has(w))
                {
                    (m.own, m.fresh) = (Some(cut), true)
                }
                m.ready = Some((v, k));
            }
        }
        // Bodies that came back during a join which dropped them leave again.
        let n = &self.n[x];
        let fetched = |i: Id| n.m.ex.as_ref().is_some_and(|e| e.stamp.as_ref().is_some_and(|s| s.has(i)));
        let bare: Vec<Id> =
            n.pool.ids().filter(|&i| !n.m.covers(i) && !n.m.loose.contains(&i) && !fetched(i)).collect();
        for i in bare {
            self.n[x].pool.remove(&self.l, i);
        }
        self.miner_work(x);
    }
}
