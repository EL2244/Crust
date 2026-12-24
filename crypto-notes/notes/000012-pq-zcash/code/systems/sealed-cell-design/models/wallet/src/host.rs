//! A host under rules W1 to W3, Build and Release of A.7, for transactions with one mask.
use crate::chain::*;

pub type Id = usize;

/// Clauses by name, so that a run can switch some off.
pub const CLAUSES: [&str; 24] = [
    "w1.meet", "w1.dead", "w1.transparent", "lock", "lock.spent", "txid.own", "txid.other", "w2.expiry", "w2.pin.chain",
    "w2.pin.depth", "w2.free", "w2.entry", "w2.cancel", "w2.sent", "w2.shared", "w2.read", "w2.mined", "w2.live",
    "w2.show", "w2.show.log", "pays.transparent", "wire.x", "w3.final", "release.sent",
];

#[derive(Clone, Copy, Default)]
pub struct Rules(pub &'static [&'static str]);
impl Rules {
    pub fn on(&self, clause: &str) -> bool {
        debug_assert!(CLAUSES.contains(&clause));
        !self.0.contains(&clause)
    }
}

#[derive(Clone)]
pub struct Entry {
    pub id: Id,
    pub tx: TxId,
    pub x: Height,
    pub pays: bool,
    pub sent: bool,
    /// What the user reads: the debt that the request was about.
    pub label: Debt,
    pub written: Height,
}

/// A transaction laid out for approval, with its class and pinned block.
#[derive(Clone, Copy, PartialEq)]
pub struct Plan {
    pub tx: TxId,
    pub class: usize,
    pub pin: Block,
}

#[derive(Clone)]
pub struct Request {
    pub debt: Debt,
    pub value: i64,
    pub cancel: bool,
    pub to_transparent: bool,
    pub from: Vec<Account>,
    pub list_transparent: bool,
    pub ahead: Height,
    pub redo: Option<Id>,
    pub attended: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Refusal {
    Funds,
    Branch,
    Class,
    Form,
    NoEntry,
    Sent,
    Unread,
    Mined,
    /// The named entry of this transaction is live and not met.
    Live(TxId),
    Shown,
}

#[derive(Clone)]
pub struct Host {
    pub seats: Vec<(Account, usize)>,
    pub view: Block,
    pub read_from: Height,
    pub log: Vec<Entry>,
    pub sessions: Vec<(Id, Plan)>,
    pub rules: Rules,
}

const MAX_INPUTS: usize = 8;

pub fn fee(inputs: usize) -> i64 {
    2 * inputs.div_ceil(2).max(1) as i64 + 3
}

pub fn meet(l: &Ledger, a: TxId, b: TxId) -> bool {
    l.txs[a].inputs.iter().any(|n| l.txs[b].inputs.contains(n))
}

impl Host {
    pub fn h0(&self) -> Height {
        (self.view.height - 10) / 8 * 8
    }
    fn last(&self, l: &Ledger, e: &Entry) -> Height {
        l.last(l.txs[e.tx].branch, e.x)
    }
    fn spent_by(l: &Ledger, s: &State, e: &Entry, y: Height) -> bool {
        l.txs[e.tx].inputs.iter().any(|n| s.spent.get(n).is_some_and(|p| p.0 <= y))
    }
    fn live(&self, l: &Ledger, s: &State, e: &Entry, pin: Height) -> bool {
        let q = pin.max(self.view.height - FINALITY);
        self.last(l, e) > q && !Host::spent_by(l, s, e, q)
    }
    pub fn free(&self, l: &Ledger, s: &State, n: NoteId, id: Option<Id>) -> bool {
        let limit = if l.notes[n].transparent { self.view.height } else { self.h0() };
        let locks = |e: &Entry| {
            Some(e.id) != id
                && self.last(l, e) >= self.view.height
                && !(self.rules.on("lock.spent") && Host::spent_by(l, s, e, NEVER))
                && l.txs[e.tx].inputs.contains(&n)
        };
        s.mined.get(&l.notes[n].maker).is_some_and(|y| *y <= limit)
            && !s.spent.contains_key(&n)
            && !(self.rules.on("lock") && self.log.iter().any(locks))
    }
    /// The id that a user who reads the labels picks for a debt: the oldest.
    pub fn id_of(&self, debt: Debt) -> Option<Id> {
        self.log.iter().find(|e| e.label == debt).map(|e| e.id)
    }
    /// Whether the history shows the debt as paid.
    pub fn paid(&self, l: &Ledger, debt: Debt) -> bool {
        l.history(self.view).iter().any(|m| m.0 >= self.read_from && l.txs[m.1].pays.is_some_and(|p| p.0 == debt))
    }

    /// Build, with rule W1. The reserve is waived only if nothing that fits can cover it.
    pub fn build(&self, l: &mut Ledger, r: &Request) -> Result<Plan, Refusal> {
        let (t, h) = (self.view.height, self.h0() + r.ahead / 8 * 8);
        if l.branch(h) != l.branch(h + 30) {
            return Err(Refusal::Branch);
        }
        let class = (0..3).find(|k| h - OFFSET[*k] <= t - 10).ok_or(Refusal::Class)?;
        if r.from.iter().any(|a| class > l.policies[*a].kmax) || class > 0 && r.list_transparent {
            return Err(Refusal::Class);
        }
        let s = l.state(self.view);
        let listed = r.list_transparent || !self.rules.on("w1.transparent");
        let mut free: Vec<NoteId> = (0..l.notes.len())
            .filter(|n| r.from.contains(&l.notes[*n].owner) && (listed || !l.notes[*n].transparent) && self.free(l, &s, *n, r.redo))
            .collect();
        free.sort_by_key(|n| (s.mined[&l.notes[*n].maker], *n));
        let mut taken: Vec<NoteId> = free.iter().copied().filter(|n| l.notes[*n].transparent && r.list_transparent).take(2).collect();
        for e in self.log.iter().filter(|e| Some(e.id) == r.redo && self.rules.on("w1.meet")) {
            let inputs = &l.txs[e.tx].inputs;
            let live = self.live(l, &s, e, h - OFFSET[class]);
            if !taken.iter().any(|n| inputs.contains(n)) && (live || self.rules.on("w1.dead") && taken.len() < MAX_INPUTS - 1) {
                taken.extend(free.iter().find(|n| inputs.contains(n)));
            }
        }
        free.retain(|n| !taken.contains(n) && !l.notes[*n].transparent);
        let value = if r.cancel { 0 } else { r.value };
        let more = [4, 1].iter().find_map(|f| fewest(l, &taken, &free, |k| value + f * fee(k))).ok_or(Refusal::Funds)?;
        taken.extend(more);
        let change = taken.iter().map(|n| l.notes[*n].value).sum::<i64>() - value - fee(taken.len());
        let home = l.notes[taken[0]].owner;
        let pays = (!r.cancel).then_some((r.debt, r.to_transparent));
        let tx = l.add_tx(Tx { h, branch: l.branch(h), inputs: taken, pays, ..Default::default() }, &[(home, change, false)]);
        Ok(Plan { tx, class, pin: l.block(self.view.fork, h - OFFSET[class]).unwrap() })
    }

    /// Rule W2. Returns the id under which the entry is written and the paying tries that it names.
    pub fn approve(&mut self, l: &Ledger, p: Plan, r: &Request, new: Id) -> Result<(Id, Vec<TxId>), Refusal> {
        let (on, t, tx, s) = (|c| self.rules.on(c), self.view.height, &l.txs[p.tx], l.state(self.view));
        let logged = self.log.iter().find(|e| e.tx == p.tx).map(|e| e.id);
        let redo = match (logged, r.redo) {
            (Some(a), Some(b)) if a != b && on("txid.other") => return Err(Refusal::Form),
            (Some(a), _) if on("txid.own") => Some(a),
            _ => r.redo,
        };
        let named: Vec<&Entry> = self.log.iter().filter(|e| Some(e.id) == redo).collect();
        if on("w2.expiry") && l.last(tx.branch, tx.x()) <= t
            || on("w2.pin.chain") && !l.holds(self.view, p.pin)
            || on("w2.pin.depth") && p.pin.height > t - 10
            || on("w2.free") && !tx.inputs.iter().all(|n| self.free(l, &s, *n, redo))
        {
            let mined = named.iter().any(|e| e.pays && s.mined.contains_key(&e.tx));
            return Err(if mined && on("w2.mined") { Refusal::Mined } else { Refusal::Form });
        }
        if on("w2.entry") && redo.is_some() && named.is_empty()
            || on("w2.cancel") && tx.pays.is_none() && !named.iter().any(|e| meet(l, e.tx, p.tx))
        {
            return Err(Refusal::NoEntry);
        }
        let sent = |e: &Entry| {
            let shared = l.accounts(e.tx).iter().any(|a| l.policies[*a].n > 1);
            e.sent || on("w2.shared") && shared && t >= l.txs[e.tx].h + 10
        };
        let blocks = |e: &&Entry| e.tx != p.tx && sent(e) && meet(l, e.tx, p.tx) && !Host::spent_by(l, &s, e, NEVER);
        if on("w2.sent") && self.log.iter().filter(blocks).any(|e| self.last(l, e) >= t.max(tx.h + 10)) {
            return Err(Refusal::Sent);
        }
        let pays = tx.pays.is_some_and(|p| !p.1 || on("pays.transparent"));
        for e in named.iter().filter(|e| pays && e.pays) {
            if on("w2.read") && self.read_from > l.txs[e.tx].h {
                return Err(Refusal::Unread);
            }
            if on("w2.mined") && s.mined.get(&e.tx).is_some_and(|y| *y >= self.read_from) {
                return Err(Refusal::Mined);
            }
            if on("w2.live") && e.tx != p.tx && self.live(l, &s, e, p.pin.height) && !meet(l, e.tx, p.tx) {
                return Err(Refusal::Live(e.tx));
            }
            let on_chain = l.txs[e.tx].inputs.iter().filter_map(|n| s.spent.get(n)).map(|p| p.1);
            let waiting = self.log.iter().filter(|o| on("w2.show.log") && self.last(l, o) >= t && meet(l, o.tx, e.tx)).map(|o| o.tx);
            let mut shown = on_chain.chain(waiting).filter(|o| !named.iter().any(|n| n.tx == *o));
            // A user passes over a spender only if it pays someone else.
            if on("w2.show") && shown.any(|o| !r.attended || l.txs[o].pays.is_some_and(|p| p.0 == r.debt)) {
                return Err(Refusal::Shown);
            }
        }
        let tries = named.iter().filter(|e| l.txs[e.tx].pays.is_some() && e.tx != p.tx).map(|e| e.tx).collect();
        let (id, sent) = (redo.unwrap_or(new), self.log.iter().any(|e| e.tx == p.tx && e.sent));
        let x = if on("wire.x") { tx.x() } else { l.last(tx.branch, tx.x()) };
        self.sessions.retain(|o| o.0 != id);
        self.sessions.push((id, p));
        self.log.retain(|e| (e.id, e.tx) != (id, p.tx));
        self.log.push(Entry { id, tx: p.tx, x, pays, sent, label: r.debt, written: t });
        Ok((id, tries))
    }

    /// Release. None while it is too early, and Some(false) if the session is dropped.
    pub fn release(&mut self, l: &Ledger, p: Plan) -> Option<bool> {
        let (t, s) = (self.view.height, l.state(self.view));
        if t < l.txs[p.tx].h + 10 {
            return None;
        }
        let rival = |e: &Entry| e.tx != p.tx && e.sent && meet(l, e.tx, p.tx) && self.last(l, e) >= t && !Host::spent_by(l, &s, e, NEVER);
        let ok = l.valid(p.tx, self.view, &s)
            && l.last(l.txs[p.tx].branch, l.txs[p.tx].x()) >= t + 4
            && !(self.rules.on("release.sent") && self.log.iter().any(rival));
        self.sessions.retain(|o| o.1 != p);
        self.log.iter_mut().filter(|e| ok && e.tx == p.tx).for_each(|e| e.sent = true);
        Some(ok)
    }

    /// Rule W3 on a mempool. `new` numbers the ids that it makes.
    pub fn read_mempool(&mut self, l: &Ledger, pool: &[TxId], new: &mut Id) {
        for &tx in pool.iter().filter(|tx| l.accounts(**tx).iter().any(|a| self.seats.iter().any(|s| s.0 == *a))) {
            if !self.log.iter().any(|e| e.tx == tx) {
                *new += 1;
                let label = l.txs[tx].pays.map_or(usize::MAX, |p| p.0);
                self.log.push(Entry { id: *new, tx, x: l.txs[tx].x(), pays: true, sent: true, label, written: self.view.height });
            }
            self.log.iter_mut().filter(|e| e.tx == tx).for_each(|e| e.sent = true);
        }
    }
    /// Ids leave the log once all their entries are final.
    pub fn upkeep(&mut self, l: &Ledger) {
        let depth = if self.rules.on("w3.final") { FINALITY } else { 0 };
        let keep: Vec<Id> = self.log.iter().filter(|e| self.last(l, e) > self.view.height - depth).map(|e| e.id).collect();
        self.log.retain(|e| keep.contains(&e.id));
    }
}

/// The fewest of `free` that bring `taken` to the need, ties broken by position.
fn fewest(l: &Ledger, taken: &[NoteId], free: &[NoteId], need: impl Fn(usize) -> i64) -> Option<Vec<NoteId>> {
    let value = |n: &NoteId| l.notes[*n].value;
    let have: i64 = taken.iter().map(value).sum();
    let best = |from: &[NoteId], k: usize| {
        let mut v: Vec<i64> = from.iter().map(value).collect();
        v.sort_by_key(|x| -x);
        (v.len() >= k).then(|| v[..k].iter().sum::<i64>())
    };
    let least = taken.is_empty() as usize;
    let k = (least..=MAX_INPUTS.checked_sub(taken.len())?).find(|k| best(free, *k).is_some_and(|b| have + b >= need(taken.len() + k)))?;
    let (mut out, mut sum) = (vec![], have);
    for (i, n) in free.iter().enumerate() {
        let left = k - out.len();
        if left > 0 && best(&free[i + 1..], left - 1).is_some_and(|b| sum + value(n) + b >= need(taken.len() + k)) {
            out.push(*n);
            sum += value(n);
        }
    }
    Some(out)
}
