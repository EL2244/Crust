//! How often a retry pays twice. The attacker holds the first try of a payment, and the retry
//! comes 1 to 120 blocks later.
//!
//! Each of two accounts starts with 3 to 8 notes, of values log-uniform in 20 to 2,000, and the
//! debt is log-uniform in 10 to 1,000 for a quiet wallet and in 100 to 3,000 for a busy one. In
//! each block a note arrives with probability 1/40 (busy: 1/8), and the host makes another
//! payment with probability 1/60 (busy: 1/12), which is mined at once. A refused retry is
//! repeated at every block, and a restore or rollback comes just before the retry. After it is signed, the attacker may replace the last
//! blocks, up to the depth given.
use crate::chain::*;
use crate::host::*;
use crate::rng::Rng;
use crate::world::{fund, sign};

#[derive(Clone, Copy, PartialEq)]
pub enum Case {
    Intact,
    Mined,
    Clone,
    OtherAccount,
    Restored,
    RestoredReads,
    RestoredSlow,
    RolledBack,
    RolledBackMined,
}

pub const DEPTHS: [Height; 4] = [0, 3, 10, 127];

#[derive(Default, Clone, Copy)]
pub struct Outcome {
    pub runs: u32,
    pub twice: [u32; 4],
    pub signed: u32,
    pub waited: i64,
    pub repeats: u32,
}

struct Run {
    l: Ledger,
    g: Rng,
    host: Host,
    ids: Id,
    debts: Debt,
    busy: bool,
}

impl Run {
    fn pay(&mut self, r: &Request) -> Result<TxId, Refusal> {
        self.ids += 1;
        let p = self.host.build(&mut self.l, r)?;
        self.host.approve(&self.l, p, r, self.ids)?;
        sign(&mut self.l, &self.host.seats, p);
        self.host.release(&self.l, p);
        Ok(p.tx)
    }
    fn other(&mut self, base: &Request) -> Request {
        self.debts += 1;
        Request { debt: self.debts, value: self.g.log_range(10, 1000), redo: None, ahead: 0, attended: true, ..base.clone() }
    }
    fn block(&mut self, base: &Request, mut want: Vec<TxId>) {
        if self.g.chance(1, if self.busy { 8 } else { 40 }) {
            want.push(fund(&mut self.l, base.from[0], self.g.log_range(20, 2000), false));
        }
        if self.g.chance(1, if self.busy { 12 } else { 60 }) {
            let r = self.other(base);
            want.extend(self.pay(&r));
        }
        self.l.mine(0, &want);
        self.host.view = self.l.tip(0);
        self.host.upkeep(&self.l);
    }
    /// Repeats a retry until it is signed or ends. Returns it and the blocks waited.
    fn retry(&mut self, base: &Request, r: &Request, pool: &[TxId]) -> Option<(TxId, i64)> {
        let program = (!r.attended).then(|| self.host.id_of(r.debt));
        for waited in 0..300 {
            let s = self.l.state(self.host.view);
            let seen: Vec<TxId> = pool.iter().copied().filter(|t| self.l.valid(*t, self.host.view, &s)).collect();
            self.host.read_mempool(&self.l, &seen, &mut self.ids);
            if r.attended && self.host.paid(&self.l, r.debt) {
                return None;
            }
            let r = Request { redo: program.unwrap_or(self.host.id_of(r.debt)), ..r.clone() };
            match self.pay(&r) {
                Ok(tx) => return Some((tx, waited)),
                Err(Refusal::Mined | Refusal::NoEntry) => return None,
                Err(Refusal::Shown) if !r.attended => return None,
                Err(_) => self.block(base, vec![]),
            }
        }
        None
    }
}

pub fn run(case: Case, busy: bool, rules: Rules, seed: u64, out: &mut Outcome) {
    let mut g = Rng(seed);
    let single = Policy { t: 1, n: 1, kmax: 1, leaked: None };
    let mut l = Ledger::new(20_000, vec![single.clone(), single]);
    let notes: Vec<TxId> = (0..2).flat_map(|a| vec![a; g.range(3, 8) as usize]).collect();
    let notes: Vec<TxId> = notes.into_iter().map(|a| fund(&mut l, a, g.log_range(20, 2000), false)).collect();
    l.mine(0, &notes);
    l.forks[0].tip += g.range(20, 27);
    let host = Host { seats: vec![(0, 0), (1, 0)], view: l.tip(0), read_from: 0, log: vec![], sessions: vec![], rules };
    let ahead = if case == Case::RestoredSlow { 200 } else { 0 };
    let value = if busy { g.log_range(100, 3000) } else { g.log_range(10, 1000) };
    let base = Request { debt: 0, value, cancel: false, to_transparent: false, from: vec![0], list_transparent: false, ahead, redo: None, attended: true };
    let mut w = Run { l, g, host, ids: 0, debts: 0, busy };
    let Ok(first) = w.pay(&base) else { return };
    let mut tries = vec![first];
    let (gap, base) = (w.g.range(1, 120), Request { ahead: 0, ..base });
    let at = w.g.range(0, gap - 1);
    let mut image = None;
    for b in 0..gap {
        let mut want = vec![];
        if case == Case::Mined && b == 0 {
            want.push(first);
        }
        if case == Case::Clone && b == at {
            // A clone with no entry spends one input of the first try on another debt.
            let (n, h) = (w.g.pick(&w.l.txs[first].inputs).unwrap(), w.host.h0());
            let tx = w.l.add_tx(Tx { h, inputs: vec![n], pays: Some((usize::MAX - 1, false)), ..Default::default() }, &[]);
            let pin = w.l.block(0, h - 32).unwrap();
            sign(&mut w.l, &w.host.seats, Plan { tx, class: 0, pin });
            want.push(tx);
        }
        w.block(&base, want);
    }
    if matches!(case, Case::RolledBack | Case::RolledBackMined) {
        image = Some(w.host.clone());
        let Some((second, _)) = w.retry(&base, &base, &[]) else { return };
        tries.push(second);
        for b in 0..w.g.range(1, 120) {
            w.block(&base, if case == Case::RolledBackMined && b == 0 { vec![second] } else { vec![] });
        }
    }
    if let Some(old) = image {
        w.host = Host { view: w.host.view, ..old };
        w.host.upkeep(&w.l);
    }
    if matches!(case, Case::Restored | Case::RestoredReads | Case::RestoredSlow) {
        (w.host.log, w.host.sessions) = (vec![], vec![]);
    }
    let attended = !matches!(case, Case::Mined | Case::RolledBackMined);
    let from = vec![(case == Case::OtherAccount) as usize];
    let pool = if case == Case::RestoredReads { vec![first] } else { vec![] };
    out.runs += 1;
    let Some((last, waited)) = w.retry(&base, &Request { attended, from, ..base.clone() }, &pool) else { return };
    (out.signed, out.waited) = (out.signed + 1, out.waited + waited);
    out.repeats += tries.iter().any(|t| meet(&w.l, *t, last)) as u32;
    let search = Search { ledger: &w.l, need_signatures: true };
    for (i, d) in DEPTHS.iter().enumerate() {
        let keep = w.l.block(0, w.host.view.height - d).unwrap();
        out.twice[i] += tries.iter().any(|t| search.runs(&[*t, last], &[0], &[keep])) as u32;
    }
}
