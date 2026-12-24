//! The tree of blocks, notes, transactions, signatures and rules C2 to C4 of A.4.
use std::collections::HashMap;

pub type Height = i64;
pub type TxId = usize;
pub type NoteId = usize;
pub type Account = usize;
pub type Debt = usize;

pub const OFFSET: [Height; 3] = [32, 1216, 8192];
pub const FINALITY: Height = 128;
pub const NEVER: Height = Height::MAX / 2;

/// A block is named by the fork that made it and its height.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub fork: usize,
    pub height: Height,
}

/// A run of blocks above height `base`, on top of the parent's chain.
#[derive(Clone)]
pub struct Fork {
    pub parent: usize,
    pub base: Height,
    pub tip: Height,
    pub mined: Vec<(Height, TxId)>,
}

#[derive(Clone)]
pub struct Note {
    pub owner: Account,
    pub value: i64,
    pub maker: TxId,
    pub transparent: bool,
}

#[derive(Clone, Default)]
pub struct Tx {
    pub h: Height,
    pub branch: u8,
    pub inputs: Vec<NoteId>,
    pub outputs: Vec<NoteId>,
    /// The debt that it pays, and whether by a transparent output.
    pub pays: Option<(Debt, bool)>,
    /// A payment from outside, which its payer can mine at any height.
    pub incoming: bool,
}
impl Tx {
    pub fn x(&self) -> Height {
        self.h + 64
    }
}

#[derive(Clone)]
pub struct Policy {
    pub t: usize,
    pub n: usize,
    pub kmax: usize,
    pub leaked: Option<usize>,
}

/// One member's signature on a transaction, a class and a pinned block.
#[derive(Clone, Copy, PartialEq)]
pub struct Signature {
    pub account: Account,
    pub seat: usize,
    pub class: usize,
    pub pin: Block,
}

/// What a chain holds up to some block.
#[derive(Clone, Default)]
pub struct State {
    pub mined: HashMap<TxId, Height>,
    pub spent: HashMap<NoteId, (Height, TxId)>,
}

#[derive(Clone)]
pub struct Ledger {
    pub forks: Vec<Fork>,
    pub notes: Vec<Note>,
    pub txs: Vec<Tx>,
    pub sigs: Vec<Vec<Signature>>,
    pub policies: Vec<Policy>,
    /// First height of the second branch of the consensus rules.
    pub upgrade: Height,
}

impl Ledger {
    pub fn new(tip: Height, policies: Vec<Policy>) -> Ledger {
        let root = Fork { parent: 0, base: -1, tip, mined: vec![] };
        Ledger { forks: vec![root], notes: vec![], txs: vec![], sigs: vec![], policies, upgrade: NEVER }
    }
    pub fn tip(&self, fork: usize) -> Block {
        Block { fork, height: self.forks[fork].tip }
    }
    /// The block at height y on the chain of a fork, if the chain is that long.
    pub fn block(&self, mut fork: usize, y: Height) -> Option<Block> {
        if y < 0 || y > self.forks[fork].tip {
            return None;
        }
        while y <= self.forks[fork].base {
            fork = self.forks[fork].parent;
        }
        Some(Block { fork, height: y })
    }
    /// Whether block b lies on the chain that ends at `end`.
    pub fn holds(&self, end: Block, b: Block) -> bool {
        b.height <= end.height && self.block(end.fork, b.height) == Some(b)
    }
    /// The transactions on the chain that ends at `end`.
    pub fn history(&self, end: Block) -> Vec<(Height, TxId)> {
        let (mut out, mut fork, mut top) = (vec![], end.fork, end.height);
        loop {
            let f = &self.forks[fork];
            out.extend(f.mined.iter().filter(|m| m.0 <= top));
            if f.base < 0 {
                return out;
            }
            top = top.min(f.base);
            fork = f.parent;
        }
    }
    pub fn state(&self, end: Block) -> State {
        let mut s = State::default();
        for (y, id) in self.history(end) {
            s.mined.insert(id, y);
            for n in &self.txs[id].inputs {
                s.spent.insert(*n, (y, id));
            }
        }
        s
    }
    pub fn branch(&self, y: Height) -> u8 {
        (y >= self.upgrade) as u8
    }
    /// The last height at which a transaction can be mined.
    pub fn last(&self, branch: u8, x: Height) -> Height {
        if branch == 0 { x.min(self.upgrade - 1) } else { x }
    }
    pub fn first(&self, tx: &Tx) -> Height {
        if tx.branch == 1 && tx.h < self.upgrade { NEVER } else { tx.h + 11 }
    }
    pub fn add_tx(&mut self, mut tx: Tx, outs: &[(Account, i64, bool)]) -> TxId {
        let id = self.txs.len();
        for &(owner, value, transparent) in outs {
            tx.outputs.push(self.notes.len());
            self.notes.push(Note { owner, value, maker: id, transparent });
        }
        self.txs.push(tx);
        self.sigs.push(vec![]);
        id
    }
    pub fn accounts(&self, id: TxId) -> Vec<Account> {
        let mut a: Vec<Account> = self.txs[id].inputs.iter().map(|n| self.notes[*n].owner).collect();
        a.sort();
        a.dedup();
        a
    }
    /// Every account of the transaction has a quorum on one class whose pinned block is on the chain.
    pub fn signed(&self, id: TxId, end: Block) -> bool {
        let on_chain: Vec<&Signature> = self.sigs[id].iter().filter(|s| self.holds(end, s.pin)).collect();
        (0..3).any(|k| {
            self.accounts(id).iter().all(|&a| {
                let p = &self.policies[a];
                let honest = |seat: usize| on_chain.iter().any(|s| s.account == a && s.seat == seat && s.class == k);
                (0..p.n).filter(|&seat| p.leaked == Some(seat) || honest(seat)).count() >= p.t
            })
        })
    }
    /// Rules C2 to C4 for the block after `parent`, whose state is `s`.
    pub fn valid(&self, id: TxId, parent: Block, s: &State) -> bool {
        let (tx, t) = (&self.txs[id], parent.height + 1);
        if s.mined.contains_key(&id) {
            return false;
        }
        let held = |n: &NoteId| {
            let limit = if self.notes[*n].transparent { parent.height } else { tx.h };
            s.mined.get(&self.notes[*n].maker).is_some_and(|y| *y <= limit) && !s.spent.contains_key(n)
        };
        tx.incoming
            || self.first(tx) <= t
                && t <= self.last(tx.branch, tx.x())
                && tx.inputs.iter().all(held)
                && self.signed(id, parent)
    }
    /// Add one block that holds those of `want` that are valid and do not conflict.
    pub fn mine(&mut self, fork: usize, want: &[TxId]) {
        let parent = self.tip(fork);
        if !want.is_empty() {
            let mut s = self.state(parent);
            for &id in want {
                if self.valid(id, parent, &s) {
                    for n in &self.txs[id].inputs {
                        s.spent.insert(*n, (parent.height + 1, id));
                    }
                    self.forks[fork].mined.push((parent.height + 1, id));
                    s.mined.insert(id, NEVER);
                }
            }
        }
        self.forks[fork].tip += 1;
    }
    pub fn fork_at(&mut self, b: Block) -> usize {
        self.forks.push(Fork { parent: b.fork, base: b.height, tip: b.height, mined: vec![] });
        self.forks.len() - 1
    }
}

/// The attacker's search for a chain that runs all of some transactions.
pub struct Search<'a> {
    pub ledger: &'a Ledger,
    /// If false, every transaction ever built counts as signed on any pinned block.
    pub need_signatures: bool,
}

impl Search<'_> {
    /// The least height at which a chain that extends `end` holds the transaction. `plan` collects what must be added.
    fn earliest(&self, id: TxId, end: Block, s: &State, plan: &mut Vec<TxId>) -> Option<Height> {
        let (l, tx) = (self.ledger, &self.ledger.txs[id]);
        if let Some(y) = s.mined.get(&id) {
            return Some(*y);
        }
        if !plan.contains(&id) {
            plan.push(id);
        }
        if tx.incoming {
            return Some(end.height + 1);
        }
        if self.need_signatures && !l.signed(id, end) {
            return None;
        }
        let mut t = l.first(tx).max(end.height + 1);
        for n in &tx.inputs {
            if s.spent.contains_key(n) {
                return None;
            }
            let made = self.earliest(l.notes[*n].maker, end, s, plan)?;
            if l.notes[*n].transparent {
                t = t.max(made + 1);
            } else if made > tx.h {
                return None;
            }
        }
        (t <= l.last(tx.branch, tx.x())).then_some(t)
    }
    fn runs_after(&self, want: &[TxId], end: Block) -> bool {
        let (s, mut plan) = (self.ledger.state(end), vec![]);
        if !want.iter().all(|id| self.earliest(*id, end, &s, &mut plan).is_some()) {
            return false;
        }
        let mut used: Vec<NoteId> = plan.iter().flat_map(|id| self.ledger.txs[*id].inputs.clone()).collect();
        let n = used.len();
        used.sort();
        used.dedup();
        used.len() == n
    }
    /// Is there a chain that follows one of `forks` to some height, holds every block of `keep`, and then runs all of `want`?
    /// The answer can change only at the heights tried: the least allowed, pinned blocks, and around mined transactions.
    pub fn runs(&self, want: &[TxId], forks: &[usize], keep: &[Block]) -> bool {
        let l = self.ledger;
        let share = |a: TxId, b: TxId| l.txs[a].inputs.iter().any(|n| l.txs[b].inputs.contains(n));
        if want.len() == 2 && share(want[0], want[1]) {
            return false;
        }
        let lo = keep.iter().map(|b| b.height).max().unwrap_or(0);
        let mut tried: Vec<Block> = vec![];
        for &f in forks {
            let tip = l.tip(f);
            if !keep.iter().all(|b| l.holds(tip, *b)) {
                continue;
            }
            let mut ys = vec![lo, tip.height];
            ys.extend(l.history(tip).iter().flat_map(|m| [m.0 - 1, m.0]));
            if self.need_signatures {
                ys.extend(l.sigs.iter().flatten().map(|s| s.pin.height));
            }
            ys.retain(|y| (lo..=tip.height).contains(y));
            ys.sort();
            ys.dedup();
            for y in ys {
                let end = l.block(f, y).unwrap();
                if !tried.contains(&end) {
                    tried.push(end);
                    if self.runs_after(want, end) {
                        return true;
                    }
                }
            }
        }
        false
    }
}
