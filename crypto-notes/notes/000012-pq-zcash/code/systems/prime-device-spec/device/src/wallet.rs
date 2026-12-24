//! The scanning wallet (rules 9 to 14 of the memo standard), and the host's duties on coins (G6, G7).
use crate::account::{marked_index, Address, Export};
use crate::device::{Branch, Firmware};
use crate::host::*;
use crate::memo::{Opened, LIFE};
use crate::net::{Mined, Net};
use crate::scan::Reader;
use prime_ledger::archive::tachygram_name;
use prime_ledger::check::{active, need, Checked, Refusal};
use prime_ledger::coin::output_id;
use prime_ledger::history::History;
use prime_ledger::notes;
use prime_ledger::params::{epoch, DEEP, E};
use prime_ledger::tx::{auth_root, txid_root, Body, StampPart, Tx};
use prime_ledger::word::{int, Word};
use prime_rows::history::{File as Tree, Gap};
use std::collections::{HashMap, HashSet};

/// Outputs up to this value are small.
pub const SMALL: u64 = 5_000;
pub const MAX_INPUTS: usize = 50;
/// The cap in fee units, without and with a coin.
pub const CAP: [u64; 2] = [62, 68];

#[derive(Clone)]
pub struct Held {
    pub account: usize,
    pub owned: Owned,
    pub height: u32,
    pub position: usize,
    pub text: Vec<u8>,
    /// Rule 9 credits the note once it lies under the anchor.
    pub creditable: bool,
    pub spent: Option<u32>,
    /// The leaf that shows the commitment present, and those that show the nullifiers absent.
    pub evidence: Vec<Gap>,
}

/// A payment that was sent.
#[derive(Clone)]
pub struct Sent {
    pub plan: Plan,
    pub version: Tx,
}

/// The wallet's file, a cache of what seed and chain give.
#[derive(Clone, Default)]
pub struct File {
    /// The last block read, and the one 99 below it.
    marks: Vec<(u32, Word)>,
    /// The next block to read, and the anchors up to it.
    next: u32,
    anchors: Option<History>,
    /// The oldest epoch that is not sorted yet with its first anchor, its last anchor, and the tachygrams since.
    entry: (u64, Word),
    last_anchor: Word,
    words: Vec<(u32, Word)>,
    pub notes: Vec<Held>,
    pub history: Vec<(u32, Opened)>,
    pub locks: HashMap<Word, u32>,
    pub sent: Vec<Sent>,
}

impl File {
    /// Drops what was read, and starts at the first block of epoch `e`. Later headers confirm its first anchor.
    fn forget(&mut self, net: &Net, e: u64) {
        (self.notes, self.history, self.words) = (vec![], vec![], vec![]);
        (self.next, self.entry) = (e as u32 * E, (e, net.entry(e)));
        self.anchors = Some(History::new(self.next, self.entry.1, DEEP, true));
    }

    /// Undoes the blocks from `from` on.
    fn rewind(&mut self, from: u32) {
        while self.next > from && !self.marks.is_empty() && self.next > self.entry.0 as u32 * E {
            self.anchors.as_mut().unwrap().pop();
            self.next -= 1;
        }
        self.notes.retain(|n| n.height < from);
        self.history.retain(|n| n.0 < from);
        self.words.retain(|w| w.0 < from);
        for n in &mut self.notes {
            n.spent = n.spent.filter(|h| *h < from);
        }
    }

    /// Reads a block's tachygrams, grouped by proof, and tests the header's anchor.
    fn follow(&mut self, net: &Net, height: u32) -> Checked<()> {
        let (block, anchors) = (&net.blocks[height as usize], self.anchors.as_mut().unwrap());
        if let Some(h) = height.checked_sub(net.hold(height)).filter(|h| epoch(*h) >= self.entry.0) {
            need("10.anchor", anchors.after(h) == block.header.anchor)?;
            if (h + 1) % E == 0 {
                self.last_anchor = block.header.anchor;
            }
        }
        let words = |t: &Mined| t.tx.body().into_iter().flat_map(Body::tachygrams).collect::<Vec<_>>();
        let covered = |t: &Mined, s: &StampPart| {
            let guests = block.txs.iter().filter(|g| s.guests.contains(&g.txid));
            tachygram_name(guests.chain([t]).flat_map(words).collect())
        };
        let all: Vec<Word> = block.txs.iter().flat_map(words).collect();
        self.words.extend(all.iter().map(|w| (height, *w)));
        anchors.push(block.txs.iter().filter_map(|t| Some(covered(t, t.tx.stamp()?))).collect(), all);
        self.next = height + 1;
        Ok(())
    }

    /// The epoch of an anchor used at `height`. It is that block's or the one before (C3), and the wallet has computed
    /// all anchors of the former.
    fn anchor_epoch(&mut self, height: u32, anchor: &Word) -> u64 {
        self.anchors.as_mut().unwrap().anchor(anchor).unwrap_or(epoch(height).saturating_sub(1))
    }
}

pub struct Wallet {
    pub network: u32,
    pub branches: Vec<Branch>,
    pub exports: Vec<Export>,
    readers: Vec<Reader>,
    pub birthday: u32,
    pub file: File,
    pub random: Random,
}

impl Wallet {
    /// A new or restored wallet.
    pub fn new(firmware: &Firmware, exports: Vec<Export>, birthday: u32, seed: u64) -> Wallet {
        let versions: Vec<_> = firmware.branches.iter().map(|b| b.memo).collect();
        Wallet {
            network: firmware.network,
            branches: firmware.branches.clone(),
            readers: exports.iter().map(|e| Reader::new(e.account, &versions)).collect(),
            exports,
            birthday,
            file: File::default(),
            random: Random::new(seed),
        }
    }

    fn branch(&self, id: u32) -> Checked<&Branch> {
        self.branches.iter().find(|b| b.id == id).ok_or(Refusal("10.branch"))
    }

    /// Rule 2 and M6: a new address, with its index.
    pub fn issue(&mut self, account: usize, branch: u32) -> ([u8; 16], Address) {
        let j = self.random.nonce();
        (j, self.exports[account].account.address(self.branch(branch).unwrap().memo.keys, &j))
    }

    /// Rule 10. A failed check leaves the file as it was.
    pub fn sync(&mut self, net: &Net) -> Checked<()> {
        let before = self.file.clone();
        self.catch_up(net).inspect_err(|_| self.file = before)
    }

    fn catch_up(&mut self, net: &Net) -> Checked<()> {
        let stands = |m: &&(u32, Word)| net.blocks.get(m.0 as usize).is_some_and(|b| b.header.id() == m.1);
        let mut from = self.birthday.saturating_sub(DEEP);
        match self.file.marks.iter().find(stands) {
            Some(mark) => from = mark.0 + 1,
            None => self.file.forget(net, epoch(from)),
        }
        self.file.rewind(from);
        for height in self.file.next..=net.tip() {
            let block = &net.blocks[height as usize];
            self.file.follow(net, height)?;
            if height < from {
                continue;
            }
            let txs: Vec<Tx> = block.txs.iter().map(|t| t.tx.clone()).collect();
            let txids: Vec<Word> = txs.iter().map(Tx::txid).collect();
            need("10.txids", txid_root(&txids) == block.header.txid_root)?;
            need("10.auth", auth_root(&txs) == block.header.auth_root)?;
            for (position, t) in txs.iter().enumerate().filter(|(_, t)| t.bundle.is_some()) {
                let covers = |s: &&StampPart| s.guests.contains(&txids[position]);
                let stamp = t.stamp().or_else(|| txs.iter().filter_map(Tx::stamp).find(covers));
                let anchor_epoch = self.file.anchor_epoch(height, &stamp.ok_or(Refusal("malformed"))?.anchor);
                self.read(height, position, &Mined { tx: t.clone(), txid: txids[position], anchor_epoch })?;
            }
            if (height + 1) % E == DEEP && epoch(height) > self.file.entry.0 {
                self.close_epoch(height);
            }
        }
        let mark = |h: u32| (h, net.blocks[h as usize].header.id());
        self.file.marks = vec![mark(net.tip()), mark(net.tip().saturating_sub(DEEP - 1))];
        Ok(())
    }

    /// Rule 11: once the end of an epoch is final, sorts its tachygrams and keeps the leaves that concern own notes.
    fn close_epoch(&mut self, height: u32) {
        let f = &mut self.file;
        let (e, entry) = f.entry;
        let (closed, rest) = f.words.drain(..).partition(|w| epoch(w.0) == e);
        f.words = rest;
        let closed: Vec<(u32, Word)> = closed;
        let tree = Tree::new(closed.into_iter().map(|w| w.1).collect(), entry, e, f.last_anchor);
        for n in f.notes.iter_mut().filter(|n| n.creditable && epoch(n.height) <= e) {
            let nk = self.exports[n.account].account.keys(&n.owned.index).nk;
            if epoch(n.height) == e {
                n.evidence.push(tree.gap(&n.owned.note.cm()));
            }
            n.evidence.push(tree.gap(&notes::nf(&n.owned.note.mk(&nk), e)));
            if n.spent.is_some_and(|h| h + DEEP <= height) {
                n.evidence.clear();
            }
        }
        f.entry = (e + 1, tree.hi());
    }

    /// Rule 9 on one transaction.
    fn read(&mut self, height: u32, position: usize, t: &Mined) -> Checked<()> {
        let version = self.branch(t.tx.branch)?.memo;
        let words: HashSet<Word> = t.tx.body().unwrap().tachygrams().collect();
        let mut spenders = HashSet::new();
        for n in self.file.notes.iter_mut().filter(|n| n.spent.is_none()) {
            let nk = self.exports[n.account].account.keys(&n.owned.index).nk;
            if words.contains(&notes::nf(&n.owned.note.mk(&nk), epoch(height))) {
                n.spent = Some(height);
                spenders.insert(n.account);
            }
        }
        let found: Vec<_> = self.readers.iter().map(|r| r.scan(t, &version)).collect();
        let single = |a: usize| self.exports[a].single();
        for (a, f) in found.iter().enumerate() {
            let ours = f.approved || single(a) && (0..found.len()).any(|b| found[b].approved && single(b));
            let outputs = f.incoming.iter().cloned().chain(f.change.map(|c| (c, vec![])));
            let outputs = outputs.map(|(o, text)| (o, text, o.note.v > SMALL || ours));
            let fee_change = f.fee_change.map(|o| (o, vec![], ours || f.folded > SMALL));
            for (owned, text, creditable) in outputs.chain(fee_change).filter(|x| x.0.note.v > 0) {
                if self.file.notes.iter().all(|n| n.owned.note != owned.note) {
                    self.file.notes.push(Held {
                        account: a,
                        owned,
                        height,
                        position,
                        text,
                        creditable,
                        spent: None,
                        evidence: vec![],
                    });
                }
            }
            if f.approved || spenders.contains(&a) {
                self.file.history.extend(self.readers[a].history(t, &version).into_iter().map(|o| (height, o)));
            }
        }
        Ok(())
    }

    /// The credited notes of an account that are unspent.
    pub fn credited<'a>(&'a self, net: &Net, account: usize) -> impl Iterator<Item = &'a Held> {
        let anchor = net.tip() - net.hold(net.tip());
        let good = move |n: &&Held| n.account == account && n.creditable && n.spent.is_none() && n.height <= anchor;
        self.file.notes.iter().filter(good)
    }

    pub fn balance(&self, net: &Net, account: usize) -> u64 {
        self.credited(net, account).map(|n| n.owned.note.v).sum()
    }

    pub fn uncredited(&self) -> u64 {
        self.file.notes.iter().filter(|n| !n.creditable && n.spent.is_none()).map(|n| n.owned.note.v).sum()
    }

    fn locked(&self, net: &Net, o: &Owned) -> bool {
        self.file.locks.get(&o.note.cm()).is_some_and(|until| net.tip() < *until)
    }

    /// Rule 12, up to the approval. Notes in `order.spends` are specified, and otherwise notes are picked.
    pub fn plan(&mut self, net: &Net, account: usize, mut order: Order) -> Checked<Draft> {
        let branch = self.branch(net.validator.branch().id)?.clone();
        let credited: Vec<&Held> = self.credited(net, account).collect();
        let known = |o: &Owned| self.file.notes.iter().find(|n| n.owned == *o);
        need("13.spent", order.spends.iter().all(|o| known(o).is_none_or(|n| n.spent.is_none())))?;
        need("13.locked", order.spends.iter().all(|o| !self.locked(net, o)))?;
        need("12.coin", order.coins.iter().all(|c| net.validator.coins().unwrap().contains_key(&c.id)))?;
        let anchor = net.tip() - net.hold(net.tip());
        if !order.spends.iter().all(|o| known(o).is_some_and(|n| n.creditable && n.height <= anchor)) {
            order.spends.clear();
        }
        let hold = net.hold(net.tip()) as u64;
        let z = self.random.clone().nonce();
        let lay = |o: &Order| Draft::checked(self.network, &branch, &self.exports[account], o, (net.tip(), hold), z);
        if order.spends.is_empty() && (order.coins.is_empty() || lay(&order).is_err()) {
            let mut pool: Vec<&&Held> =
                credited.iter().filter(|n| n.owned.note.v > SMALL && !self.locked(net, &n.owned)).collect();
            pool.sort_by_key(|n| (std::cmp::Reverse(n.owned.note.v), n.height, n.position));
            for n in pool.into_iter().take(MAX_INPUTS) {
                order.spends.push(n.owned);
                if lay(&order).is_ok() {
                    break;
                }
            }
        }
        need("4.cap", order.units(&branch.memo) <= CAP[!order.coins.is_empty() as usize])?;
        let draft = lay(&order);
        self.random.word();
        draft
    }

    /// Rule 12, after the approval: proves, saves and locks. The signature is not saved.
    pub fn send(&mut self, net: &Net, mut plan: Plan) -> Checked<Tx> {
        let version = plan.prove(net, None)?;
        for y in plan.draft.bundle.iter().flat_map(|b| &b.items).filter(|y| matches!(y.role, Role::Spend { .. })) {
            self.file.locks.insert(y.note.cm(), plan.draft.expiry);
        }
        for g in plan.witness.iter_mut().flat_map(|w| &mut w.groups) {
            g.signatures.clear();
        }
        self.file.sent.push(Sent { plan, version: version.clone() });
        Ok(version)
    }

    /// Rule 14: a plan with no own note or listed coin, signed under throwaway keys.
    pub fn plan_unowned(&mut self, net: &Net, account: usize, order: Order, signer: &Throwaway) -> Checked<Draft> {
        let mut draft = self.plan(net, account, order)?;
        let b = draft.bundle.as_ref().unwrap();
        need("14.unowned", !b.items.iter().any(|y| matches!(y.role, Role::Spend { .. })))?;
        let mut values = b.items.iter().map(|y| y.note.v).chain([b.fee.w - b.fee.feemax]);
        need("14.small", !values.any(|v| (1..=SMALL).contains(&v)))?;
        draft.parties = vec![signer.export.clone()];
        Ok(draft)
    }

    /// A member of a shared account rebuilds a plan from its nonce and expiry, tests the date and locks the inputs.
    pub fn second(&mut self, net: &Net, account: usize, order: &Order, z: [u8; 16], expiry: u32) -> Checked<Plan> {
        need("14.expiry", expiry <= net.tip() + LIFE as u32)?;
        let branch = self.branch(net.validator.branch().id)?;
        let at = (expiry.saturating_sub(LIFE as u32), branch.memo.hold);
        let plan = Draft::checked(self.network, branch, &self.exports[account], order, at, z)?.seal();
        self.file.locks.extend(order.spends.iter().map(|o| (o.note.cm(), expiry)));
        Ok(plan)
    }

    /// Rule 13.
    pub fn retry(&self, net: &Net, sent: usize) -> Retry {
        let s = &self.file.sent[sent];
        if net.find(&s.version.txid()).is_some() {
            Retry::Done
        } else if net.tip() < s.version.expiry {
            Retry::Again(Box::new(s.version.clone()))
        } else {
            Retry::NewPlan
        }
    }
}

#[derive(Debug, PartialEq)]
pub enum Retry {
    Done,
    Again(Box<Tx>),
    NewPlan,
}

/// G6: what a note counts toward a debt.
pub fn note_credit(value: u64) -> u64 {
    value.saturating_sub(if active("G6.net") { UNIT } else { 0 })
}

/// G6: what a coin counts toward a debt.
pub fn coin_credit(value: u64) -> u64 {
    value.saturating_sub(if active("G6.net") { 5 * UNIT } else { 0 })
}

/// G7: the unspent coins that a restore finds under 2^16 owner words, and with an archive of transaction bodies
/// also as marked change.
pub fn restore_coins(export: &Export, net: &Net, archive: bool) -> Vec<CoinIn> {
    let policy = export.policy.as_ref().unwrap();
    let mut owners: HashMap<Word, Word> =
        (0..1 << 16).map(|j| (export.account.owner(policy, &int(j)), int(j))).collect();
    for t in net.blocks.iter().flat_map(|b| &b.txs).filter(|t| archive && !t.tx.outputs.is_empty()) {
        if let Some(first) = t.tx.inputs.first() {
            let j = marked_index(&first.id);
            owners.insert(export.account.owner(policy, &j), j);
        }
    }
    let own = |(id, c): (&Word, &prime_ledger::validator::Coin)| {
        Some(CoinIn::own(export, 0, *id, c.value, *owners.get(&c.owner)?))
    };
    net.validator.coins().unwrap().iter().filter_map(own).collect()
}

/// The coin that output `i` of a mined transaction made for the owner word with index `j`.
pub fn coin_of(export: &Export, t: &Mined, i: usize, j: Word) -> CoinIn {
    CoinIn::own(export, 0, output_id(&t.txid, i), t.tx.outputs[i].value, j)
}
