//! An honest wallet: accounts, plans, and the steps from a plan to a stamp.

use crate::builder::Index;
use crate::chain::{Body, Chain, Coin, StampPart, Tx};
use crate::names::*;
use crate::prover::{Object, Prover};
use crate::steps::{Epoch, Read, Slot, Step, Use, Walk, SLOTS};
use prime_rows::auth::{c0, Acct, Link, Sw};
use prime_rows::base::Rng;
use prime_rows::circuits::Key;

pub struct Account {
    pub policy: Acct,
    keys: Vec<Key>,
}

/// A note with the word beta of its address.
#[derive(Clone, Default)]
pub struct Owned {
    pub note: Note,
    pub beta: Dg,
}

impl Account {
    /// t of n keys must sign.
    pub fn new(t: u64, n: usize, g: &mut Rng) -> Account {
        let keys: Vec<Key> = (0..n).map(|_| Key::new(&g.dg())).collect();
        Account { policy: Acct::new(1, t, keys.iter().map(|k| k.ak).collect(), g), keys }
    }
    /// A fresh address, as a note that lacks value, psi and epoch.
    pub fn address(&self, g: &mut Rng) -> Owned {
        let beta = g.dg();
        Owned { note: Note { ak: hx("ak", &[&self.policy.avk, &beta]), nk: g.dg(), rcm: g.dg(), ..Default::default() }, beta }
    }
    /// The witness of AuthSign at a seat, after the state of "before" if there is one.
    pub fn signature(&self, seat: usize, a: &Approval, before: Option<(&Object, u64, u64)>) -> (Sw, Hd) {
        let avk = self.policy.avk;
        let sig = self.keys[seat].sign(&hx("msg", &[&a.m, &a.top, &avk]));
        let mut w = Sw { m: a.m, c: a.top, sig, ..self.policy.wit(seat) };
        if let Some((o, place, left)) = before {
            (w.on, w.h, w.p1, w.left) = (1, o.header, place + 1, left);
        }
        let state = hx("as", &[&avk, &a.m, &a.top, &[seat as u64 + 1, w.left.wrapping_sub(1), 0, 0]]);
        (w, hd(AUTHS, [0; 3], [Z, Z, eps(ACT), state, hx("on", &[&avk, &a.m])]))
    }
    /// AuthSign once for each seat.
    pub fn sign(&self, prover: &Prover, seats: &[usize], a: &Approval) -> Object {
        let mut last: Option<Object> = None;
        for (i, seat) in seats.iter().enumerate() {
            let before = last.as_ref().map(|o| (o, seats[i - 1] as u64, self.policy.t - i as u64));
            let (w, header) = self.signature(*seat, a, before);
            last = Some(prover.run("sg", &last.iter().collect::<Vec<_>>(), &w, header, false).expect("AuthSign"));
        }
        last.unwrap()
    }
    /// The witness of a walk over all links, after the signer at this seat.
    pub fn walk(&self, a: &Approval, seat: usize) -> Walk {
        Walk { avk: self.policy.avk, m: a.m, top: a.top, seat: seat as u64 + 1, resumed: false, links: a.links.clone() }
    }
}

/// What one account approves: the sighash, and the chain of words from its top down.
#[derive(Clone)]
pub struct Approval {
    pub m: Dg,
    pub top: Dg,
    pub links: Vec<Link>,
}

impl Approval {
    /// Chains the links, whose field "below" is filled in here.
    pub fn new(avk: &Dg, m: Dg, mut links: Vec<Link>) -> Approval {
        let mut c = c0();
        for l in &mut links {
            l.below = c;
            let word = hx(["rk", "fcw"][l.kind as usize], &[&l.x, &hx("ak", &[avk, &l.beta])]);
            c = hx("c", &[&c, &nw(l.kind), &word]);
        }
        links.reverse();
        Approval { m, top: c, links }
    }
}

/// A payment laid out: a slot and a link for each action, the fee, and the transaction without its stamp.
#[derive(Clone)]
pub struct Plan {
    pub slots: Vec<Slot>,
    pub roots: Vec<Dg>,
    /// One link for each action, and the last for the fee.
    pub links: Vec<Link>,
    pub fee: Fee,
    pub tx: Tx,
    /// The new notes, the fee change last. Their epoch is a guess until the block is known.
    pub made: Vec<Owned>,
}

pub const FEEMAX: u64 = 30;
pub const FEE: u64 = 20;

impl Plan {
    /// Spends notes at an anchor of epoch e and pays the given addresses. The payer approves outputs and fee.
    pub fn new(payer: &Account, spends: &[&Owned], pay: &[(Owned, u64)], coins: &[Coin], e: u64, g: &mut Rng) -> Plan {
        let (mut slots, mut links, mut actions, mut made) = (vec![], vec![], vec![], vec![]);
        for s in spends {
            let theta = g.dg();
            let alpha = s.note.alpha(&theta);
            actions.push((hx("rk", &[&alpha, &s.note.ak]), [s.note.nf(e), s.note.nf(e + 1)]));
            links.push(Link { kind: 0, below: Z, x: alpha, beta: s.beta });
            slots.push(Slot { kind: Use::Spend, note: s.note.clone(), pk: s.note.pk(), theta, ..Default::default() });
        }
        for (to, v) in pay {
            let own = payer.address(g);
            let o = Output { theta: g.dg(), rcm: to.note.rcm, pk: to.note.pk(), v: *v, au: own.note.ak };
            actions.push((o.rk(), o.pair()));
            links.push(Link { kind: 0, below: Z, x: o.alpha(), beta: own.beta });
            let note = Note { ak: o.au, nk: Z, rcm: o.rcm, psi: o.rk(), v: o.v, e0: 0 };
            slots.push(Slot { kind: Use::Output, note, pk: o.pk, theta: o.theta, ..Default::default() });
            made.push(Owned { note: Note { psi: o.rk(), v: o.v, e0: e, ..to.note.clone() }, beta: to.beta });
        }
        let (change, own) = (payer.address(g), payer.address(g));
        let (feemax, fee) = if actions.is_empty() { (0, 0) } else { (FEEMAX, FEE) };
        let vbal =
            spends.iter().map(|s| s.note.v as i64).sum::<i64>() - pay.iter().map(|p| p.1 as i64).sum::<i64>() - feemax as i64;
        let fee = Fee { pk: change.note.pk(), rcm: change.note.rcm, au: own.note.ak, feemax, fee, vbal: vbal as u64, e };
        links.push(Link { kind: 1, below: Z, x: fee.cap(), beta: own.beta });
        let note = Note { rcm: fee.change_rcm(), psi: fee.fcw(), v: feemax - fee.fee, e0: e, ..change.note };
        made.push(Owned { note, beta: change.beta });
        let roots = actions.iter().map(|a| action_root(&a.0, &a.1)).collect();
        actions.sort_by_key(|a| prime_rows::base::bytes(&a.0));
        let (rk, pairs) = actions.into_iter().unzip();
        let body = Body { vbal, rk, fcw: fee.fcw(), memo: vec![], pairs, fee: fee.fee, change: fee.change() };
        let tx = Tx { branch: 1, expiry: 0, inputs: coins.to_vec(), outputs: vec![], body: Some(body), stamp: None };
        Plan { slots, roots, links, fee, tx, made }
    }
    pub fn body(&self) -> &Body {
        self.tx.body.as_ref().unwrap()
    }
    /// One account's approval of all words.
    pub fn approval(&self, by: &Account) -> Approval {
        Approval::new(&by.policy.avk, self.tx.sighash(), self.links.clone())
    }
    pub fn word(&self) -> Dg {
        self.body().word(&self.tx.sighash(), self.fee.e)
    }
    /// Fills in, for each spend of a note born under the Stretch, its stamp and its paths.
    pub fn locate(&mut self, chain: &Chain, stretch: Option<&Set>) {
        for s in self.slots.iter_mut().filter(|s| s.kind == Use::Spend) {
            let cm = s.note.cm();
            let Some(t) = chain.ticks_of(s.note.e0).into_iter().find(|t| t.list.words.contains(&cm)) else { continue };
            (s.before, s.born) = (t.before, t.list.path(&cm).unwrap());
            s.lift = stretch.and_then(|m| m.path(ANC, &t.after)).unwrap_or_default();
        }
    }
    /// The witness of one fused payment step over at most four actions, and the list that it packs.
    pub fn pay(&self, actions: std::ops::Range<usize>, anchor: Dg, kept: &List, with_fee: bool) -> (Step, List) {
        let slot = |i: usize| self.slots[actions.clone()].get(i).cloned().unwrap_or_default();
        let mut words = self.roots[actions.clone()].to_vec();
        words.resize(SLOTS, Z);
        words.extend(&kept.words);
        words.resize(CH - 1, Z);
        words.push(if with_fee { self.fee.root() } else { Z });
        let left = [kept.clone(), List::default()];
        let fee = if with_fee { self.fee.clone() } else { Fee::default() };
        (Step { anchor, slots: std::array::from_fn(slot), left, fee, with_fee, ..Default::default() }, List::new(words))
    }
    /// The witness of AuthWalk, AuthJoin and Close in one step.
    pub fn finish(&self, list: &List, walk: Walk) -> Step {
        let all = self.body().roots(&self.tx.sighash(), self.fee.e);
        Step { left: [list.clone(), List::default()], right: [all, List::default()], walk, ..Default::default() }
    }
    /// The transaction with a stamp that covers it and its guests.
    pub fn stamped(&self, proof: Object, guests: &[&Plan]) -> Tx {
        let words: Vec<Dg> = std::iter::once(self).chain(guests.iter().copied()).flat_map(|p| p.body().tachygrams()).collect();
        let guests = sorted(guests.iter().map(|p| p.tx.txid()).collect());
        let stamp = StampPart { anchor: hw(&proof.header, 1), ct: canonical(TG, &words), guests, proof };
        Tx { stamp: Some(stamp), ..self.tx.clone() }
    }
}

/// The indexed history: the index of each closed epoch and its path in one Range.
pub struct History {
    pub epochs: Vec<Index>,
    pub range: Object,
    pub paths: Vec<Up>,
}

impl History {
    pub fn evidence(&self, e: u64, x: &Dg) -> Epoch {
        Epoch { up: self.paths[e as usize].clone(), ..self.epochs[e as usize].evidence(x) }
    }
    /// The witness that reads a note's nullifiers over a run of epochs.
    pub fn sync(&self, note: &Note, epochs: std::ops::Range<u64>) -> Step {
        let (first, cm) = (&self.epochs[epochs.start as usize], note.cm());
        let read = Read {
            epochs: epochs.map(|e| self.evidence(e, &note.nf(e))).collect(),
            birth: first.evidence(&cm),
            ..Default::default()
        };
        let member = first.banks[first.bank_of(&cm)].1.path(&cm).unwrap_or_default();
        Step { note: note.clone(), read, member, ..Default::default() }
    }
    /// Brings a note from its birth to the entry of epoch "to". Every step but the last passes on a Bag with the Range.
    pub fn live(&self, prover: &Prover, note: &Note, to: u64) -> Object {
        let most = prover.program("rd").reads[0] as u64;
        let (mut from, mut held): (u64, Option<(Object, Hd)>) = (note.e0, None);
        loop {
            let end = to.min(from + most);
            let mut w = self.sync(note, from..end);
            w.read.into_bag = end < to;
            let done = match &held {
                None => prover.step("rd", "SyncOpen", &[&self.range], w),
                Some((bag, live)) => {
                    let w = Step { bag: Some(bag.header), inputs: [self.range.header, *live, [0; 24]], ..w };
                    prover.step("rd", "SyncExtend", &[bag], w)
                }
            };
            if end == to {
                return done;
            }
            let next = hw(&self.epochs[end as usize - 1].tree.header, 1);
            held = Some((done, hd(LIVE, [end, 0, 0], [Z, next, note.nid(), Z, Z])));
            from = end;
        }
    }
}
