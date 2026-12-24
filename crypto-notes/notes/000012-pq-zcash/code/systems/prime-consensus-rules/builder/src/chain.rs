//! Sections 5 and 6: transactions, their ids and the validator.

use crate::names::*;
use crate::prover::{Object, Prover};
use prime_rows::base::{bytes, words};
use std::collections::{HashMap, HashSet};

/// Blocks in an epoch, bytes in a block, bytes of a block proof.
pub const EPOCH: u64 = 4096;
pub const BLOCK_BYTES: usize = 2_000_000;
pub const PROOF_BYTES: usize = 107_363;

/// BLAKE2b-256 under a tag.
fn b2(tag: &str, parts: &[&[u8]]) -> Dg {
    let mut h = blake2b_simd::Params::new().hash_length(32).personal(tag.as_bytes()).to_state();
    for p in parts {
        h.update(p);
    }
    words(h.finalize().as_bytes()).try_into().unwrap()
}

#[derive(Clone, Default)]
pub struct Body {
    pub vbal: i64,
    pub rk: Vec<Dg>,
    pub fcw: Dg,
    pub memo: Vec<u8>,
    pub pairs: Vec<[Dg; 2]>,
    pub fee: u64,
    pub change: Dg,
}

#[derive(Clone)]
pub struct StampPart {
    pub anchor: Dg,
    pub ct: Dg,
    pub guests: Vec<Dg>,
    pub proof: Object,
}

/// A transparent coin.
#[derive(Clone, Copy, PartialEq, Default)]
pub struct Coin {
    pub id: Dg,
    pub amount: u64,
    pub owner: Dg,
}

#[derive(Clone, Default)]
pub struct Tx {
    pub branch: u32,
    pub expiry: u32,
    pub inputs: Vec<Coin>,
    /// Amount and owner.
    pub outputs: Vec<(u64, Dg)>,
    pub body: Option<Body>,
    pub stamp: Option<StampPart>,
}

impl Body {
    pub fn tachygrams(&self) -> Vec<Dg> {
        [self.pairs.concat(), vec![self.change]].concat()
    }
    fn commitment(&self) -> Dg {
        let (rk, memo) = (b2("rk", &[&bytes(&self.rk.concat())]), b2("memo", &[&self.memo]));
        b2("bundle", &[&bytes(&rk), &self.vbal.to_le_bytes(), &bytes(&self.fcw), &bytes(&memo)])
    }
    /// The roots d and f.
    pub fn claims(&self, e: u64) -> Vec<Dg> {
        let d = self.rk.iter().zip(&self.pairs).map(|(rk, pair)| action_root(rk, pair));
        d.chain([fee_root(&self.fcw, self.fee, &self.change, self.vbal as u64, e)]).collect()
    }
    /// The approval roots.
    pub fn approvals(&self, m: &Dg) -> Vec<Dg> {
        self.rk.iter().map(|rk| hx("au", &[rk, m])).chain([hx("af", &[&self.fcw, m])]).collect()
    }
    /// The canonical list of all roots.
    pub fn roots(&self, m: &Dg, e: u64) -> List {
        List::canonical([self.claims(e), self.approvals(m)].concat())
    }
    pub fn word(&self, m: &Dg, e: u64) -> Dg {
        hx("wd", &[&self.roots(m, e).name(ACT)])
    }
}

/// Bytes of a count in the shortest compactSize form.
fn count(n: usize) -> usize {
    match n {
        0..=252 => 1,
        253..=0xffff => 3,
        _ => 5,
    }
}

impl Tx {
    pub fn txid(&self) -> Dg {
        let ids: Vec<u64> = self.inputs.iter().flat_map(|c| c.id).collect();
        let outputs: Vec<u64> = self.outputs.iter().flat_map(|o| [&[o.0][..], &o.1].concat()).collect();
        let bundle = self.body.as_ref().map_or(b2("bundle", &[]), |b| b.commitment());
        let (ids, outputs) = (b2("inputs", &[&bytes(&ids)]), b2("outputs", &[&bytes(&outputs)]));
        b2("txid", &[&self.branch.to_le_bytes(), &self.expiry.to_le_bytes(), &bytes(&[ids, outputs, bundle].concat())])
    }
    pub fn sighash(&self) -> Dg {
        let coins: Vec<u64> = self.inputs.iter().flat_map(|c| [&[c.amount][..], &c.owner].concat()).collect();
        b2("sighash", &[&bytes(&self.txid()), &bytes(&coins)])
    }
    /// Bytes of the bundle part: flag, body and stamp part.
    pub fn bundle_bytes(&self) -> usize {
        let body = |b: &Body| 8 + count(b.rk.len()) + 96 * b.rk.len() + 32 + count(b.memo.len()) + b.memo.len() + 8 + 32;
        let stamp = |s: &StampPart| 64 + count(s.guests.len()) + 32 * s.guests.len() + count(PROOF_BYTES) + PROOF_BYTES;
        1 + self.body.as_ref().map_or(0, body) + self.stamp.as_ref().map_or(0, stamp)
    }
}

/// One move of the anchor.
#[derive(Clone)]
pub struct Tick {
    pub epoch: u64,
    pub before: Dg,
    pub list: List,
    pub after: Dg,
}

/// What a block holds: a transaction, or a stamp given by its tachygrams alone, which stands for the payments of others.
pub enum Item {
    Tx(Tx),
    Others(Vec<Dg>),
}

#[derive(Clone)]
pub struct Chain {
    pub branch: u32,
    pub height: u64,
    pub anchor: Dg,
    /// The anchors that C3 may allow, with their epochs.
    named: HashMap<Dg, u64>,
    /// The tachygrams of the last epoch and of this one.
    window: [HashSet<Dg>; 2],
    pub pool: i128,
    coins: HashMap<Dg, Coin>,
    /// What archives keep: every tick, and for each epoch the anchor before its entry and the entry.
    pub ticks: Vec<Tick>,
    pub entries: Vec<(Dg, Dg)>,
}

fn strictly_ascending(v: &[Dg]) -> bool {
    v.windows(2).all(|p| bytes(&p[0]) < bytes(&p[1]))
}

fn distinct<T: std::hash::Hash + Eq>(v: impl IntoIterator<Item = T>) -> bool {
    let mut seen = HashSet::new();
    v.into_iter().all(|x| seen.insert(x))
}

fn need(holds: bool, rule: &'static str) -> Result<(), &'static str> {
    holds.then_some(()).ok_or(rule)
}

impl Chain {
    pub fn new(coins: &[Coin]) -> Chain {
        let anchor = entry(&Z, 0);
        let coins = coins.iter().map(|c| (c.id, *c)).collect();
        let named = [(anchor, 0)].into();
        Chain {
            branch: 1,
            height: 0,
            anchor,
            named,
            window: Default::default(),
            pool: 0,
            coins,
            ticks: vec![],
            entries: vec![(Z, anchor)],
        }
    }
    /// The epoch of the next block.
    pub fn epoch(&self) -> u64 {
        self.height / EPOCH
    }
    pub fn ticks_of(&self, e: u64) -> Vec<&Tick> {
        self.ticks.iter().filter(|t| t.epoch == e).collect()
    }

    /// Applies a block, or names the rule that refuses it and keeps nothing of it.
    pub fn block(&mut self, prover: &Prover, items: &[Item]) -> Result<(), &'static str> {
        let mut next = self.clone();
        next.apply(prover, items)?;
        *self = next;
        Ok(())
    }
    /// Empty blocks up to the first height of the next epoch.
    pub fn close_epoch(&mut self, prover: &Prover) {
        let e = self.epoch();
        while self.epoch() == e {
            self.apply(prover, &[]).unwrap();
        }
    }

    /// For tests: the archive of a chain on which the stamp that holds x was never mined.
    pub fn forget(&mut self, x: &Dg) {
        self.ticks.retain(|t| !t.list.words.contains(x));
        let mut last = Z;
        for (e, pair) in self.entries.iter_mut().enumerate() {
            *pair = (last, entry(&last, e as u64));
            last = pair.1;
            for t in self.ticks.iter_mut().filter(|t| t.epoch == e as u64) {
                (t.before, t.after) = (last, tick(&last, t.epoch, &t.list.name(TG)));
                last = t.after;
            }
        }
    }

    fn format(&self, t: &Tx) -> Result<(), &'static str> {
        need(t.branch == self.branch && (t.expiry == 0 || t.expiry as u64 >= self.height), "C1")?;
        need(t.stamp.is_none() || t.body.is_some(), "C1")?;
        let Some(b) = &t.body else { return Ok(()) };
        let n = b.rk.len();
        need(b.vbal.unsigned_abs() <= MAXV && b.fee <= MAXV && (n > 0 || b.vbal == 0), "C1")?;
        need(strictly_ascending(&b.rk) && b.pairs.len() == n && 2 * n < 8191, "C1")?;
        need(!b.tachygrams().contains(&Z) && distinct(b.tachygrams()), "C1")?;
        need(t.stamp.as_ref().is_none_or(|s| strictly_ascending(&s.guests) && 2 * n + s.guests.len() < 8191), "C1")
    }

    fn transparent(&mut self, t: &Tx) -> Result<(), &'static str> {
        let shielded = t.body.as_ref().map_or(0, |b| b.vbal as i128 + b.fee as i128);
        for c in &t.inputs {
            need(self.coins.remove(&c.id) == Some(*c), "Tr")?;
        }
        need(t.outputs.is_empty() || !t.inputs.is_empty() || shielded > 0, "Tr")?;
        let sum = |v: &mut dyn Iterator<Item = u64>| v.map(|x| x as i128).sum::<i128>();
        need(sum(&mut t.outputs.iter().map(|o| o.0)) <= sum(&mut t.inputs.iter().map(|c| c.amount)) + shielded, "Tr")?;
        self.pool -= shielded;
        Ok(())
    }

    fn apply(&mut self, prover: &Prover, items: &[Item]) -> Result<(), &'static str> {
        let y = self.epoch();
        let txs: Vec<&Tx> = items.iter().filter_map(|i| if let Item::Tx(t) = i { Some(t) } else { None }).collect();
        need(txs.iter().map(|t| t.bundle_bytes()).sum::<usize>() <= BLOCK_BYTES, "size")?;
        for t in &txs {
            self.format(t)?;
        }
        let by_id: HashMap<Dg, &Tx> = txs.iter().map(|t| (t.txid(), *t)).collect();
        let guests: Vec<Dg> = txs.iter().filter_map(|t| t.stamp.as_ref()).flat_map(|s| s.guests.clone()).collect();
        let stripped = txs.iter().filter(|t| t.body.is_some() && t.stamp.is_none()).map(|t| t.txid());
        need(by_id.len() == txs.len() && sorted(guests) == sorted(stripped.collect()), "C2")?;
        for item in items {
            let list = match item {
                Item::Others(words) => List::canonical(words.clone()),
                Item::Tx(t) => {
                    self.transparent(t)?;
                    let Some(s) = &t.stamp else { continue };
                    let covered: Vec<&Tx> = std::iter::once(t).chain(s.guests.iter().map(|g| by_id[g])).collect();
                    self.stamp(prover, s, &covered)?
                }
            };
            for x in &list.words {
                need(!self.window[0].contains(x) && self.window[1].insert(*x), "C6")?;
            }
            let after = tick(&self.anchor, y, &list.name(TG));
            self.ticks.push(Tick { epoch: y, before: self.anchor, list, after });
            self.anchor = after;
        }
        need(self.pool >= 0, "C8")?;
        for t in &txs {
            for (i, o) in t.outputs.iter().enumerate() {
                let id = b2("coin", &[&bytes(&t.txid()), &(i as u32).to_le_bytes()]);
                self.coins.insert(id, Coin { id, amount: o.0, owner: o.1 });
            }
        }
        self.named.insert(self.anchor, y);
        self.height += 1;
        if self.epoch() > y {
            let last = self.anchor;
            self.anchor = entry(&last, y + 1);
            self.entries.push((last, self.anchor));
            self.named.insert(self.anchor, y + 1);
            self.window = [std::mem::take(&mut self.window[1]), HashSet::new()];
        }
        Ok(())
    }

    /// C3 to C5 for one stamp. Gives the list of its tachygrams.
    fn stamp(&self, prover: &Prover, s: &StampPart, covered: &[&Tx]) -> Result<List, &'static str> {
        let e = *self.named.get(&s.anchor).filter(|e| **e + 1 >= self.epoch()).ok_or("C3")?;
        let bodies: Vec<&Body> = covered.iter().map(|t| t.body.as_ref().unwrap()).collect();
        let words: Vec<Dg> = bodies.iter().flat_map(|b| b.tachygrams()).collect();
        need(words.len() <= 8191 && distinct(&words) && distinct(bodies.iter().flat_map(|b| &b.rk)), "C4")?;
        let list = List::canonical(words);
        need(distinct(bodies.iter().map(|b| (b.fcw, b.fee))) && list.name(TG) == s.ct, "C4")?;
        let y: Vec<Dg> = covered.iter().zip(&bodies).map(|(t, b)| b.word(&t.sighash(), e)).collect();
        need(prover.accepts("wrap", &s.proof, &hd(STAMP, [0; 3], [Z, s.anchor, canonical(WD, &y), Z, Z])), "C5")?;
        Ok(list)
    }
}
