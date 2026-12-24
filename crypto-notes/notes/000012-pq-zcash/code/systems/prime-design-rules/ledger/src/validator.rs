//! The validator: C1 to C8, X3, the cover rule, and T1 to T10 of the transparent rules.
use crate::check::{need, Checked, Refusal};
use crate::coin::{coinbase_id, output_id};
use crate::history::{genesis_anchor, History};
use crate::notes::{name, Kind, ROOM};
use crate::params::*;
use crate::proof::{Form, ProofCheck};
use crate::tx::*;
use crate::wire;
use crate::word::{distinct, sorted, Word, MAX, ZERO};
use std::collections::{HashMap, HashSet, VecDeque};

/// A held coin. It can be spent from the height `mature`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coin {
    pub value: u64,
    pub owner: Word,
    pub mature: u32,
}

pub type Coins = HashMap<Word, Coin>;

/// A transaction with its txid and sighash.
#[derive(Clone, Debug)]
pub struct Seen {
    pub tx: Tx,
    pub txid: Word,
    pub m: Word,
}

impl Seen {
    pub fn new(tx: Tx) -> Seen {
        let txid = tx.txid();
        let m = tx.sighash(&txid);
        Seen { tx, txid, m }
    }

    /// The coins that the transaction makes in the block at `height`.
    pub fn coins(&self, height: u32) -> impl Iterator<Item = (Word, Coin)> + '_ {
        let mature = if self.tx.is_coinbase() { height.saturating_add(DEEP) } else { height.saturating_add(1) };
        let coin = move |o: &Output| Coin { value: o.value, owner: o.owner, mature };
        self.tx.outputs.iter().enumerate().map(move |(j, o)| (output_id(&self.txid, j), coin(o)))
    }
}

/// An accepted stamp: the epoch of its anchor, the places in the block of the transactions that it covers, and its
/// tachygrams in ascending order.
#[derive(Clone, Debug)]
pub struct Covered {
    pub epoch: u64,
    pub txs: Vec<usize>,
    pub words: Vec<Word>,
}

/// An accepted block.
#[derive(Clone, Debug)]
pub struct Accepted {
    pub height: u32,
    pub txs: Vec<Seen>,
    pub stamps: Vec<Covered>,
}

#[derive(Clone)]
struct Undo {
    previous: Word,
    spent: Vec<(Word, Coin)>,
    made: Vec<Word>,
    pool: i128,
}

/// The number of headers whose median time is the clock for time locks.
const CLOCK: usize = 11;

#[derive(Clone)]
pub struct Validator<V> {
    pub params: Params,
    pub proofs: V,
    height: u32,
    tip: Word,
    times: VecDeque<u32>,
    history: History,
    /// `None` only in a test that deletes the check U3.coins: a node that joined without replaying the coins.
    coins: Option<Coins>,
    pool: i128,
    undo: VecDeque<Undo>,
}

/// What a joining node takes from the headers that it trusts, and the stamps' lists from anyone.
pub struct Checkpoint {
    /// The headers up to the tip, at least the last eleven.
    pub headers: Vec<Header>,
    /// The number of blocks.
    pub height: u32,
    /// The entry of the epoch before the next block's.
    pub entry: Word,
    /// For each block since that entry, the tachygrams of each stamp.
    pub lists: Vec<Vec<Vec<Word>>>,
    /// For each of these blocks, the anchor after it, from the later header that carries it (X3).
    pub anchors: Vec<Word>,
}

/// U3: the coins and the pool counter, replayed from the blocks since genesis.
#[derive(Clone)]
pub struct Replay {
    pub height: u32,
    pub tip: Word,
    /// `None` if the coins are not kept.
    pub coins: Option<Coins>,
    pub pool: i128,
}

impl Default for Replay {
    fn default() -> Replay {
        Replay { height: 0, tip: ZERO, coins: Some(Coins::new()), pool: 0 }
    }
}

impl Replay {
    pub fn add(&mut self, block: &Block) -> Checked<()> {
        let txs: Vec<Seen> = wire::parse_block(&block.bytes)?.into_iter().map(Seen::new).collect();
        let txids: Vec<Word> = txs.iter().map(|t| t.txid).collect();
        let bodies: Vec<Tx> = txs.iter().map(|t| t.tx.clone()).collect();
        let h = &block.header;
        need("U3.previous", h.previous == self.tip)?;
        need("U3.txids", h.txid_root == txid_root(&txids))?;
        need("U3.auth", h.auth_root == auth_root(&bodies))?;
        for t in &txs {
            if let Some(coins) = &mut self.coins {
                for i in &t.tx.inputs {
                    coins.remove(&i.id);
                }
                coins.extend(t.coins(self.height));
            }
            self.pool -= t.tx.taken();
        }
        self.tip = h.id();
        self.height += 1;
        Ok(())
    }
}

impl<V: ProofCheck + Clone> Validator<V> {
    /// An empty chain. A validator that does not prune keeps all words and anchors.
    pub fn genesis(params: Params, proofs: V, prune: bool) -> Validator<V> {
        let history = History::new(0, genesis_anchor(), params.longest_hold(), prune);
        let (times, undo) = (VecDeque::new(), VecDeque::new());
        Validator { params, proofs, height: 0, tip: ZERO, times, history, coins: Some(Coins::new()), pool: 0, undo }
    }

    /// Joins at a checkpoint, with a replay up to the same tip (U3).
    pub fn join(params: Params, proofs: V, at: Checkpoint, replay: Replay) -> Checked<Validator<V>> {
        let start = (epoch(at.height).saturating_sub(1)) as u32 * E;
        let blocks = (at.height - start) as usize;
        let long = at.lists.iter().flatten().any(|l| l.len() >= ROOM);
        if long || at.lists.len() != blocks || at.anchors.len() != blocks {
            return Err(wire::MALFORMED);
        }
        let tip = at.headers.last().ok_or(wire::MALFORMED)?.id();
        let times = at.headers.iter().map(|h| h.time).collect();
        let Replay { coins, pool, .. } = replay;
        need("U3.coins", coins.is_some())?;
        need("U3.tip", replay.tip == tip)?;
        let mut history = History::new(start, at.entry, params.longest_hold(), true);
        for ((stamps, anchor), h) in at.lists.into_iter().zip(at.anchors).zip(start..) {
            let names = stamps.iter().map(|l| name("join.list", Kind::Tg, l)).collect::<Checked<_>>()?;
            history.push(names, stamps.concat());
            need("join.anchor", history.after(h) == anchor)?;
        }
        Ok(Validator { params, proofs, height: at.height, tip, times, history, coins, pool, undo: VecDeque::new() })
    }

    /// The height of the next block.
    pub fn height(&self) -> u32 {
        self.height
    }

    pub fn tip(&self) -> Word {
        self.tip
    }

    pub fn pool(&self) -> i128 {
        self.pool
    }

    pub fn coins(&self) -> Option<&Coins> {
        self.coins.as_ref()
    }

    pub fn history(&self) -> &History {
        &self.history
    }

    pub fn branch(&self) -> &Branch {
        self.params.branch(self.height)
    }

    /// The median time of the last headers.
    pub fn clock(&self) -> u32 {
        let mut t: Vec<u32> = self.times.iter().rev().take(CLOCK).copied().collect();
        t.sort();
        t.get(t.len() / 2).copied().unwrap_or(0)
    }

    /// X3: the anchor that the next header carries.
    pub fn header_anchor(&mut self) -> Word {
        self.height.checked_sub(self.branch().hold).map_or(ZERO, |h| self.history.after(h))
    }

    /// The rules on one transaction that read no other: C1, C1a, T2, and apart from the coinbase T4 and T6.
    pub fn check_tx(&self, t: &Seen, coinbase: bool) -> Checked<()> {
        let (tx, branch, h) = (&t.tx, self.branch(), self.height);
        need("C1.format", tx.format == branch.format)?;
        need("C1.network", tx.network == self.params.network)?;
        need("C1.branch", tx.branch == branch.id)?;
        need("C1.expiry", tx.expiry == 0 || tx.expiry >= h)?;
        need("C1.lock", tx.lock <= if tx.lock < LOCK_TIME_FROM { h } else { self.clock() })?;
        need("C1.amounts", tx.input_sum() <= MAX as i128)?;
        let makes = tx.actions() > 0 || !tx.outputs.is_empty();
        need("C1a.uses-up", !makes || !tx.inputs.is_empty() || tx.taken() > 0)?;
        need("T2.owner", tx.outputs.iter().all(|o| o.owner != ZERO))?;
        need("T2.value", tx.outputs.iter().all(|o| o.value >= 1))?;
        need("T2.sum", tx.output_sum() <= MAX as i128)?;
        if coinbase {
            return Ok(());
        }
        need("T7.one", !tx.is_coinbase())?;
        need("T6.balance", tx.balance() >= 0)?;
        for i in &tx.inputs {
            if let Some(r) = &i.record {
                r.check(&t.m, &i.id, h, &branch.schemes)?;
            }
        }
        Ok(())
    }

    /// T5: the inputs are distinct, mature coins, held before the block and truly stated.
    pub fn check_inputs(&self, txs: &[Seen]) -> Checked<()> {
        let inputs = || txs.iter().flat_map(|t| &t.tx.inputs);
        need("T5.distinct", distinct(inputs().map(|i| i.id)))?;
        let Some(coins) = &self.coins else { return Ok(()) };
        for i in inputs() {
            let coin = coins.get(&i.id);
            need("T5.held", coin.is_some())?;
            if let Some(coin) = coin {
                let (_, amount, owner) = i.stated();
                need("T5.mature", coin.mature <= self.height)?;
                need("T5.amount", coin.value == amount)?;
                need("T5.owner", coin.owner == owner)?;
            }
        }
        Ok(())
    }

    /// The cover rule. Gives, for each stamp in order, the places of the transactions that it covers.
    pub fn check_cover(txs: &[Seen]) -> Checked<Vec<Vec<usize>>> {
        let stripped: HashMap<Word, usize> =
            txs.iter().enumerate().filter(|(_, t)| t.tx.is_stripped()).map(|(i, t)| (t.txid, i)).collect();
        let guests: Vec<&Word> = txs.iter().filter_map(|t| t.tx.stamp()).flat_map(|s| &s.guests).collect();
        need("cover.listed", guests.iter().all(|g| stripped.contains_key(*g)))?;
        need("cover.once", distinct(&guests))?;
        need("cover.all", stripped.keys().collect::<HashSet<_>>().is_subset(&guests.into_iter().collect()))?;
        let cover = |(i, t): (usize, &Seen)| {
            let guests = t.tx.stamp()?.guests.iter().filter_map(|g| stripped.get(g).copied());
            Some([i].into_iter().chain(guests).collect())
        };
        Ok(txs.iter().enumerate().filter_map(cover).collect())
    }

    /// C3 and C3a: the epoch of a stamp's anchor.
    fn check_anchor(&mut self, a: &Word) -> Checked<u64> {
        let y = epoch(self.height);
        let earlier = self.history.earlier_anchor(a);
        need("C3a.hold", earlier.is_some() || self.height % E >= self.branch().hold)?;
        let e = earlier.or_else(|| self.history.anchor(a));
        need("C3.known", e.is_some())?;
        let e = e.unwrap_or(y);
        need("C3.range", e + 1 >= y)?;
        Ok(e)
    }

    /// C3 to C5 for the stamp that `txs[cover[0]]` carries.
    pub fn check_stamp(&mut self, txs: &[Seen], cover: Vec<usize>, form: Form) -> Checked<Covered> {
        let stamp = txs[cover[0]].tx.stamp().unwrap();
        let e = self.check_anchor(&stamp.anchor)?;
        let bodies = || cover.iter().map(|i| txs[*i].tx.body().unwrap());
        let words = sorted(bodies().flat_map(Body::tachygrams).collect());
        need("C4.size", words.len() < ROOM)?;
        need("C4.rk", distinct(bodies().flat_map(|b| &b.effects.rks)))?;
        need("C4.fcw-fee", distinct(bodies().map(|b| (b.effects.fcw, b.fee))))?;
        need("C4.name", name("C4.tachygrams", Kind::Tg, &words)? == stamp.ct)?;
        let word = |i: &usize| txs[*i].tx.body().unwrap().word(&txs[*i].txid, &txs[*i].m, e);
        let y = name("C5.words", Kind::Wd, &sorted(cover.iter().map(word).collect::<Checked<_>>()?))?;
        need("C5.proof", self.proofs.accepts(&self.branch().proof_key, form, &stamp.anchor, &y, &stamp.proof))?;
        Ok(Covered { epoch: e, txs: cover, words })
    }

    /// C6: gives the tachygrams of the transactions.
    pub fn check_window(&self, txs: &[Seen]) -> Checked<Vec<Word>> {
        let y = epoch(self.height);
        let mut new = HashSet::new();
        for w in txs.iter().filter_map(|t| t.tx.body()).flat_map(Body::tachygrams) {
            need("C6.previous", y == 0 || !self.history.published(y - 1, &w))?;
            need("C6.current", !self.history.published(y, &w) && new.insert(w))?;
            new.insert(w);
        }
        Ok(new.into_iter().collect())
    }

    /// T7, apart from the sum of the outputs. Gives the number of coinbases at the head of the block.
    fn check_coinbase(&self, txs: &[Seen]) -> Checked<usize> {
        let first = txs.first().filter(|t| t.tx.is_coinbase());
        need("T7.first", first.is_some())?;
        let Some(Seen { tx, .. }) = first else { return Ok(0) };
        need("T7.only-input", tx.inputs.len() == 1)?;
        need("T7.id", tx.inputs[0].id == coinbase_id(self.height))?;
        need("T7.no-action", tx.actions() == 0)?;
        need("T7.no-fee", tx.body().is_none_or(|b| b.fee == 0))?;
        Ok(1)
    }

    /// Adds a block. Nothing is kept of a refused block.
    pub fn connect(&mut self, block: &Block) -> Checked<Accepted> {
        let (h, header) = (self.height, &block.header);
        need("header.previous", header.previous == self.tip)?;
        need("header.time", h == 0 || header.time > self.clock())?;
        need("X3.anchor", header.anchor == self.header_anchor())?;
        need("C2.bytes", block.bytes.len() <= BLOCK_BYTES)?;
        let txs = wire::parse_block(&block.bytes)?;
        need("header.auth", header.auth_root == auth_root(&txs))?;
        let txs: Vec<Seen> = txs.into_iter().map(Seen::new).collect();
        let txids: Vec<Word> = txs.iter().map(|t| t.txid).collect();
        need("header.txids", header.txid_root == txid_root(&txids))?;
        need("C2.txids", distinct(&txids))?;

        let (coinbase, rest) = txs.split_at(self.check_coinbase(&txs)?);
        for t in coinbase {
            self.check_tx(t, true)?;
            let balances: i128 = rest.iter().map(|t| t.tx.balance()).sum();
            need("T7.exact", t.tx.output_sum() == (self.params.subsidy)(h) as i128 + balances)?;
        }
        for t in rest {
            self.check_tx(t, false)?;
        }
        self.check_inputs(rest)?;
        let spent: HashSet<Word> = rest.iter().flat_map(|t| &t.tx.inputs).map(|i| i.id).collect();
        let made: Vec<(Word, Coin)> = txs.iter().flat_map(|t| t.coins(h)).collect();
        let held = |id| self.coins.as_ref().is_some_and(|c| c.contains_key(id)) && !spent.contains(id);
        need("T5.fresh-id", !made.iter().any(|(id, _)| held(id)))?;

        let covers = Self::check_cover(&txs)?;
        need("C2.stamps", covers.len() <= BLOCK_STAMPS)?;
        let count: usize = txs.iter().filter_map(|t| t.tx.body()).map(|b| 2 * b.pairs.len() + 1).sum();
        need("C2a.tachygrams", count <= BLOCK_TACHYGRAMS)?;
        let stamps = covers.into_iter().map(|c| self.check_stamp(&txs, c, Form::Block)).collect::<Checked<_>>()?;
        let words = self.check_window(&txs)?;
        let pool = self.pool - txs.iter().map(|t| t.tx.taken()).sum::<i128>();
        need("C8.pool", pool >= 0)?;

        let mut undo = Undo { previous: self.tip, spent: vec![], made: vec![], pool: self.pool };
        if let Some(coins) = &mut self.coins {
            undo.spent = spent.iter().filter_map(|id| coins.remove_entry(id)).collect();
            undo.made = made.iter().map(|c| c.0).collect();
            coins.extend(made);
        }
        self.history.push(txs.iter().filter_map(|t| t.tx.stamp()).map(|s| s.ct).collect(), words);
        self.undo.push_back(undo);
        self.times.push_back(header.time);
        if self.undo.len() > DEEP as usize {
            self.undo.pop_front();
        }
        if self.times.len() > DEEP as usize + CLOCK {
            self.times.pop_front();
        }
        (self.pool, self.tip, self.height) = (pool, header.id(), h + 1);
        Ok(Accepted { height: h, txs, stamps })
    }

    /// Undoes the last block, if it is among those that can still be undone.
    pub fn disconnect(&mut self) -> Checked<()> {
        let undo = self.undo.pop_back().ok_or(Refusal("U0.depth"))?;
        if let Some(coins) = &mut self.coins {
            for id in &undo.made {
                coins.remove(id);
            }
            coins.extend(undo.spent);
        }
        self.history.pop();
        self.times.pop_back();
        (self.pool, self.tip, self.height) = (undo.pool, undo.previous, self.height - 1);
        Ok(())
    }

    /// Replaces the last `depth` blocks by `blocks`, or changes nothing.
    pub fn reorganize(&mut self, depth: u32, blocks: &[Block]) -> Checked<Vec<Accepted>> {
        let mut next = self.clone();
        for _ in 0..depth {
            next.disconnect()?;
        }
        let accepted = blocks.iter().map(|b| next.connect(b)).collect::<Checked<_>>()?;
        *self = next;
        Ok(accepted)
    }

    /// The coinbase that pays `owner` the subsidy and the balances of `txs` (C8a).
    pub fn coinbase(&self, owner: Word, txs: &[Tx]) -> Tx {
        let value = (self.params.subsidy)(self.height) as i128 + txs.iter().map(Tx::balance).sum::<i128>();
        Tx {
            inputs: vec![Input { id: coinbase_id(self.height), record: None }],
            outputs: if value > 0 { vec![Output { owner, value: value as u64 }] } else { vec![] },
            ..self.blank()
        }
    }

    /// An empty transaction of the next block's format, network and branch.
    pub fn blank(&self) -> Tx {
        Tx { format: self.branch().format, network: self.params.network, branch: self.branch().id, ..Tx::default() }
    }

    /// The next block, holding these transactions.
    pub fn assemble(&mut self, txs: &[Tx], time: u32) -> Block {
        let header = Header {
            previous: self.tip,
            txid_root: txid_root(&txs.iter().map(Tx::txid).collect::<Vec<_>>()),
            auth_root: auth_root(txs),
            anchor: self.header_anchor(),
            time,
        };
        Block { header, bytes: wire::block_bytes(txs) }
    }
}
