//! A validator's work on shielded bundles, apart from proofs and transaction ids.
//!
//! It parses bodies, and applies the design's consensus rules to blocks with no transparent part.
//! For each stamp it gives the statement that the block proof must have. A stamp comes with the
//! transactions that it covers, each with its txid and sighash. Expiry, locks, the byte cap and
//! block headers, which take a few comparisons, are not modeled.

use crate::lanes::Tag;
use crate::names::Names;
use crate::prime_tree;
use crate::sort::{Bytewise, CountingSort, EpochSort, Order};
use crate::window::{EpochSet, Scatter};
use crate::Word;
use prime_rows::gadgets::{nw, ACT, DS, MAXV, TG, WD};
use prime_rows::history::{shut, Tr};
use std::collections::HashMap;
use std::time::Instant;

pub const EPOCH: u64 = 4096;
pub const HOLD: u64 = 10;
pub const MAX_STAMPS: usize = 254;
pub const MAX_BLOCK_WORDS: usize = 131_071;
pub const MAX_STAMP_WORDS: usize = 8191;
/// Lookups that are fetched ahead.
const AHEAD: usize = 12;

/// A bundle's body on the wire, with the two digests of its transaction.
#[derive(Clone)]
pub struct Transaction {
    pub body: Vec<u8>,
    pub txid: Word,
    pub sighash: Word,
}

/// A stamp with the transactions that it covers.
#[derive(Clone)]
pub struct Stamp {
    pub anchor: Word,
    pub name: Word,
    pub covered: Vec<Transaction>,
}

/// What a stamp's proof must prove: Stamp(anchor, bundles).
#[derive(Debug, PartialEq)]
pub struct Statement {
    pub anchor: Word,
    pub bundles: Word,
}

/// The rule that a block breaks.
#[derive(Debug, PartialEq, Clone, Copy)]
pub enum Refusal {
    Format,
    NothingUsedUp,
    Cover,
    Anchor,
    StampContents,
    Window,
    Balance,
}

/// A parsed body.
struct Body<'a> {
    balance: i64,
    rk: &'a [u8],
    fee_cap: Word,
    pairs: &'a [u8],
    fee: u64,
    change: Word,
}

fn word(bytes: &[u8]) -> Word {
    std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

fn each_word(bytes: &[u8]) -> impl Iterator<Item = Word> + '_ {
    bytes.chunks_exact(32).map(word)
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n)?;
        self.0 = tail;
        Some(head)
    }

    fn number(&mut self, bytes: usize) -> Option<u64> {
        Some(self.take(bytes)?.iter().rev().fold(0, |x, &b| x << 8 | b as u64))
    }

    /// A count in its shortest compactSize form.
    fn count(&mut self) -> Option<usize> {
        let (value, least) = match self.number(1)? {
            253 => (self.number(2)?, 253),
            254 => (self.number(4)?, 1 << 16),
            255 => (self.number(8)?, 1 << 32),
            small => (small, 0),
        };
        (value >= least).then_some(value as usize)
    }
}

impl<'a> Body<'a> {
    fn parse(bytes: &'a [u8]) -> Option<Body<'a>> {
        let mut r = Reader(bytes);
        let flag = r.number(1)?;
        let balance = r.number(8)? as i64;
        let n = r.count().filter(|n| *n <= MAX_STAMP_WORDS / 2)?;
        let rk = r.take(32 * n)?;
        let fee_cap = word(r.take(32)?);
        let memo = r.count()?;
        r.take(memo)?;
        let pairs = r.take(64 * n)?;
        let fee = r.number(8)?;
        let change = word(r.take(32)?);
        let ascending = rk.chunks(32).zip(rk.chunks(32).skip(1)).all(|(a, b)| a < b);
        let in_range = balance.unsigned_abs() <= MAXV && fee <= MAXV && (n > 0 || balance == 0);
        let good = r.0.is_empty() && (flag == 1 || flag == 2) && ascending && in_range;
        good.then_some(Body { balance, rk, fee_cap, pairs, fee, change })
    }
}

/// Seconds spent on each part of the work.
#[derive(Default, Clone, Copy)]
pub struct Times {
    pub bodies: f64,
    pub names: f64,
    pub window: f64,
    pub anchors: f64,
    pub trees: f64,
}

pub struct Validator {
    height: u64,
    first_epoch: u64,
    anchor: Word,
    entry: Word,
    positions: Tr,
    /// The anchors of this epoch and the one before, with their epochs.
    known: HashMap<Word, u64>,
    pool: u64,
    scatter: Scatter,
    expected: usize,
    current: EpochSet,
    previous: EpochSet,
    names: Names,
    counting: CountingSort,
    pub times: Times,
}

impl Validator {
    /// A chain whose block 0 opens `first_epoch`, with `pool` already shielded. The sets are sized
    /// for `expected` words an epoch.
    pub fn new(first_epoch: u64, pool: u64, scatter: Scatter, expected: usize) -> Validator {
        let entry = Tag::new("ep").hash(&[[0; 4], nw(first_epoch)]);
        Validator {
            height: 0,
            first_epoch,
            anchor: entry,
            entry,
            positions: Tr::of("ys", DS, vec![]),
            known: HashMap::from([(entry, first_epoch)]),
            pool,
            scatter,
            expected,
            current: Self::empty_set(scatter, expected),
            previous: Self::empty_set(scatter, 0),
            names: Names::new(),
            counting: CountingSort::default(),
            times: Times::default(),
        }
    }

    fn empty_set(scatter: Scatter, expected: usize) -> EpochSet {
        EpochSet::new(scatter, expected, EPOCH as usize * MAX_BLOCK_WORDS)
    }

    pub fn height(&self) -> u64 {
        self.height
    }

    pub fn epoch(&self) -> u64 {
        self.first_epoch + self.height / EPOCH
    }

    pub fn anchor(&self) -> Word {
        self.anchor
    }

    /// Bytes of the window's words and of its indices.
    pub fn window_bytes(&self) -> (usize, usize) {
        let (a, b) = (self.current.bytes(), self.previous.bytes());
        (a.0 + b.0, a.1 + b.1)
    }

    /// Checks the next block. If it passes, it joins the chain, and otherwise nothing changes.
    pub fn accept(&mut self, block: &[Stamp]) -> Result<Vec<Statement>, Refusal> {
        let mut statements = Vec::new();
        let mut words = Vec::new();
        let mut pool = self.pool as i128;
        let txids: Vec<Word> = block.iter().flat_map(|s| &s.covered).map(|t| t.txid).collect();
        if block.len() > MAX_STAMPS || txids.len() > MAX_BLOCK_WORDS || !self.distinct(&txids) {
            return Err(Refusal::Cover);
        }
        for stamp in block {
            statements.push(self.stamp(stamp, &mut words, &mut pool)?);
        }
        if words.len() > MAX_BLOCK_WORDS {
            return Err(Refusal::Cover);
        }
        if pool < 0 {
            return Err(Refusal::Balance);
        }
        self.file(&words)?;
        self.pool = pool as u64;
        self.advance(block);
        Ok(statements)
    }

    fn distinct(&mut self, words: &[Word]) -> bool {
        let mut sorted = words.to_vec();
        if words.len() <= crate::sort::SMALL {
            self.counting.sort::<Bytewise>(&[words], 0, &mut sorted);
        } else {
            sorted.sort_unstable();
        }
        sorted.windows(2).all(|p| p[0] != p[1])
    }

    /// The design's consensus rules 1, 2, 4, 5 and 6 for one stamp. Appends its tachygrams to `words`.
    fn stamp(&mut self, stamp: &Stamp, words: &mut Vec<Word>, pool: &mut i128) -> Result<Statement, Refusal> {
        let clock = Instant::now();
        let epoch = *self.known.get(&stamp.anchor).ok_or(Refusal::Anchor)?;
        if epoch == self.epoch() && self.height % EPOCH < HOLD {
            return Err(Refusal::Anchor);
        }
        let parsed = stamp.covered.iter().map(|t| Body::parse(&t.body));
        let bodies: Vec<Body> = parsed.collect::<Option<_>>().ok_or(Refusal::Format)?;
        let start = words.len();
        let mut keys = Vec::new();
        for body in &bodies {
            let leaving = body.balance as i128 + body.fee as i128;
            if leaving <= 0 && !body.rk.is_empty() {
                return Err(Refusal::NothingUsedUp);
            }
            *pool -= leaving;
            keys.extend(each_word(body.rk));
            words.extend(each_word(body.pairs).chain([body.change]));
        }
        if bodies.is_empty() || words.len() - start > MAX_STAMP_WORDS {
            return Err(Refusal::StampContents);
        }
        let caps: Vec<Word> = bodies.iter().map(|b| b.fee_cap).collect();
        let caps_differ = self.distinct(&caps) || {
            let mut pairs: Vec<(Word, u64)> = bodies.iter().map(|b| (b.fee_cap, b.fee)).collect();
            pairs.sort_unstable();
            pairs.windows(2).all(|p| p[0] != p[1])
        };
        if !caps_differ || !self.distinct(&keys) {
            return Err(Refusal::StampContents);
        }
        let bundles = self.bundles(&stamp.covered, &bodies, epoch).ok_or(Refusal::StampContents)?;
        self.times.bodies += clock.elapsed().as_secs_f64();
        let clock = Instant::now();
        let named = self.names.add(&words[start..]) && self.names.take(TG)[0] == stamp.name;
        self.times.names += clock.elapsed().as_secs_f64();
        if !named {
            return Err(Refusal::StampContents);
        }
        Ok(Statement { anchor: stamp.anchor, bundles })
    }

    /// The name of the list of bundle words.
    fn bundles(&mut self, covered: &[Transaction], bodies: &[Body], epoch: u64) -> Option<Word> {
        let (mut action, mut approval, mut fee, mut cap) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (t, body) in covered.iter().zip(bodies) {
            for (rk, pair) in each_word(body.rk).zip(body.pairs.chunks(64)) {
                let (a, b) = (word(pair), word(&pair[32..]));
                let (low, high) = if Bytewise::compare(&a, &b).is_le() { (a, b) } else { (b, a) };
                action.extend([rk, t.txid, low, high]);
                approval.extend([rk, t.sighash]);
            }
            fee.extend([body.fee_cap, nw(body.fee), body.change, nw(body.balance as u64), nw(epoch), t.txid]);
            cap.extend([body.fee_cap, t.sighash]);
        }
        let hash = |tag: &str, arity: usize, input: &[Word]| {
            let mut out = Vec::with_capacity(input.len() / arity);
            Tag::new(tag).hash_rows(arity, input, &mut out);
            out
        };
        let (action, approval) = (hash("dg", 4, &action), hash("au", 2, &approval));
        let (fee, cap) = (hash("fee", 6, &fee), hash("af", 2, &cap));
        let mut roots = Vec::new();
        let mut next = 0;
        for (i, body) in bodies.iter().enumerate() {
            let n = body.rk.len() / 32;
            roots.clear();
            roots.extend_from_slice(&action[next..next + n]);
            roots.extend_from_slice(&approval[next..next + n]);
            roots.extend([fee[i], cap[i]]);
            next += n;
            self.names.add(&roots).then_some(())?;
        }
        let bundle_words = hash("wd", 1, &self.names.take(ACT));
        self.names.add(&bundle_words).then_some(())?;
        Some(self.names.take(WD)[0])
    }

    /// Rule 7.
    fn file(&mut self, words: &[Word]) -> Result<(), Refusal> {
        let clock = Instant::now();
        let before = self.current.words().len();
        let hashes: Vec<u64> = words.iter().map(|w| self.scatter.hash(w)).collect();
        for (i, (w, &hash)) in words.iter().zip(&hashes).enumerate() {
            if let Some(&later) = hashes.get(i + AHEAD) {
                self.previous.prefetch(later);
                self.current.prefetch(later);
            }
            if self.previous.contains(w, hash) || !self.current.insert(w, hash) {
                self.current.truncate(before);
                return Err(Refusal::Window);
            }
        }
        self.times.window += clock.elapsed().as_secs_f64();
        Ok(())
    }

    /// Rule 8, and the end of an epoch.
    fn advance(&mut self, block: &[Stamp]) {
        let clock = Instant::now();
        let epoch = self.epoch();
        if !block.is_empty() {
            self.positions.push(self.anchor);
            for stamp in block {
                self.anchor = Tag::new("st").hash(&[self.anchor, nw(epoch), stamp.name]);
                self.positions.push(self.anchor);
            }
            self.anchor = Tag::new("zb").hash(&[self.positions.root()]);
            self.known.insert(self.anchor, epoch);
        }
        self.height += 1;
        self.times.anchors += clock.elapsed().as_secs_f64();
        if self.height % EPOCH == 0 {
            self.close(epoch);
        }
    }

    /// Drops the older epoch, and sorts the one that ends.
    fn close(&mut self, epoch: u64) {
        let clock = Instant::now();
        let fresh = Self::empty_set(self.scatter, self.expected);
        self.previous = std::mem::replace(&mut self.current, fresh);
        let mut sorter = EpochSort::new(self.previous.words().len());
        sorter.push(self.previous.words());
        let root = prime_tree::build(&mut sorter, &[]).root;
        self.entry = shut(&self.entry, epoch, &root, &self.anchor);
        self.anchor = self.entry;
        self.positions = Tr::of("ys", DS, vec![]);
        self.known.retain(|_, e| *e == epoch);
        self.known.insert(self.entry, epoch + 1);
        self.times.trees += clock.elapsed().as_secs_f64();
    }
}
