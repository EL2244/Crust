//! Transactions and blocks, and their digests (K5, W5, X1 to X3, T3).
use crate::b2::{self, B2};
use crate::check::Checked;
use crate::coin::{Record, COINBASE, OUTPUT};
use crate::notes::{self, Kind, Link};
use crate::word::{sorted, Word, ZERO};

/// A lock below this number is a height, and any other is a time in seconds.
pub const LOCK_TIME_FROM: u32 = 500_000_000;

/// A transparent input. The coinbase's input has no record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub id: Word,
    pub record: Option<Record>,
}

impl Input {
    /// The kind, amount and owner word that the input states.
    pub fn stated(&self) -> (u8, u64, Word) {
        self.record.as_ref().map_or((COINBASE, 0, ZERO), |r| (OUTPUT, r.amount, r.owner()))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Output {
    pub owner: Word,
    pub value: u64,
}

/// X1: the part of a bundle that the txid covers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    pub vbal: i64,
    pub rks: Vec<Word>,
    pub fcw: Word,
    pub memo: Vec<u8>,
}

/// X1: a body. The pairs, the fee and the fee change belong to one proved version of the transaction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Body {
    pub effects: Effects,
    pub pairs: Vec<[Word; 2]>,
    pub fee: u64,
    pub change: Word,
}

/// X1: a stamp part.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StampPart {
    pub anchor: Word,
    pub ct: Word,
    pub guests: Vec<Word>,
    pub proof: Vec<u8>,
}

/// A bundle, stamped or stripped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bundle {
    pub body: Body,
    pub stamp: Option<StampPart>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tx {
    pub format: u32,
    pub network: u32,
    pub branch: u32,
    pub lock: u32,
    pub expiry: u32,
    pub inputs: Vec<Input>,
    pub outputs: Vec<Output>,
    pub bundle: Option<Bundle>,
}

/// Hashers for the lists under the txid and the sighash, for a reader that sees a transaction in pieces.
pub mod stream {
    use super::*;

    /// Takes each input's id as a word.
    pub fn ids(count: usize) -> B2 {
        B2::list("ids", count)
    }

    /// Takes each output as its owner word and its value.
    pub fn outputs(count: usize) -> B2 {
        B2::list("outputs", count)
    }

    /// Takes each `rk` as a word.
    pub fn rks(count: usize) -> B2 {
        B2::list("rks", count)
    }

    /// Takes the memo through `piece`.
    pub fn memo(len: usize) -> B2 {
        let mut h = B2::new("memo");
        h.begin_bytes(len);
        h
    }

    /// Takes each input as its kind, amount and owner word.
    pub fn spent(count: usize) -> B2 {
        B2::list("spent", count)
    }

    pub fn bundle(rks: &Word, vbal: i64, fcw: &Word, memo: &Word) -> Word {
        B2::new("bundle").word(rks).signed(vbal).word(fcw).word(memo).finish()
    }

    pub fn no_bundle() -> Word {
        B2::new("bundle").finish()
    }

    /// `head` is format, network, branch, lock and expiry.
    pub fn txid(head: [u32; 5], ids: &Word, outputs: &Word, bundle: &Word) -> Word {
        let mut h = B2::new("txid");
        for x in head {
            h.int(x as u64);
        }
        h.word(ids).word(outputs).word(bundle).finish()
    }

    pub fn sighash(txid: &Word, spent: &Word) -> Word {
        B2::new("sighash").word(txid).word(spent).finish()
    }
}

impl Effects {
    /// The bundle commitment.
    pub fn commitment(&self) -> Word {
        let mut rks = stream::rks(self.rks.len());
        for rk in &self.rks {
            rks.word(rk);
        }
        let memo = stream::memo(self.memo.len()).piece(&self.memo).finish();
        stream::bundle(&rks.finish(), self.vbal, &self.fcw, &memo)
    }
}

impl Body {
    /// The words of the pairs, and the fee change.
    pub fn tachygrams(&self) -> impl Iterator<Item = Word> + '_ {
        self.pairs.iter().flatten().copied().chain([self.change])
    }

    /// What the bundle takes from the pool counter.
    pub fn taken(&self) -> i128 {
        self.effects.vbal as i128 + self.fee as i128
    }

    /// The roots of actions and of the fee (K9, K10).
    pub fn value_roots(&self, tx: &Word, e: u64) -> Vec<Word> {
        let x = &self.effects;
        let actions = x.rks.iter().zip(&self.pairs).map(|(rk, pair)| notes::action_root(rk, tx, pair));
        actions.chain([notes::fee_root(&x.fcw, self.fee, &self.change, x.vbal, e, tx)]).collect()
    }

    /// The approval roots (K11).
    pub fn approval_roots(&self, m: &Word) -> Vec<Word> {
        let x = &self.effects;
        let actions = x.rks.iter().map(|rk| notes::approval_root(Link::Rk, rk, m));
        actions.chain([notes::approval_root(Link::Fcw, &x.fcw, m)]).collect()
    }

    /// All roots, in ascending order.
    pub fn roots(&self, tx: &Word, m: &Word, e: u64) -> Vec<Word> {
        sorted([self.value_roots(tx, e), self.approval_roots(m)].concat())
    }

    /// The bundle word (K12) at anchor epoch `e`.
    pub fn word(&self, tx: &Word, m: &Word, e: u64) -> Checked<Word> {
        Ok(notes::bundle_word(&notes::name("C5.roots", Kind::Act, &self.roots(tx, m, e))?))
    }
}

impl Tx {
    pub fn body(&self) -> Option<&Body> {
        self.bundle.as_ref().map(|b| &b.body)
    }

    pub fn stamp(&self) -> Option<&StampPart> {
        self.bundle.as_ref().and_then(|b| b.stamp.as_ref())
    }

    pub fn is_stripped(&self) -> bool {
        self.bundle.as_ref().is_some_and(|b| b.stamp.is_none())
    }

    /// Whether some input names an id of the coinbase's kind.
    pub fn is_coinbase(&self) -> bool {
        self.inputs.iter().any(|i| i.record.is_none())
    }

    pub fn actions(&self) -> usize {
        self.body().map_or(0, |b| b.effects.rks.len())
    }

    /// `vBal + fee`, or 0 with no bundle.
    pub fn taken(&self) -> i128 {
        self.body().map_or(0, Body::taken)
    }

    pub fn input_sum(&self) -> i128 {
        self.inputs.iter().map(|i| i.stated().1 as i128).sum()
    }

    pub fn output_sum(&self) -> i128 {
        self.outputs.iter().map(|o| o.value as i128).sum()
    }

    /// T6: inputs plus `vBal + fee`, less outputs.
    pub fn balance(&self) -> i128 {
        self.input_sum() + self.taken() - self.output_sum()
    }

    pub fn txid(&self) -> Word {
        let mut ids = stream::ids(self.inputs.len());
        for i in &self.inputs {
            ids.word(&i.id);
        }
        let mut outputs = stream::outputs(self.outputs.len());
        for o in &self.outputs {
            outputs.word(&o.owner).int(o.value);
        }
        let bundle = self.body().map_or_else(stream::no_bundle, |b| b.effects.commitment());
        let head = [self.format, self.network, self.branch, self.lock, self.expiry];
        stream::txid(head, &ids.finish(), &outputs.finish(), &bundle)
    }

    /// The sighash `m`, given the txid.
    pub fn sighash(&self, txid: &Word) -> Word {
        let mut spent = stream::spent(self.inputs.len());
        for i in &self.inputs {
            let (kind, amount, owner) = i.stated();
            spent.int(kind as u64).int(amount).word(&owner);
        }
        stream::sighash(txid, &spent.finish())
    }

    /// X2: the digest of the records, the pairs, the fee, the fee change and the stamp part.
    pub fn auth_digest(&self) -> Word {
        let mut records = B2::list("records", self.inputs.len());
        for i in &self.inputs {
            records.bytes(&crate::wire::record_bytes(i));
        }
        let mut h = B2::new("auth");
        h.word(&records.finish());
        if let Some(b) = self.body() {
            h.word(&b2::words("pairs", b.pairs.as_flattened())).int(b.fee).word(&b.change);
        }
        if let Some(s) = self.stamp() {
            let proof = B2::new("proof").bytes(&s.proof).finish();
            h.word(&s.anchor).word(&s.ct).word(&b2::words("guests", &s.guests)).word(&proof);
        }
        h.finish()
    }

    /// U6: the fee units that the design's prices assume. The divisor is 1,300 with ML-KEM-768 and 1,800 with ML-KEM-1024.
    pub fn fee_units(&self, memo_divisor: usize) -> usize {
        let memo = self.body().map_or(0, |b| b.effects.memo.len());
        2.max(self.actions().saturating_sub(2)).max(memo.div_ceil(memo_divisor)) + 5 * self.inputs.len()
    }
}

/// A block header. Proof of work and the choice between forks are outside the rules.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Header {
    pub previous: Word,
    pub txid_root: Word,
    pub auth_root: Word,
    /// X3: the anchor after block `h - HOLD`.
    pub anchor: Word,
    pub time: u32,
}

impl Header {
    pub fn id(&self) -> Word {
        let mut h = B2::new("header");
        h.word(&self.previous).word(&self.txid_root).word(&self.auth_root).word(&self.anchor);
        h.int(self.time as u64).finish()
    }
}

pub fn txid_root(txids: &[Word]) -> Word {
    b2::merkle("txids", txids)
}

pub fn auth_root(txs: &[Tx]) -> Word {
    b2::merkle("auths", &txs.iter().map(Tx::auth_digest).collect::<Vec<_>>())
}

/// A block as it travels: the header, and the serialized count and transactions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub header: Header,
    pub bytes: Vec<u8>,
}
