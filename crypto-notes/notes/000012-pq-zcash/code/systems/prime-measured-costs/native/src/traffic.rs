//! Made-up payments and blocks for the validator.

use crate::names::Names;
use crate::sort::{Bytewise, Order};
use crate::test_words::TestWords;
use crate::validator::{Stamp, Transaction, MAX_STAMP_WORDS};
use crate::Word;
use prime_rows::gadgets::{bytes, TG};

/// Bytes of a block after its count and coinbase, of a stamped payment, and of a stripped one with its place in the
/// list of txids.
const BLOCK_BYTES: usize = 2_000_000 - 3 - 96;
const STAMPED_BYTES: usize = 489 + 107_531;
const GUEST_BYTES: usize = 489 + 32;

/// The fields of a body.
#[derive(Clone)]
pub struct Payment {
    pub balance: i64,
    pub rk: Vec<Word>,
    pub fee_cap: Word,
    pub pairs: Vec<[Word; 2]>,
    pub fee: u64,
    pub change: Word,
    pub txid: Word,
    pub sighash: Word,
}

impl Payment {
    pub fn new(source: &mut TestWords, actions: usize) -> Payment {
        let mut rk = source.words(actions);
        rk.sort_by(Bytewise::compare);
        Payment {
            balance: 0,
            rk,
            fee_cap: source.word(),
            pairs: (0..actions).map(|_| [source.word(), source.word()]).collect(),
            fee: 20,
            change: source.word(),
            txid: source.word(),
            sighash: source.word(),
        }
    }

    pub fn tachygrams(&self) -> impl Iterator<Item = Word> + '_ {
        self.pairs.as_flattened().iter().copied().chain([self.change])
    }

    /// The body on the wire, stripped of its stamp and with an empty memo.
    pub fn transaction(&self) -> Transaction {
        let mut body = vec![2];
        body.extend(self.balance.to_le_bytes());
        match self.rk.len() {
            n @ 0..253 => body.push(n as u8),
            n => body.extend([253, n as u8, (n >> 8) as u8]),
        }
        body.extend(bytes(self.rk.as_flattened()));
        body.extend(bytes(&self.fee_cap));
        body.push(0);
        body.extend(bytes(self.pairs.as_flattened().as_flattened()));
        body.extend(self.fee.to_le_bytes());
        body.extend(bytes(&self.change));
        Transaction { body, txid: self.txid, sighash: self.sighash }
    }
}

/// A stamp on these payments. Its name is 0 if their tachygrams have no canonical name.
pub fn stamp(anchor: Word, payments: &[Payment]) -> Stamp {
    let words: Vec<Word> = payments.iter().flat_map(Payment::tachygrams).collect();
    let mut names = Names::new();
    let name = if names.add(&words) { names.take(TG)[0] } else { [0; 4] };
    Stamp { anchor, name, covered: payments.iter().map(Payment::transaction).collect() }
}

/// Payments of four actions at a steady rate, and blocks at random times.
pub struct Traffic {
    source: TestWords,
    mean: f64,
    waiting: f64,
}

impl Traffic {
    /// `mean` payments arrive in the mean time between blocks.
    pub fn new(mean: usize) -> Traffic {
        Traffic { source: TestWords::new(0, 0), mean: mean as f64, waiting: 0.0 }
    }

    /// The next block: as many waiting payments as fit, in full stamps.
    pub fn block(&mut self, anchor: Word) -> Vec<Stamp> {
        let uniform = ((self.source.limb() >> 11) + 1) as f64 / (1u64 << 53) as f64;
        self.waiting -= self.mean * uniform.ln();
        let per_stamp = MAX_STAMP_WORDS / 9;
        let fits = |k: usize| (k * per_stamp).min(k + (BLOCK_BYTES - k * STAMPED_BYTES) / GUEST_BYTES);
        let count = (self.waiting as usize).min((1..18).map(fits).max().unwrap());
        self.waiting -= count as f64;
        let payments: Vec<Payment> = (0..count).map(|_| Payment::new(&mut self.source, 4)).collect();
        payments.chunks(per_stamp).map(|p| stamp(anchor, p)).collect()
    }
}
