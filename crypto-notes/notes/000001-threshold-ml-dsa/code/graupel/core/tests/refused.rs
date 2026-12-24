//! A list of openers with one false entry is refused before the party forms a share on any attempt, and one block
//! over its bounds stops a batch.
mod common;

use common::clear::{self, Clear};
use graupel::commit::OPENER;
use graupel::dealer::{Dealt, deal_with};
use graupel::engine::Engine;
use graupel::gate::CELLS;
use graupel::hash::Digest;
use graupel::table::Table;
use graupel::{Abort, coordinator};
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::{Ciphertext, Fractions, ROW};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

/// The engine in the clear, with a count of the statistics that it forms (a share of v needs one), and the number of
/// blocks that pass before one has no bounds.
struct Counted(Clear, AtomicUsize, AtomicUsize);

impl Engine for Counted {
    type Block = clear::Block;
    type Attempt = clear::Attempt;

    fn evaluate(&self, vectors: &[u16]) -> Self::Block {
        self.0.evaluate(vectors)
    }
    fn bounds(&self, block: &Self::Block) -> Vec<u8> {
        if self.2.fetch_sub(1, SeqCst) == 0 { Vec::new() } else { self.0.bounds(block) }
    }
    fn digest(&self, block: &Self::Block) -> Digest {
        self.0.digest(block)
    }
    fn nonce_shares(&self, block: &Self::Block, share: &[u32], first: bool) -> Fractions {
        self.0.nonce_shares(block, share, first)
    }
    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt {
        self.0.attempt(block, k)
    }
    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext {
        self.1.fetch_add(1, SeqCst);
        self.0.statistic(attempt, c, e)
    }
    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext {
        self.0.reject_bit(attempt, refused)
    }
    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS] {
        self.0.lock_products(delta, reject, first)
    }
}

fn key() -> (Dealt, Table<Counted>) {
    let dealt = deal_with(2, 3, &fixed("graupel/refused key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let counted = |clear| Counted(clear, AtomicUsize::new(0), AtomicUsize::new(usize::MAX));
    let table = Table::load_with(&dealt.table, |reader| Clear::load(reader).map(counted)).unwrap();
    (dealt, table)
}

#[test]
fn each_block_of_a_batch_keeps_its_bounds() {
    let (dealt, table) = key();
    for (passing, refused) in [(0, true), (1, true), (usize::MAX, false)] {
        table.engine().2.store(passing, SeqCst);
        let seeds = Seeds::Fixed("graupel/refused");
        let end = common::prepare(&mut Meter::new(3), &dealt, &table, &[1, 3], 2, seeds, 0).err();
        assert_eq!(end.is_some_and(|why| why.contains("NoiseTooLarge")), refused);
    }
}

#[test]
fn a_false_opener_on_any_attempt_stops_all_shares() {
    let (dealt, table) = key();
    // The other signer's opener of the first, second or third attempt is false. The twin changes none.
    for false_at in [None, Some(0), Some(1), Some(2)] {
        let seeds = Seeds::Fixed("graupel/refused");
        let prepared = common::prepare(&mut Meter::new(3), &dealt, &table, &[1, 3], 1, seeds, 0).unwrap();
        let (requested, request): (coordinator::Requested, _) =
            prepared.coordinator.request(&[0, 1, 2], b"", b"m").unwrap();
        let approval = common::approve(&prepared.parties[0], b"", b"m");
        let (mut states, replies): (Vec<_>, Vec<_>) =
            prepared.parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
        let mut openers = requested.list_openers(&replies).unwrap().1;
        if let Some(at) = false_at {
            openers[OPENER * (3 + at)] ^= 1;
        }
        table.engine().1.store(0, SeqCst);
        let abort = states.remove(0).share_statistic(&table, &openers).err();
        let due = if false_at.is_some() { (Some(Abort::BadOpening), 0) } else { (None, 3) };
        assert_eq!((abort, table.engine().1.load(SeqCst)), due, "{false_at:?}");
    }
}
