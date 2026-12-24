//! The mempool (U5, C8a). An upload is a transaction with no bundle, or a stamp with a mergeable proof and the
//! transactions that it covers, serialized as a block is.
use crate::check::{active, need, Checked};
use crate::params::DEEP;
use crate::proof::{Form, ProofCheck};
use crate::tx::Body;
use crate::validator::{Seen, Validator};
use crate::wire;
use crate::word::Word;
use std::collections::HashSet;

#[derive(Clone, Default)]
pub struct Mempool {
    uploads: Vec<Vec<Seen>>,
    /// Uploads that the chain refuses, with the height at which it first did.
    aside: Vec<(u32, Vec<Seen>)>,
    tachygrams: HashSet<Word>,
    rks: HashSet<Word>,
    fees: HashSet<(Word, u64)>,
    ids: HashSet<Word>,
    txids: HashSet<Word>,
}

fn bodies(txs: &[Seen]) -> impl Iterator<Item = &Body> {
    txs.iter().filter_map(|t| t.tx.body())
}

/// What a miner gains from an upload.
fn worth(txs: &[Seen]) -> i128 {
    if active("C8a.rank") {
        txs.iter().map(|t| t.tx.balance()).sum()
    } else {
        bodies(txs).map(|b| b.fee as i128).sum()
    }
}

impl Mempool {
    /// Tests an upload for the next block. The tests that need no proof come first.
    pub fn admit<V: ProofCheck + Clone>(&mut self, chain: &mut Validator<V>, bytes: &[u8]) -> Checked<()> {
        let txs: Vec<Seen> = wire::parse_block(bytes)?.into_iter().map(Seen::new).collect();
        let covers = Validator::<V>::check_cover(&txs)?;
        need("U5.upload", covers.first().map_or(1, Vec::len) == txs.len())?;
        need("U5.txid", !txs.iter().any(|t| self.txids.contains(&t.txid)))?;
        need("U5.id", !txs.iter().flat_map(|t| &t.tx.inputs).any(|i| self.ids.contains(&i.id)))?;
        need("U5.tachygram", !bodies(&txs).flat_map(Body::tachygrams).any(|w| self.tachygrams.contains(&w)))?;
        need("U5.rk", !bodies(&txs).flat_map(|b| &b.effects.rks).any(|rk| self.rks.contains(rk)))?;
        need("U5.fcw-fee", !bodies(&txs).any(|b| self.fees.contains(&(b.effects.fcw, b.fee))))?;
        chain.check_inputs(&txs)?;
        chain.check_window(&txs)?;
        for t in &txs {
            chain.check_tx(t, false)?;
        }
        for cover in covers {
            chain.check_stamp(&txs, cover, Form::Mergeable)?;
        }
        self.insert(txs);
        Ok(())
    }

    fn insert(&mut self, txs: Vec<Seen>) {
        self.txids.extend(txs.iter().map(|t| t.txid));
        self.ids.extend(txs.iter().flat_map(|t| &t.tx.inputs).map(|i| i.id));
        self.tachygrams.extend(bodies(&txs).flat_map(Body::tachygrams));
        self.rks.extend(bodies(&txs).flat_map(|b| &b.effects.rks));
        self.fees.extend(bodies(&txs).map(|b| (b.effects.fcw, b.fee)));
        self.uploads.push(txs);
    }

    /// The uploads, the most valuable first.
    pub fn ranked(&self) -> Vec<&[Seen]> {
        let mut l: Vec<&[Seen]> = self.uploads.iter().map(Vec::as_slice).collect();
        l.sort_by_key(|txs| -worth(txs));
        l
    }

    /// Tests every upload again after the chain has changed. One that fails, as a mined one does, is set aside for
    /// `DEEP` blocks, and returns with its mergeable proof if a reorganization lets it (U1).
    pub fn refresh<V: ProofCheck + Clone>(&mut self, chain: &mut Validator<V>) {
        let (old, now) = (std::mem::take(self), chain.height());
        for (since, txs) in old.uploads.into_iter().map(|txs| (now, txs)).chain(old.aside) {
            let bytes = wire::block_bytes(&txs.iter().map(|t| t.tx.clone()).collect::<Vec<_>>());
            if self.admit(chain, &bytes).is_err() && now <= since + DEEP {
                self.aside.push((since, txs));
            }
        }
    }

    pub fn len(&self) -> usize {
        self.uploads.len()
    }

    pub fn is_empty(&self) -> bool {
        self.uploads.is_empty()
    }
}
