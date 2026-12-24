//! The scan: rules 7 and 8 of the memo standard.
use crate::account::{shown_index, Account, KeySet};
use crate::host::Owned;
use crate::kem::SecretKey;
use crate::memo::{self, Coins, Opened, Version};
use crate::net::Mined;
use crate::prf::blind;
use prime_ledger::check::need;
use prime_ledger::notes::{self, FeeNote, Note};
use prime_ledger::word::Word;
use std::collections::HashSet;

/// An account with the KEM keys of every set that a branch has used.
pub struct Reader {
    pub account: Account,
    keys: Vec<(KeySet, Vec<SecretKey>)>,
}

/// What the scan finds in one transaction.
#[derive(Clone, Debug, Default)]
pub struct Found {
    pub incoming: Vec<(Owned, Vec<u8>)>,
    pub change: Option<Owned>,
    pub fee_change: Option<Owned>,
    /// With folded change, the part of the fee note above its cap.
    pub folded: u64,
    pub approved: bool,
}

fn holds(name: &'static str, ok: bool) -> bool {
    need(name, ok).is_ok()
}

/// The nonce and the entries of a memo of this version.
fn split<'a>(t: &'a Mined, version: &Version) -> Option<([u8; 16], Vec<&'a [u8]>)> {
    let memo = &t.tx.body()?.effects.memo;
    if memo.len() < memo::HEAD || memo[0] != version.number {
        return None;
    }
    let count = memo::count(t.tx.actions(), !t.tx.inputs.is_empty());
    let fits = |l: &usize| (memo::MIN_TEXT..=memo::MAX_TEXT).contains(l) && count <= memo::MAX_ENTRIES;
    let text_len = version.text_len(memo.len(), count).filter(fits);
    let entries = text_len.map_or(vec![], |l| memo[memo::HEAD..].chunks(version.entry_len(l)).collect());
    Some((memo[1..17].try_into().unwrap(), entries))
}

impl Reader {
    pub fn new(account: Account, versions: &[Version]) -> Reader {
        let mut keys: Vec<(KeySet, Vec<SecretKey>)> = vec![];
        for v in versions {
            if keys.iter().all(|k| k.0 != v.keys) {
                keys.push((v.keys, (0..v.keys.g).map(|i| account.kem_key(v.keys, i)).collect()));
            }
        }
        Reader { account, keys }
    }

    /// `version` is the memo version of the transaction's branch.
    pub fn scan(&self, t: &Mined, version: &Version) -> Found {
        let Some((z, entries)) = split(t, version) else { return Found::default() };
        let words: HashSet<Word> = t.tx.body().unwrap().tachygrams().collect();
        let mut found = self.own(t, version, z, &words);
        for entry in entries {
            found.incoming.extend(self.incoming(t, version.keys, &z, entry, &words));
        }
        found
    }

    /// Rule 7.
    fn incoming(
        &self,
        t: &Mined,
        set: KeySet,
        z: &[u8; 16],
        entry: &[u8],
        words: &HashSet<Word>,
    ) -> Vec<(Owned, Vec<u8>)> {
        let (ct, rest) = entry.split_at(set.kem.ciphertext_len());
        let keys = &self.keys.iter().find(|k| k.0 == set).unwrap().1;
        let mut out = vec![];
        for (i, key) in keys.iter().enumerate() {
            let trial = key.trial(ct);
            let ke = memo::entry_key(&trial, ct, z);
            if memo::selector(&ke) != rest[..2] || !holds("7.decapsulate", key.decapsulate(ct).is_some()) {
                continue;
            }
            let j = memo::unmask_j(&ke, rest);
            let index = shown_index(set, &j);
            let pk = self.account.keys(&index).pk;
            let opened = memo::unmask_box(&ke, &pk, rest);
            let note = Note { pk, v: opened.v, rcm: opened.rcm, psi: t.txid };
            if holds("7.key-number", self.account.kem_number(set, &j) as usize == i)
                && holds("7.box", opened.pk == pk)
                && holds("7.published", words.contains(&note.cm()))
            {
                out.push((Owned { note, index }, opened.text));
            }
        }
        out
    }

    /// Rule 8.
    fn own(&self, t: &Mined, version: &Version, z: [u8; 16], words: &HashSet<Word>) -> Found {
        let (body, coins) = (t.tx.body().unwrap(), Coins::new(&self.account, z));
        let mut found = Found::default();
        if body.effects.memo[17..20] != coins.mark() {
            return found;
        }
        let (y, feemax) = coins.record(&body.effects.memo);
        let index = coins.index();
        let pk = self.account.keys(&index).pk;
        let w = if version.folded { y } else { feemax };
        let fee_note = FeeNote { pk, rcm: coins.fee_rcm(), w, feemax, emax: version.emax(t.tx.expiry) };
        let fee_change = fee_note.change(body.fee, t.anchor_epoch, &t.txid);
        if body.fee > w || fee_change.cm() != body.change {
            return found;
        }
        found.fee_change = Some(Owned { note: fee_change, index });
        found.folded = w.saturating_sub(feemax);
        let change = Note { pk, v: y, rcm: coins.change_rcm(), psi: t.txid };
        found.change = Some(Owned { note: change, index }).filter(|_| !version.folded && words.contains(&change.cm()));
        let mut be = blind(&coins.fee_k());
        for input in &t.tx.inputs {
            be.push(&input.id);
        }
        found.approved = fee_note.fcw(&notes::ak(&self.account.avk, &be.finish())) == body.effects.fcw;
        found
    }

    /// The payer's history: the boxes that describe notes of the transaction.
    pub fn history(&self, t: &Mined, version: &Version) -> Vec<Opened> {
        let Some((z, entries)) = split(t, version) else { return vec![] };
        let (coins, words) = (Coins::new(&self.account, z), t.tx.body().unwrap().tachygrams().collect::<HashSet<_>>());
        let made = |o: &Opened| words.contains(&Note { pk: o.pk, v: o.v, rcm: o.rcm, psi: t.txid }.cm());
        entries.into_iter().map(|e| coins.reopen(version.keys, e)).filter(made).collect()
    }
}
