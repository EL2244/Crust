//! The prover of an inner proof on unregistered slots (unregistered-keys.md, sections 4 and 5).

use super::super::key_table::OwnKeys;
use super::*;
use crate::boolean::field::E;
use crate::boolean::wide;

/// An entry of an inner proof on unregistered slots.
#[derive(Clone, Copy)]
pub struct Entry<'a> {
    /// The key.
    pub pk: &'a [u8; crate::lattice::set::PK_BYTES],
    /// mu = H(tr || M', 64).
    pub mu: &'a [u8; 64],
    /// The signature.
    pub sig: &'a [u8; crate::lattice::set::SIG_BYTES],
}
/// The inner proof of these entries, in the list's order, under the list's salt (chains): the digest words,
/// then the proof's words. digest is md, which names the entries. Err(j): entry j cannot be proved.
pub(crate) fn prove_any_keys(
    s: &InnerSystem,
    chains: &Salt,
    table: &KeyTable,
    entries: &[Entry],
    digest: &[u64],
    salt: [u64; SALT],
) -> Result<Vec<u64>, usize> {
    let (n, su, l) = (s.p.log_keys, &s.setup, &s.layout);
    let slot = su.prep.wide.as_ref().expect("a class of wide slots");
    let cnt = digest::SPARE + entries.len();
    assert!(table.p == s.p && !entries.is_empty() && cnt <= 1 << n);
    let rows: Vec<wide::Row> = entries.par_iter().map(|x| wide::row(x.pk, x.mu)).collect();
    let signatures = || {
        let make = |d: &[digest::Digits]| {
            digest::digest_sums(|j, pi, t| table.row(digest::SPARE + j, pi, ring_check::NP + t), d)
        };
        let own = OwnKeys::new(table, &entries.iter().map(|x| x.pk).collect::<Vec<_>>());
        let (sigs, mus): (Vec<_>, Vec<_>) = entries.iter().map(|x| (x.sig, *x.mu)).unzip();
        let log_words = slot.sig.log_words();
        let mut sig =
            Witness { log_words, data: Buf::pooled_zeroed(1 << (n + log_words)), ..Witness::new(n, 0) };
        let digested = witness::build_any(&own.keys, &make, &sigs, &mus, &slot.sig, l, &mut sig);
        (own, sig, digested)
    };
    let blocks = || wide::Blocks::new(slot, n, &rows, digest::SPARE);
    // The signature circuit's words take several short steps, so the block circuits' words are filled beside
    // them.
    let ((own, sig, digested), blocks) = rayon::join(signatures, blocks);
    let mut digested = digested?;
    // The plane block holds mu in tr's place, and no equation of the ring check reads it.
    digested.slots.iter_mut().for_each(|x| x.tr = [0; 256]);
    let w = blocks.map_err(|j| j.checked_sub(digest::SPARE).unwrap_or(usize::MAX))?.with(&sig);
    let words = digest::words(&sig, l);
    let mut stmt = [&s.stmt_prefix()[..], &table.com_words(), &[cnt as u64], digest].concat();
    stmt.resize(stmt.len() + s.pad(0, stmt.len()), 0);
    stmt.extend(&words);
    let inst = Instance {
        key_table: &own,
        signers: (digest::SPARE..cnt).collect(),
        slots: digested.slots,
        digits: digested.digits,
        quot: digested.quot,
    };
    let value = |cs: &[E], cw: &[E]| wide::value(&rows, digest::SPARE, cs, cw);
    let links = |ses: &mut ProverSession, lo: &link::Out| {
        let lane = lo.a.as_ref().expect("the link reads the slots' keys");
        wide::prover_links(&mut ses.tr, &mut ses.links, &w, [&lo.l, lane], &words, value)
    };
    let lane = &w.data[wide::LINKS[2].0 << n..];
    let pf = rounds(s, chains, &w, [&sig.data[l.plane_base << n..], lane], &stmt, salt, &inst, &[], links);
    Ok([words, pf].concat())
}

#[cfg(all(test, feature = "wide", not(feature = "module")))]
mod cheats;
