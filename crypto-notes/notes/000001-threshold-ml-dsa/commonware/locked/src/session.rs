//! The session of an epoch, and the node's own row and share.

use crate::ext::guard;
use chain_core::{
    Digest,
    committee::Committee,
    vote::{PREFIX, Proposal},
};
use commonware_utils::sync::Mutex;
use freshet::{Abort, Carded, Claim, Holding, Members, Opened, Setting, Table, members::Frame, stored};
use std::sync::Arc;
use zeroize::Zeroizing;

/// The note of the terms: the domain of the term and the epoch.
pub fn note(domain: &Digest, epoch: u64) -> Vec<u8> {
    let mut out = domain.to_vec();
    out.extend_from_slice(&epoch.to_be_bytes());
    out
}

/// The vote keys of a term, in the frame of its votes. A term with two equal keys gets no session.
pub fn members(setting: &Setting, committee: &Committee, domain: &Digest) -> Option<Members> {
    let mut keys = Vec::new();
    for i in 0..committee.size() {
        keys.extend_from_slice(&committee.members()[i].key);
    }
    let mut frame: Frame = [0; 61];
    frame[..13].copy_from_slice(PREFIX);
    frame[13..].copy_from_slice(domain);
    Members::new(setting, &frame, &keys).ok()
}

/// What the key signs behind the salt.
pub fn message(domain: &Digest, p: &Proposal) -> Vec<u8> {
    let note = note(domain, p.epoch);
    let mut out = p.view.to_be_bytes().to_vec();
    out.push(note.len() as u8);
    out.extend_from_slice(&note);
    out.extend_from_slice(&p.parent.to_be_bytes());
    out.extend_from_slice(&p.payload);
    out
}

/// The session that the chain has recorded for an epoch.
pub struct Session {
    pub(crate) setting: Setting,
    pub(crate) carded: Carded,
    pub(crate) table: Option<Arc<Table>>,
    pub(crate) holding: Option<Mutex<Holding>>,
    #[cfg(test)]
    pub(crate) faults: crate::faults::Faults,
}

fn fitting(carded: &Carded, table: Option<Arc<Table>>) -> Option<Arc<Table>> {
    let table = table?;
    if table.tab == carded.tab { Some(table) } else { None }
}

fn loaded(
    table: &Option<Arc<Table>>,
    holding: Option<(usize, Zeroizing<Vec<u8>>)>,
) -> Option<Mutex<Holding>> {
    match (table, holding) {
        (Some(table), Some((index, bytes))) => Some(guard(stored::load(table, index + 1, &bytes).ok()?)),
        _ => None,
    }
}

/// A plain vote, once it is noted.
fn plain(noted: Result<(), Abort>) -> Result<Option<Vec<u8>>, ()> {
    match noted {
        Ok(()) => Ok(None),
        Err(_) => Err(()),
    }
}

impl Session {
    /// The session of a card that the chain has recorded. The holding is in its stored form, behind the index of the
    /// node in the committee. A table that does not fit is dropped, and so is a holding of another table or member.
    pub fn new(
        setting: Setting,
        carded: Carded,
        table: Option<Arc<Table>>,
        holding: Option<(usize, Zeroizing<Vec<u8>>)>,
    ) -> Self {
        let table = fitting(&carded, table);
        let holding = loaded(&table, holding);
        Self {
            setting,
            carded,
            table,
            holding,
            #[cfg(test)]
            faults: Default::default(),
        }
    }

    /// Whether the node can vote with rows.
    pub fn holds(&self) -> bool {
        self.holding.is_some()
    }

    /// The digest of the table.
    pub fn tab(&self) -> &freshet::Digest {
        &self.carded.tab
    }

    /// The share on the head of a notarization. It is computed twice, from the head on, since a fault could show the
    /// share of the key. None stands for two refusals. Each result is wiped, also if a panic follows it.
    fn twice(
        &self,
        holding: &mut Holding,
        table: &Table,
        message: &[u8],
        head: &[u8],
        opened: &Opened,
    ) -> Result<Option<Vec<u8>>, ()> {
        let reopened = match Claim::read(&self.setting, message, head) {
            Ok(claim) => claim.accept(),
            Err(_) => return Err(()),
        };
        let vote = wiped(holding.finalize(table, message, opened));
        #[cfg(test)]
        assert!(!self.faults.panics, "a fault between the two computations");
        let again = wiped(holding.finalize(table, message, &reopened));
        #[cfg(test)]
        let again = self.faults.slip(again);
        alike(vote, again)
    }

    /// The share for a finalize vote of member index on the message of this view, or None for a plain vote. The node
    /// gives the notarization of this message, if it knows one. An error is a fault or a second vote.
    pub(crate) fn share(
        &self,
        holding: &mut Holding,
        table: &Table,
        index: usize,
        view: u64,
        message: &[u8],
        known: Option<(Vec<u8>, Opened)>,
    ) -> Result<Option<Vec<u8>>, ()> {
        if let Some((head, opened)) = known
            && holding.me() == index + 1
        {
            let share = self.twice(holding, table, message, &head, &opened)?;
            if share.is_some() {
                return Ok(share);
            }
        }
        plain(holding.pass_final(table, view))
    }
}

/// A share or row that is wiped when it is dropped, or None for a refusal.
fn wiped(made: Result<Vec<u8>, Abort>) -> Option<Zeroizing<Vec<u8>>> {
    match made {
        Ok(share) => Some(Zeroizing::new(share)),
        Err(_) => None,
    }
}

/// What two computations gave, if they agree.
fn alike(vote: Option<Zeroizing<Vec<u8>>>, again: Option<Zeroizing<Vec<u8>>>) -> Result<Option<Vec<u8>>, ()> {
    match (vote, again) {
        (Some(vote), Some(again)) => {
            if vote[..] == again[..] {
                Ok(Some(vote.to_vec()))
            } else {
                Err(())
            }
        }
        (None, None) => Ok(None),
        _ => Err(()),
    }
}

/// The row for a notarize vote of member index on the message of this view, or None for a plain vote. It is computed
/// twice, since a signed check on a false value can give a second salt. An error is a fault, a second vote or a
/// damaged record.
pub(crate) fn row(
    holding: &mut Holding,
    table: &Table,
    index: usize,
    locked: bool,
    view: u64,
    message: &[u8],
) -> Result<Option<Vec<u8>>, ()> {
    if holding.me() == index + 1 && locked && table.place(view).is_ok() {
        let row = wiped(holding.notarize(table, message));
        #[cfg(test)]
        let row = crate::faults::slip(row);
        let again = wiped(holding.notarize(table, message));
        return match alike(row, again) {
            Ok(Some(row)) => Ok(Some(row)),
            _ => Err(()),
        };
    }
    plain(holding.pass(table, view))
}
