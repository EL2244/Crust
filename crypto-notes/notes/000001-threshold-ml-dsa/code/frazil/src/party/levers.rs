//! The index first: the List that names it, and Respond.
use super::Approval;
use super::Party;
use crate::Abort;
use crate::levers::INDEX;
use crate::profile::MOST_POSITIONS;
use crate::view;

/// Whether one of the two entries starts at this byte.
pub(super) fn answers(entries: &[u8], at: usize) -> bool {
    at < entries.len() && (entries[at] == view::INDEX_LIST || entries[at] == view::RESPOND)
}

impl Party {
    /// Takes such an entry, and gives its answer. Malformed under a key without the lever.
    pub(super) fn answer(&mut self, word: (&Option<Approval>, bool), entry: &[u8]) -> Result<Vec<u8>, Abort> {
        if !self.signer.share.group.profile.pulls(INDEX) {
            return Err(Abort::Malformed);
        }
        let out = if entry[0] == view::INDEX_LIST {
            self.index_list(word, &entry[1..])?
        } else {
            self.rest(&entry[1..])?
        };
        ct::open_slice(&out);
        Ok(out)
    }

    /// List, with the index first.
    fn index_list(&mut self, (word, waits): (&Option<Approval>, bool), b: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut out = Vec::new();
        let started = match word {
            Some(approval) => self.start((approval, waits), b, &mut out, true),
            None => Err(Abort::Order),
        };
        if started.is_err() {
            self.close_named(b);
        }
        started?;
        Ok(out)
    }

    /// Respond. The rest leaves only with the showing that Reclaim accepts, and a list that it names ends in each case.
    fn rest(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if b.len() < 10 {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.list(b) else { return Err(Abort::Used) };
        if b.len() != 11 + view::key_bytes(&self.signer.share.group.profile) || !self.lists[at].index {
            self.close(at, MOST_POSITIONS);
            return Err(Abort::Malformed);
        }
        let mut out = self.lists[at].take_rest(b[10] as usize);
        self.show(at, b[10] as usize, &b[11..])?;
        Ok(core::mem::take(&mut out))
    }
}
