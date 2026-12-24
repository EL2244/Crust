//! Signing that tells a signer's caller under which commitment hashes it has released.
use super::Approval;
use super::ENTRY;
use super::MOST_ENTRIES;
use super::NEXT;
use super::Party;
use super::STACK;
use crate::Abort;

/// The commitment hash c_tilde, with which a signature begins.
pub type CTilde = [u8; 48];

impl Party {
    /// The commitment hash of the attempt that the first entry names, if it asks for the step after the nonce.
    fn due(&self, bytes: &[u8]) -> Option<CTilde> {
        if bytes.len() < ENTRY || bytes[0] != NEXT {
            return None;
        }
        let at = self.pool.attempt(&bytes[1..9], bytes[9] as usize)?;
        let Some(f) = &self.pool.attempts[at].flight else { return None };
        if f.sent <= self.share.group.profile.stages {
            return None;
        }
        let mut out = [0; 48];
        out.copy_from_slice(&f.view.c_tilde[..48]);
        Some(out)
    }

    /// As entry, and it notes a release.
    fn entry_told(
        &mut self,
        approval: &Approval,
        bytes: &[u8],
        out: &mut Vec<u8>,
        told: &mut Vec<CTilde>,
    ) -> Result<usize, Abort> {
        let due = self.due(bytes);
        let read = self.entry(approval, bytes, out)?;
        if let Some(hash) = due {
            told.push(hash);
        }
        Ok(read)
    }

    /// As sign. It also gives the c_tilde of each release in the answer, in order, from which the caller forms its word
    /// on a release. A refusal sends nothing and tells nothing.
    pub fn sign_and_tell(
        &mut self,
        approval: &Approval,
        entries: &[u8],
    ) -> Result<(Vec<u8>, Vec<CTilde>), Abort> {
        ct::wiped!(STACK, {
            let (mut out, mut told, mut at, mut count, mut state) = (Vec::new(), Vec::new(), 0, 0, Ok(()));
            if approval.kid != self.share.group.kid || approval.tr != self.share.group.tr {
                state = Err(Abort::Order);
            }
            while state.is_ok() && at < entries.len() {
                match self.entry_told(approval, &entries[at..], &mut out, &mut told) {
                    Ok(read) => at += read,
                    Err(why) => state = Err(why),
                }
                count += 1;
                if state.is_ok() && count == MOST_ENTRIES && at < entries.len() {
                    state = Err(Abort::Malformed);
                }
            }
            match state {
                Ok(()) => Ok((out, told)),
                Err(why) => {
                    self.pool.close_flights();
                    Err(why)
                }
            }
        })
    }
}
