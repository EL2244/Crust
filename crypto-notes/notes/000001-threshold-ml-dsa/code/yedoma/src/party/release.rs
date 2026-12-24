//! Signing that tells a holder's caller under which commitment hash it has sent Release.
use super::Approval;
use super::Party;
use super::REPLY;
use crate::Abort;

/// The commitment hash c_tilde, with which a signature begins.
pub type CTilde = [u8; 48];

impl Party {
    /// The commitment hash of the present attempt of the run in work.
    fn present_hash(&self) -> Option<CTilde> {
        let Some(f) = &self.flight else { return None };
        if f.script.current >= f.script.tries.len() {
            return None;
        }
        let mut out = [0; 48];
        out.copy_from_slice(&f.script.tries[f.script.current].c_tilde[..48]);
        Some(out)
    }

    /// As sign. If the answer is Release, it also gives the c_tilde of the released attempt, from which the caller
    /// forms its word on a release.
    pub fn sign_and_tell(
        &mut self,
        approval: Option<&Approval>,
        message: &[u8],
    ) -> Result<(Vec<u8>, Option<CTilde>), Abort> {
        // The step to Release keeps the present attempt, and no other answer to a reply closes the run.
        let present = self.present_hash();
        let out = self.sign(approval, message)?;
        let released = message[0] == REPLY && self.flight.is_none();
        Ok((out, if released { present } else { None }))
    }
}
