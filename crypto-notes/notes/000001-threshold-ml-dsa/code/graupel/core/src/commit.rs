//! Commitments to fresh openers. hash::commit_coin and hash::commit_w form them. The values that a commitment to w
//! hides come from the same input under another label, so opening the commitment shows them.
use crate::Abort;
use crate::hash::Digest;

/// The bytes of a commitment.
pub const COMMITMENT: usize = 64;
/// The bytes of an opener.
pub const OPENER: usize = 48;

/// Whether a listed commitment is the one due.
pub fn check(due: &Digest, listed: &[u8]) -> Result<(), Abort> {
    if due[..] == *listed { Ok(()) } else { Err(Abort::BadOpening) }
}
