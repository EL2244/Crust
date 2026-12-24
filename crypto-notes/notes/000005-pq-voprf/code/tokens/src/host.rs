//! When the caller answers a response with a token.

use crate::accept::secure;

/// Whether a response may be answered with a token.
pub fn answers(status: u64, redirected: bool, scheme: &[u8], host: &[u8]) -> bool {
    status == 401 && !redirected && secure(scheme, host)
}
