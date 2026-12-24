//! Short-lived keys under a root key. The root is any signer under one fixed ML-DSA key, and it signs one string for
//! each short-lived key. Before an honest party of the root approves a string, its [Approver] checks all vouches on
//! the key and forms the string itself. A verifier holds the root's public key alone.
//!
//! Two formats serve: [plain], under a reserved context, and [x509], which stock path validators read.
#![forbid(unsafe_code)]

pub mod plain;
pub mod x509;

use nilas::Abort;
use nilas::certificate::{Certified, Terms, check};
use nilas::list::List;

/// Whether a party of the root may approve a message under this context with no approver. The contexts of both
/// formats are reserved. The root signs no pre-hashed message.
pub fn free(ctx: &[u8]) -> bool {
    !ctx.is_empty() && ctx.len() <= 255 && !plain::reserved(ctx)
}

/// The terms that an approver accepts.
pub struct Policy {
    /// The longest time from the first date to the last.
    pub longest: u64,
    /// How far the first date may lie from the approver's clock, either way. It bounds back-dating.
    pub skew: u64,
    /// The note equals these bytes, or they start with a dot and end a note that is a host name. Empty bytes pass only
    /// an empty note.
    pub suffix: Vec<u8>,
}

impl Policy {
    /// Whether the terms pass at this time. An approver for another kind of short-lived key calls this between its own
    /// test of the vouches and the string.
    pub fn allows(&self, terms: &Terms, now: u64) -> bool {
        let first = terms.not_before;
        let gap = first.max(now) - first.min(now);
        let (n, m) = (terms.note.len(), self.suffix.len());
        let open = n == m || (m > 0 && self.suffix[0] == b'.' && n <= 253 && x509::host_name(&terms.note));
        first <= terms.not_after
            && terms.not_after - first <= self.longest
            && gap <= self.skew
            && open
            && n >= m
            && terms.note[n - m..] == *self.suffix
    }
}

/// What stands before a party of the root. It holds no secret. Its list, policy and clock must be authentic.
pub struct Approver {
    list: List,
    policy: Policy,
}

impl Approver {
    /// An approver for keys of this member list, in which no key may stand twice.
    pub fn new(list: &[u8], policy: Policy) -> Result<Approver, Abort> {
        let list = List::decode(list)?;
        if list.distinct() { Ok(Approver { list, policy }) } else { Err(Abort::Malformed) }
    }

    /// Tests all vouches, and then the terms.
    fn passed(&self, certificate: &[u8], now: u64) -> Result<Certified, Abort> {
        let key = check(&self.list, certificate)?;
        if self.policy.allows(&key.terms, now) { Ok(key) } else { Err(Abort::Terms) }
    }

    /// The string to approve under [plain::CONTEXT], if the certificate passes.
    pub fn plain(&self, certificate: &[u8], now: u64) -> Result<Vec<u8>, Abort> {
        Ok(plain::string(&self.passed(certificate, now)?))
    }

    /// The string to approve under the empty context, if the certificate passes.
    pub fn x509(&self, root: &x509::Anchor, certificate: &[u8], now: u64) -> Result<Vec<u8>, Abort> {
        x509::string(root, &self.passed(certificate, now)?)
    }
}
