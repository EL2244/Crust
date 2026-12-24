//! The approver for range keys under a root key, in the two formats of the crate nilas-root.
use crate::card::check;
use crate::{Abort, Group};
use nilas::certificate::Certified;
use nilas_root::{Policy, plain, x509};

/// What stands before a party of the root. It holds no secret. Its domain, list, policy and clock must be authentic.
pub struct Approver {
    group: Group,
    policy: Policy,
}

impl Approver {
    /// An approver for keys of this member list in the deployment of this domain. No request chooses either.
    pub fn new(domain: &[u8; 32], list: &[u8], policy: Policy) -> Result<Approver, Abort> {
        Ok(Approver { group: Group::new(domain, list)?, policy })
    }

    /// Tests the card on the held list and domain, and then the policy.
    fn passed(&self, card: &[u8], now: u64) -> Result<Certified, Abort> {
        let key = check(&self.group, card)?;
        if !self.policy.allows(&key.terms, now) {
            return Err(Abort::Terms);
        }
        Ok(Certified { list: self.group.list.hash, signers: Vec::new(), pk: key.pk, terms: key.terms })
    }

    /// The string to approve under [plain::RANGE_KEYS]. It is the string for which the parties vouched.
    pub fn plain(&self, card: &[u8], now: u64) -> Result<Vec<u8>, Abort> {
        Ok(plain::string(&self.passed(card, now)?))
    }

    /// The string to approve under the empty context. The format reads dates as seconds. The call does not test the
    /// unit, so the caller uses it only for a list whose dates are seconds.
    pub fn x509(&self, root: &x509::Anchor, card: &[u8], now: u64) -> Result<Vec<u8>, Abort> {
        match x509::range_keys_string(root, &self.passed(card, now)?) {
            Ok(string) => Ok(string),
            Err(_) => Err(Abort::Terms),
        }
    }
}
