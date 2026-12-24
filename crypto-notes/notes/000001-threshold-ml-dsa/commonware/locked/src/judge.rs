//! Which votes and certificates pass, and in which form a vote is cast.

use crate::ext::{Checks, Keys};
use crate::forms::{Certificate, PLAIN, SALTED, SIGNED, Vote};
use crate::held::{Held, Scope};
use bytes::Bytes;
use chain_core::{SIGNATURE, list};
use chain_scheme::{List, Signature};
use freshet::{Claim, Opened, notarization::statement};
use zeroize::Zeroizing;

pub(crate) fn signature(bytes: &[u8]) -> Option<Signature> {
    Signature::new(Bytes::copy_from_slice(bytes))
}

/// The signature in a plain vote. It is not verified.
pub(crate) fn unsigned(vote: &Vote) -> Option<Signature> {
    if vote.form() == PLAIN { signature(&vote.content(SIGNATURE)?) } else { None }
}

/// The tests of a plain vote: its form, its length and its signature.
pub(crate) fn plain<K: Keys>(keys: &K, signer: usize, body: &[u8], vote: &Vote) -> Option<Held> {
    let signed = unsigned(vote)?;
    if keys.verify(signer, body, signed.as_ref()) { Some(Held::Plain(signed)) } else { None }
}

/// The node's plain vote.
pub(crate) fn sign<K: Keys>(keys: &K, body: &[u8]) -> Option<(Vote, Held)> {
    let signed = keys.sign(body)?;
    Some((Vote::of(PLAIN, signed.as_ref(), &[]), Held::Plain(signed)))
}

/// Whether the certificate is a list of a quorum on the body.
pub(crate) fn listed<C: Checks>(checks: &C, body: &[u8], certificate: &Certificate) -> bool {
    match certificate {
        Certificate::List(list) => checks.quorum(body, list),
        _ => false,
    }
}

fn bodies(claim: &Claim, signers: &[usize]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for j in 0..signers.len() {
        out.push(claim.statement(signers[j] + 1));
    }
    out
}

impl Scope {
    fn row<K: Keys>(&self, keys: &K, message: &[u8], signer: usize, vote: &Vote) -> Option<Held> {
        let bytes = vote.content(SIGNATURE + self.session.setting.first_len())?;
        let (signed, row) = (&bytes[..SIGNATURE], &bytes[SIGNATURE..]);
        let body = statement(self.session.tab(), &row[..32], message);
        if keys.verify(signer, &body, signed) {
            Some(Held::Row(signature(signed)?, row.to_vec()))
        } else {
            None
        }
    }

    /// The tests that one vote in a covered view allows: its form, its length and its signature.
    pub fn test<K: Keys>(
        &self,
        keys: &K,
        finalize: bool,
        message: &[u8],
        signer: usize,
        body: &[u8],
        vote: &Vote,
    ) -> Option<Held> {
        let form = vote.form();
        if form == SALTED && !finalize {
            self.row(keys, message, signer, vote)
        } else if form == SIGNED && finalize && signer < self.session.setting.n {
            Some(Held::Share(vote.content(self.session.setting.second_len())?))
        } else {
            plain(keys, signer, body, vote)
        }
    }

    /// The vote with the node's share or row, or a plain vote if it has made none. A row that gets no signature is
    /// wiped.
    pub fn cast<K: Keys>(
        &self,
        keys: &K,
        finalize: bool,
        message: &[u8],
        body: &[u8],
        made: Option<Vec<u8>>,
    ) -> Option<(Vote, Held)> {
        let Some(made) = made else { return sign(keys, body) };
        if finalize {
            return Some((Vote::of(SIGNED, &made, &[]), Held::Share(made)));
        }
        let row = Zeroizing::new(made);
        let signed = keys.sign(&statement(self.session.tab(), &row[..32], message))?;
        Some((Vote::of(SALTED, signed.as_ref(), &row), Held::Row(signed, row.to_vec())))
    }

    /// Step V2 under the recorded table.
    fn opened<C: Checks>(
        &self,
        checks: &C,
        message: &[u8],
        list: &List,
        opened: &[u8],
    ) -> Option<(Vec<u8>, Opened)> {
        let setting = &self.session.setting;
        let mut head = self.session.tab().to_vec();
        head.extend_from_slice(opened);
        let claim = Claim::read(setting, message, &head).ok()?;
        let signers = list::signers(setting.n, setting.t, list.bytes())?;
        if checks.each(&signers, &bodies(&claim, &signers), list) {
            Some((head, claim.accept()))
        } else {
            None
        }
    }

    /// Whether a certificate in a covered view passes, and for a notarization of form 1 its head and what it opens.
    pub fn accepts<C: Checks>(
        &self,
        checks: &C,
        finalize: bool,
        message: &[u8],
        body: &[u8],
        certificate: &Certificate,
    ) -> (bool, Option<(Vec<u8>, Opened)>) {
        match certificate {
            Certificate::List(list) => (checks.quorum(body, list), None),
            Certificate::Salted(list, bytes) => {
                let opened = if finalize { None } else { self.opened(checks, message, list, bytes) };
                (opened.is_some(), opened)
            }
            Certificate::Signed(bytes) => (finalize && self.session.carded.verify(message, bytes), None),
        }
    }
}
