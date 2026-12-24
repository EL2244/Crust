//! Evidence that a member voted twice.

use crate::bytes::same;
use crate::committee::Committee;
use crate::vote::{Proposal, Subject, body, message};
use crate::{Digest, ext};

/// Whether two proposals share a view and differ.
fn rivals(a: &Proposal, b: &Proposal) -> bool {
    a.epoch == b.epoch && a.view == b.view && (a.parent != b.parent || !same(&a.payload, &b.payload))
}

/// Whether no honest validator casts both votes: in one view, two notarize votes or two finalize
/// votes on different proposals, or a nullify vote and a finalize vote.
pub fn conflict(a: &Subject, b: &Subject) -> bool {
    match a {
        Subject::Notarize(p) => match b {
            Subject::Notarize(r) => rivals(p, r),
            _ => false,
        },
        Subject::Finalize(p) => match b {
            Subject::Finalize(r) => rivals(p, r),
            Subject::Nullify { epoch, view } => p.epoch == *epoch && p.view == *view,
            _ => false,
        },
        Subject::Nullify { epoch, view } => match b {
            Subject::Finalize(r) => r.epoch == *epoch && r.view == *view,
            _ => false,
        },
    }
}

/// Whether member `index` signed two conflicting votes under `domain`.
pub fn check(
    committee: &Committee,
    domain: &Digest,
    index: usize,
    first: &Subject,
    first_signature: &[u8],
    second: &Subject,
    second_signature: &[u8],
) -> bool {
    if index >= committee.size() || !conflict(first, second) {
        return false;
    }
    let key = &committee.members()[index].key;
    ext::verify(key, &message(domain, index, &body(first)), first_signature)
        && ext::verify(key, &message(domain, index, &body(second)), second_signature)
}
