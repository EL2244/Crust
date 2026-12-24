//! Acknowledgements: each party signs the name of a key once it has stored the recovery data and recovered from them,
//! and the confirmed data join these signatures to the recovery data. A group should use a key only when all N exist.
use crate::Abort;
use crate::Key;
use crate::Party;
use crate::describe::identity_sign;
use crate::describe::identity_verify;
use crate::group::Checked;
use crate::group::Group;
use crate::group::check_for;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::SIGNATURE;
use crate::session::Signer;
use crate::wipe::same;

/// The head of confirmed data.
const HEAD: [u8; 11] = *b"rime/record";

impl Signer {
    /// The acknowledgement of this key, with 32 fresh bytes. The caller has stored the recovery data from which this
    /// party recovered. A repaired device has no identity key in the description, so its signature counts for nothing.
    pub fn acknowledge(&self, fresh: &Key) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, { identity_sign(&self.seed.0, b"ack", &self.g.gid, fresh) })
    }
}

/// Whether party j's acknowledgement, at its place in the joined list, verifies.
fn acknowledged(c: &Checked, acks: &[u8], j: Party) -> bool {
    let at = SIGNATURE * (usize::from(j) - 1);
    identity_verify(c.description.key(j), b"ack", &c.g.gid, &acks[at..at + SIGNATURE])
}
/// The least party whose acknowledgement fails, or 0, in a list of n signatures.
fn first_failed(c: &Checked, acks: &[u8], n: Party) -> Party {
    let mut failed = 0;
    for j in 1..n + 1 {
        if failed == 0 && !acknowledged(c, acks, j) {
            failed = j;
        }
    }
    failed
}
/// Tests the joined acknowledgements of all parties. One that fails names nobody, since anyone can change its bytes.
fn test(c: &Checked, acks: &[u8]) -> Result<(), Abort> {
    if acks.len() != SIGNATURE * usize::from(c.g.row.n) {
        return Err(Abort::Malformed);
    }
    let failed = first_failed(c, acks, c.g.row.n);
    if failed == 0 { Ok(()) } else { Err(Abort::Nobody) }
}
/// The first party whose acknowledgement has another length, or 0.
fn first_odd(acks: &[Vec<u8>]) -> Party {
    let mut odd = 0;
    for m in 0..acks.len() {
        if odd == 0 && acks[m].len() != SIGNATURE {
            odd = m as Party + 1;
        }
    }
    odd
}
fn joined(acks: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for m in 0..acks.len() {
        out.extend_from_slice(&acks[m]);
    }
    out
}

/// The confirmed data, from recovery data of the trusted description and the acknowledgements of all parties in order.
pub fn confirm(description: &[u8], data: &[u8], acks: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    let c = check_for(description, data)?;
    if acks.len() != usize::from(c.g.row.n) {
        return Err(Abort::Refused);
    }
    let odd = first_odd(acks);
    if odd != 0 {
        return Err(Abort::Nobody);
    }
    let all = joined(acks);
    test(&c, &all)?;
    Ok(join(&join(&join(&HEAD, &(data.len() as u32).to_le_bytes()), data), &all))
}

/// The group of valid confirmed data: Check accepts, the description is the trusted one and each acknowledgement
/// verifies. Validity alone does not select the key in use, so the caller also compares gid.
pub fn check_confirmed(description: &[u8], confirmed: &[u8]) -> Result<Group, Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let head: [u8; 11] = r.array(confirmed)?;
    if !same(&head, &HEAD) {
        return Err(Abort::Malformed);
    }
    let len = u32::from_le_bytes(r.array(confirmed)?) as usize;
    let c = check_for(description, &r.take(confirmed, len)?)?;
    test(&c, &r.rest(confirmed)?)?;
    Ok(c.g)
}
