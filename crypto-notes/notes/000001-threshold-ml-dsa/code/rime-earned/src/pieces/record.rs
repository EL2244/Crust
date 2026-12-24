//! The record of a key, its identifier and CheckRecord.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::ext::SIGNATURE;
use crate::group::Group;
use crate::pack::digest_at;
use crate::params::Row;
use crate::pieces::describe::Description;
use crate::pieces::describe::HEAD;
use crate::pieces::labels;
use crate::pieces::ramp;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;

/// The places of the low part of t, of the salt and of the description's digest did in a record.
fn low_at(row: &Row) -> usize {
    HEAD + row.set.pk_len()
}
fn salt_at(row: &Row) -> usize {
    low_at(row) + 416 * row.k2()
}
fn origin_at(row: &Row) -> usize {
    salt_at(row) + 64
}
/// Bytes of a record.
pub(crate) fn record_len(row: &Row) -> usize {
    origin_at(row) + 64 + 64 * row.n
}
/// The record of a key with the image t, from the digests of the openings.
pub(crate) fn record(
    d: &Description,
    rho: &[u8; 32],
    t: &mut [Poly],
    salt: &Digest,
    digests: &[u8],
) -> Vec<u8> {
    let (low, mut out) = (low_at(&d.row), vec![0; salt_at(&d.row)]);
    out[..HEAD].copy_from_slice(&d.bytes[..HEAD]);
    mldsa::sign::split_public(d.row.set, rho, t, &mut out[HEAD..low]);
    for l in 0..d.row.k2() {
        mldsa::encode::pack_centred(&t[l], 4096, 13, &mut out, low + 416 * l);
    }
    out.extend_from_slice(salt);
    out.extend_from_slice(&d.did);
    out.extend_from_slice(digests);
    out
}
/// The key's identifier kid.
pub(crate) fn identifier(d: &Description, first: &Digest, record: &[u8]) -> Digest {
    labels::key_identifier(&d.did, first, &record[HEAD..HEAD + 32], &ramp::group(record))
}
/// The salt in a record of its length.
pub(crate) fn salt(row: &Row, record: &[u8]) -> Digest {
    digest_at(record, salt_at(row))
}
fn low_part(row: &Row, record: &[u8]) -> Vec<SignedPoly> {
    let mut out = Vec::with_capacity(row.k2());
    for l in 0..row.k2() {
        out.push(ring::centred(&mldsa::encode::unpack_centred(record, low_at(row) + 416 * l, 4096, 13)));
    }
    out
}
/// The group of a description and a record of its length.
pub(crate) fn read(d: &Description, record: &[u8]) -> Result<Box<Group>, Abort> {
    let (row, gid) = (&d.row, ramp::group(record));
    Group::new(row, &d.did, &gid, &record[HEAD..low_at(row)], low_part(row, record), Vec::new())
}

/// Whether each party signed the identifier, in signatures of their length.
fn all_certify(d: &Description, kid: &Digest, signatures: &[u8]) -> bool {
    let mut fine = true;
    for a in 0..d.row.n {
        let sig = &signatures[SIGNATURE * a..SIGNATURE * (a + 1)];
        fine = fine && d.signed(kid, 8, a as Party + 1, &[], sig);
    }
    fine
}
/// CheckRecord, on a description that was read.
pub(crate) fn check(
    d: &Description,
    record: &[u8],
    first: &Digest,
    signatures: &[u8],
) -> Result<Box<Group>, Abort> {
    if record.len() != record_len(&d.row) || signatures.len() != SIGNATURE * d.row.n {
        return Err(Abort::Malformed);
    }
    let origin = origin_at(&d.row);
    if !same(&record[..HEAD], &d.bytes[..HEAD]) || !same(&record[origin..origin + 64], &d.did) {
        return Err(Abort::Refused);
    }
    if !all_certify(d, &identifier(d, first, record), signatures) {
        return Err(Abort::Nobody);
    }
    read(d, record)
}

/// The group of a record that all parties of the trusted description certified, for a coordinator or a relying party.
/// first is the view of round 1. Several runs on one description can give several keys, so the caller also compares
/// gid with the one in use.
pub fn group(
    description: &[u8],
    record: &[u8],
    first: &Digest,
    signatures: &[u8],
) -> Result<Box<Group>, Abort> {
    check(&Description::read(description)?, record, first, signatures)
}
