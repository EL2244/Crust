//! Certificates, which a judge with the roster tests alone.
use super::claims::Roster;
use super::claims::SIGNATURE_BYTES;
use super::claims::Signer;
use super::claims::Tag;
use super::fit;
use super::spot;
use super::spot::Signed;
use super::spot::Spot;
use crate::Abort;
use crate::Set;
use crate::check::prove::COUNT;
use crate::check::prove::RINGS;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::program::Ring;
use crate::store::Data;

/// One bit for each ring of an account.
fn mark(rings: &[Ring]) -> u8 {
    let mut out = 0;
    for i in 0..COUNT {
        out |= (rings.contains(&RINGS[i]) as u8) << i;
    }
    out
}

/// A holder's signature on the values that account::answer has given it for this summary.
pub fn sign_value(
    signer: &mut Signer,
    kid: &Digest,
    summary: &Digest,
    rings: &[Ring],
    values: &[u8],
) -> Vec<u8> {
    let mut all = vec![mark(rings)];
    all.extend_from_slice(values);
    signer.sign(kid, Tag::Value, summary, &all)
}

/// A holder's point of a key and its signature, on the request of a key dispute.
pub fn sign_point(
    signer: &mut Signer,
    keys: &Keys,
    roster: &Roster,
    request: &[u8],
) -> Result<Vec<u8>, Abort> {
    let (on, mut out) = spot::point(keys, roster, request)?;
    let signature = signer.sign(roster.kid(), Tag::Point, &on, &out);
    out.extend_from_slice(&signature);
    Ok(out)
}

/// For an account: the byte 0, the prover, sm, its signature, the rings and the signed values.
pub fn of_account(
    j: usize,
    summary: &Digest,
    signature: &[u8],
    rings: &[Ring],
    values: &[Signed],
) -> Vec<u8> {
    let mut out = vec![0, j as u8];
    out.extend_from_slice(summary);
    out.extend_from_slice(signature);
    out.push(mark(rings));
    Signed::put_all(values, &mut out);
    out
}

/// For a key dispute: the byte 1, the spot, a signed claim and the signed points.
pub fn of_key(spot: &Spot, claim: &Signed, points: &[Signed]) -> Vec<u8> {
    let mut out = vec![1];
    out.extend_from_slice(&spot.encode());
    claim.put(&mut out);
    Signed::put_all(points, &mut out);
    out
}

/// The signers of a list, which must rise.
fn signers(terms: &Terms, list: &[Signed]) -> Result<Set, Abort> {
    let mut out: Set = 0;
    for i in 0..list.len() {
        if list[i].by >= terms.n || out >> list[i].by != 0 {
            return Err(Abort::Malformed);
        }
        out |= 1 << list[i].by;
    }
    Ok(out)
}

/// The rings that a byte marks.
pub(crate) fn marked(mark: u8) -> Vec<Ring> {
    let mut out = Vec::new();
    for i in 0..COUNT {
        if (mark >> i) & 1 == 1 {
            out.push(RINGS[i]);
        }
    }
    out
}

/// Whether good and the signatures on all values hold.
fn values_hold(roster: &Roster, summary: &Digest, mark: u8, list: &[Signed], mut good: bool) -> bool {
    for i in 0..list.len() {
        let mut all = vec![mark];
        all.extend_from_slice(&list[i].values);
        good &= roster.holds(Tag::Value, list[i].by, summary, &all, &list[i].signature);
    }
    good
}

/// The values of all signers in one ring, which start at byte at.
fn points(ring: Ring, list: &[Signed], at: usize) -> Result<Vec<Data>, Abort> {
    let (mut out, len) = (Vec::new(), ring.bytes(1));
    for i in 0..list.len() {
        out.push(Data::decode(ring, 1, &list[i].values[at..at + len])?);
    }
    Ok(out)
}

/// Moves the last point to the place rank.
fn lower(points: &mut [Data], rank: usize) {
    let last = points.len() - 1;
    for k in 0..last - rank {
        points.swap(last - k - 1, last - k);
    }
}

/// The holders whose values in one ring are off. The signature of the prover stands for the value zero.
fn off(terms: &Terms, ring: Ring, list: &[Signed], at: usize, holders: Set, j: usize) -> Result<Set, Abort> {
    let mut points = points(ring, list, at)?;
    points.push(Data::decode(ring, 1, &vec![0; ring.bytes(1)])?);
    lower(&mut points, (holders & ((1 << j) - 1)).count_ones() as usize);
    match fit::agree(terms, ring, 1, holders | 1 << j, &points) {
        Some(fits) => Ok((holders | 1 << j) & !fits),
        None => Err(Abort::Test),
    }
}

fn all_off(terms: &Terms, rings: &[Ring], list: &[Signed], holders: Set, j: usize) -> Result<Set, Abort> {
    let (mut at, mut out) = (0, 0);
    for r in 0..rings.len() {
        out |= off(terms, rings[r], list, at, holders, j)?;
        at += rings[r].bytes(1);
    }
    Ok(out)
}

fn account(terms: &Terms, roster: &Roster, b: &[u8]) -> Result<Set, Abort> {
    let head = 66 + SIGNATURE_BYTES;
    if b.len() < head || b[head - 1] == 0 || b[head - 1] >> COUNT != 0 {
        return Err(Abort::Malformed);
    }
    let (j, mut summary, rings) = (b[0] as usize, [0; 64], marked(b[head - 1]));
    summary.copy_from_slice(&b[1..65]);
    let list = Signed::list(&b[head..], Ring::elements(&rings))?;
    let (holders, good) =
        (signers(terms, &list)?, roster.holds(Tag::Summary, j, &summary, &[], &b[65..head - 1]));
    if !values_hold(roster, &summary, b[head - 1], &list, good) || (holders >> j) & 1 == 1 {
        return Err(Abort::Test);
    }
    all_off(terms, &rings, &list, holders, j)
}

/// Whether good and the signatures on all points hold.
fn points_hold(roster: &Roster, on: &Digest, list: &[Signed], mut good: bool) -> bool {
    for i in 0..list.len() {
        good &= roster.holds(Tag::Point, list[i].by, on, &list[i].values, &list[i].signature);
    }
    good
}

fn key(terms: &Terms, setup: &Digest, roster: &Roster, b: &[u8]) -> Result<Set, Abort> {
    if b.len() < spot::BYTES {
        return Err(Abort::Malformed);
    }
    let spot = Spot::decode(terms, &b[..spot::BYTES])?;
    let end = spot::BYTES + 1 + spot.bytes() + SIGNATURE_BYTES;
    if b.len() < end {
        return Err(Abort::Malformed);
    }
    let (claim, list) = (Signed::list(&b[spot::BYTES..end], spot.bytes())?, Signed::list(&b[end..], 32)?);
    let (holders, on) = (signers(terms, &list)?, spot.digest(setup));
    if !points_hold(roster, &on, &list, spot.holds(roster, setup, &claim[0])) {
        return Err(Abort::Test);
    }
    spot.named((terms, setup), &claim, holders, &Signed::values(&list)).ok_or(Abort::Test)
}

/// The holders that a certificate names. Test if a signature fails, if 2f + 1 values do not fit or if it names nobody.
pub fn judge(terms: &Terms, setup: &Digest, roster: &Roster, certificate: &[u8]) -> Result<Set, Abort> {
    let named = match certificate.first() {
        Some(0) => account(terms, roster, &certificate[1..])?,
        Some(1) => key(terms, setup, roster, &certificate[1..])?,
        _ => return Err(Abort::Malformed),
    };
    if named == 0 { Err(Abort::Test) } else { Ok(named) }
}
