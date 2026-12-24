//! The dispute on a sketch: the two ends of a pair have signed different values on one digest, so the key of the pair
//! opens. The signing layer forms the digest from its parts, and adds its points of the masks of the sketch.
use super::claims::Roster;
use super::claims::SIGNATURE_BYTES;
use super::claims::Tag;
use super::crew;
use super::fit;
use super::spot::Signed;
use super::spot::Spot;
use crate::Abort;
use crate::Set;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::program::Ring;
use crate::program::members;
use crate::store::Data;

/// Whether both ends of the pair have signed different values on this digest under the tag sketch.
pub fn disputed(roster: &Roster, pair: Set, on: &Digest, claims: &[Signed]) -> bool {
    tested(roster, pair, on, claims, 0)
}

/// Whether good holds, and the first count signatures under this tag.
fn all_hold(roster: &Roster, tag: Tag, on: &Digest, list: &[Signed], count: usize, mut good: bool) -> bool {
    for i in 0..count {
        good = good && roster.holds(tag, list[i].by, on, &list[i].values, &list[i].signature);
    }
    good
}

fn differ(pair: Set, claims: &[Signed]) -> bool {
    let good = pair.count_ones() == 2 && claims.len() == 2;
    good && members(pair) == [claims[0].by, claims[1].by] && claims[0].values != claims[1].values
}

fn tested(roster: &Roster, pair: Set, on: &Digest, claims: &[Signed], without: u64) -> bool {
    let count = if crate::rule::off(without, super::rule::TWO_SIGNATURES) { 1 } else { 2 };
    all_hold(roster, Tag::Sketch, on, claims, count, differ(pair, claims))
}

/// A holder's point of the key of the pair in 32 bytes. Test unless disputed holds.
pub fn point(
    keys: &Keys,
    roster: &Roster,
    pair: Set,
    on: &Digest,
    claims: &[Signed],
) -> Result<Vec<u8>, Abort> {
    shown(keys, roster, (pair, on), claims, 0)
}

/// The same, with some rules left out.
#[cfg(feature = "lab")]
pub fn point_without(
    keys: &Keys,
    roster: &Roster,
    on: (Set, &Digest),
    claims: &[Signed],
    rules: u64,
) -> Result<Vec<u8>, Abort> {
    shown(keys, roster, on, claims, rules)
}

fn shown(
    keys: &Keys,
    roster: &Roster,
    (pair, on): (Set, &Digest),
    claims: &[Signed],
    without: u64,
) -> Result<Vec<u8>, Abort> {
    if pair >> keys.terms.n != 0 || !tested(roster, pair, on, claims, without) {
        return Err(Abort::Test);
    }
    let mut out = Vec::with_capacity(32);
    ct::open(crew::point(keys, roster.kid(), pair)).encode(&mut out);
    Ok(out)
}

/// What the points of holders open.
pub struct Opened {
    /// The holders whose points are malformed or off.
    pub off: Set,
    /// The key of the pair.
    pub key: Key,
    /// The mask of the sketch, in slot 0.
    pub mask: Data,
}

/// The point of the mask in an answer, after 32 bytes.
fn mask_in(ring: Ring, answer: &[u8]) -> Result<Data, Abort> {
    if answer.len() < 32 {
        return Err(Abort::Malformed);
    }
    Data::decode(ring, 1, &answer[32..])
}

/// The senders of the well-formed answers among the first count, with their points of the key and of the mask.
fn formed(ring: Ring, all: &[usize], answers: &[Vec<u8>], count: usize) -> (Set, Vec<Vec<u8>>, Vec<Data>) {
    let (mut good, mut keys, mut masks) = (0 as Set, Vec::new(), Vec::new());
    for i in 0..count {
        if let Ok(x) = mask_in(ring, &answers[i]) {
            good |= 1 << all[i];
            keys.push(answers[i][..32].to_vec());
            masks.push(x);
        }
    }
    (good, keys, masks)
}

/// From the answers of these holders, rising: a point of the key, and one of the mask in a whole ring. None unless
/// 2f + 1 points fit in both.
pub fn open(terms: &Terms, ring: Ring, holders: Set, answers: &[Vec<u8>]) -> Option<Opened> {
    let all = members(holders);
    let count = if all.len() == answers.len() && ring.whole() { all.len() } else { 0 };
    let (good, keys, masks) = formed(ring, &all, answers, count);
    let (first, key) = Spot::key(terms, good, &keys)?;
    let second = fit::agree(terms, ring, 1, good, &masks)?;
    let mask = fit::read(terms, ring, 1, second, &fit::kept(good, second, &masks), fit::At::Slot(0));
    Some(Opened { off: holders & !(first & second), key, mask })
}

/// A certificate: the byte 2, the pair, the digest, the signed sketch of one end and the points, signed under the tag
/// point on the digest. The signing layer adds the parts of the digest.
pub fn certificate(pair: Set, on: &Digest, claim: &Signed, points: &[Signed]) -> Vec<u8> {
    let mut out = vec![2];
    out.extend_from_slice(&pair.to_le_bytes());
    out.extend_from_slice(on);
    claim.put(&mut out);
    Signed::put_all(points, &mut out);
    out
}

/// The signers of points, which must rise, and whether good and all signatures hold.
fn signers(
    terms: &Terms,
    roster: &Roster,
    on: &Digest,
    list: &[Signed],
    mut good: bool,
) -> Result<(Set, bool), Abort> {
    let mut holders: Set = 0;
    for i in 0..list.len() {
        if list[i].by >= terms.n || holders >> list[i].by != 0 {
            return Err(Abort::Malformed);
        }
        holders |= 1 << list[i].by;
        good = good && roster.holds(Tag::Point, list[i].by, on, &list[i].values, &list[i].signature);
    }
    Ok((holders, good))
}

/// Whether an end of the pair has signed this sketch.
fn sketched(terms: &Terms, roster: &Roster, pair: Set, on: &Digest, claim: &Signed) -> bool {
    let good = pair.count_ones() == 2 && claim.by < terms.n && (pair >> claim.by) & 1 == 1;
    good && roster.holds(Tag::Sketch, claim.by, on, &claim.values, &claim.signature)
}

/// The pair, the digest, the signed sketch and what the points open. The signing layer tests the digest, forms the
/// sketch and names the end if it differs. Test if a signature fails or the points do not fit.
pub fn judge(
    terms: &Terms,
    roster: &Roster,
    ring: Ring,
    b: &[u8],
) -> Result<(Set, Digest, Signed, Opened), Abort> {
    let (len, mut on) = (ring.bytes(1), [0; 64]);
    let end = 70 + len + SIGNATURE_BYTES;
    if b.len() < end || b[0] != 2 {
        return Err(Abort::Malformed);
    }
    on.copy_from_slice(&b[5..69]);
    let (pair, claim) =
        (Set::from_le_bytes([b[1], b[2], b[3], b[4]]), Signed::list(&b[69..end], len)?.remove(0));
    let list = Signed::list(&b[end..], 32 + len)?;
    let (holders, good) = signers(terms, roster, &on, &list, sketched(terms, roster, pair, &on, &claim))?;
    match open(terms, ring, holders, &Signed::values(&list)) {
        Some(opened) if good => Ok((pair, on, claim, opened)),
        _ => Err(Abort::Test),
    }
}
