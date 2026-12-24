//! The key dispute: a value of a pad or cover, two signed claims on it, and the points of its key.
use super::claims::Roster;
use super::claims::SIGNATURE_BYTES;
use super::claims::Tag;
use super::crew;
use super::fit;
pub use super::pads::Class;
use super::pads::Label;
use super::pads::streams;
use crate::Abort;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::k::K;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::program::Ring;
use crate::store::Data;
use crate::wire;
use zeroize::Zeroize;

/// Bytes of a spot.
pub const BYTES: usize = 147;
/// The most values of a spot.
const MOST: usize = 256;
/// The bounds on their offsets, by class. A firm batch whose pads or covers pass them is refused.
pub const ENDS: [usize; 4] = [1 << 26, 1 << 22, 1 << 22, 1 << 22];

/// The values number first + i step, for i under count, of the stream of k_B in a round of a batch. Bits count singly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spot {
    /// The name of the batch.
    pub rid: Digest,
    /// B.
    pub set: Set,
    /// The class of the stream.
    pub class: Class,
    /// The round, and the digest before it.
    pub round: usize,
    /// See round.
    pub view: Digest,
    /// The first value.
    pub first: usize,
    /// The values.
    pub count: usize,
    /// Their distance.
    pub step: usize,
}

/// A signed claim or point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signed {
    /// The signer.
    pub by: usize,
    /// The values.
    pub values: Vec<u8>,
    /// The signature.
    pub signature: Vec<u8>,
}

impl Signed {
    /// Appends the number, the values and the signature.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.by as u8);
        out.extend_from_slice(&self.values);
        out.extend_from_slice(&self.signature);
    }

    /// Appends all entries.
    pub(crate) fn put_all(list: &[Signed], out: &mut Vec<u8>) {
        for i in 0..list.len() {
            list[i].put(out);
        }
    }

    /// The values of all entries.
    pub(crate) fn values(list: &[Signed]) -> Vec<Vec<u8>> {
        let mut out = Vec::with_capacity(list.len());
        for i in 0..list.len() {
            out.push(list[i].values.clone());
        }
        out
    }

    /// All entries of a list, with values of one length.
    pub fn list(b: &[u8], len: usize) -> Result<Vec<Signed>, Abort> {
        let (each, mut out) = (1 + len + SIGNATURE_BYTES, Vec::new());
        if !b.len().is_multiple_of(each) {
            return Err(Abort::Malformed);
        }
        for i in 0..b.len() / each {
            let x = &b[each * i..each * (i + 1)];
            out.push(Signed {
                by: x[0] as usize,
                values: x[1..1 + len].to_vec(),
                signature: x[1 + len..].to_vec(),
            });
        }
        Ok(out)
    }
}

fn number(b: &[u8], at: usize) -> usize {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]) as usize
}

impl Spot {
    /// rid, B in four bytes, the class in one, the round in two, the digest, and three numbers in four bytes each.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.rid.to_vec();
        out.extend_from_slice(&self.set.to_le_bytes());
        out.push(self.class as u8);
        out.extend_from_slice(&(self.round as u16).to_le_bytes());
        out.extend_from_slice(&self.view);
        out.extend_from_slice(&(self.first as u32).to_le_bytes());
        out.extend_from_slice(&(self.count as u32).to_le_bytes());
        out.extend_from_slice(&(self.step as u32).to_le_bytes());
        out
    }

    /// From exactly its bytes. B has 2 to f + 2 holders.
    pub fn decode(terms: &Terms, b: &[u8]) -> Result<Spot, Abort> {
        if b.len() != BYTES || b[68] > 3 {
            return Err(Abort::Malformed);
        }
        let (mut rid, mut view, set) = ([0; 64], [0; 64], number(b, 64) as Set);
        rid.copy_from_slice(&b[..64]);
        view.copy_from_slice(&b[71..135]);
        let (class, round) =
            ([Class::Bits, Class::Long, Class::Short, Class::Wide][b[68] as usize], number(b, 69) & 0xffff);
        let (first, count, step) = (number(b, 135), number(b, 139), number(b, 143));
        let size = set.count_ones() as usize;
        let (end, wide) = (ENDS[class as usize], class == Class::Wide);
        let sizes =
            1 <= count && count <= MOST << wide as usize && step <= end && first + (count - 1) * step < end;
        if !sizes || size < 2 || size > terms.f + 2 || set >> terms.n != 0 {
            return Err(Abort::Malformed);
        }
        Ok(Spot { rid, set, class, round, view, first, count, step })
    }

    /// D, under the name of the set-up.
    pub fn digest(&self, setup: &Digest) -> Digest {
        hash::digest("seed-engine/firm-spot", &[setup, &self.encode()])
    }

    /// Bytes of its values.
    pub fn bytes(&self) -> usize {
        wire::bytes(self.count, [1, 23, 10, 16][self.class as usize])
    }

    fn bits(&self, all: &[u8]) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.count);
        for i in 0..self.count {
            let at = self.first + i * self.step;
            out.push((all[at / 8] as u32 >> (at % 8)) & 1);
        }
        out
    }

    fn residues(&self, all: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.count);
        for i in 0..self.count {
            out.push(all[self.first + i * self.step]);
        }
        out
    }

    /// The values that a key gives.
    pub(crate) fn value(&self, setup: &Digest, key: &Key) -> Vec<u8> {
        let label = Label { setup: *setup, round: self.round, view: self.view, class: self.class };
        let (end, bits) = (self.first + (self.count - 1) * self.step + 1, self.class == Class::Bits);
        let mut all = streams(&label, &[*key], &[self.set], if bits { end.div_ceil(8) } else { end });
        let mut values = if bits { self.bits(&all.0[0]) } else { self.residues(&all.1[0]) };
        let mut out = Vec::with_capacity(self.bytes());
        wire::put_values(&mut out, &values, [1, 23, 10, 16][self.class as usize]);
        values.zeroize();
        all.0.zeroize();
        all.1.zeroize();
        out
    }

    /// Whether a member of B has signed these values.
    pub fn holds(&self, roster: &Roster, setup: &Digest, claim: &Signed) -> bool {
        claim.by < 32
            && (self.set >> claim.by) & 1 == 1
            && claim.values.len() == self.bytes()
            && roster.holds(Tag::Claim, claim.by, &self.digest(setup), &claim.values, &claim.signature)
    }

    /// The request to all holders: the spot and both claims.
    pub fn request(&self, claims: &[Signed; 2]) -> Vec<u8> {
        let mut out = self.encode();
        claims[0].put(&mut out);
        claims[1].put(&mut out);
        out
    }

    /// From the points of some holders: those that fit, and k_B, if 2f + 1 fit.
    pub fn key(terms: &Terms, holders: Set, points: &[Vec<u8>]) -> Option<(Set, Key)> {
        let all = decoded(points)?;
        let good = fit::agree(terms, Ring::K, 1, holders, &all)?;
        let kept = fit::kept(holders, good, &all);
        Some((good, crew::key(&fit::read(terms, Ring::K, 1, good, &kept, fit::At::Slot(0)).k()[0])))
    }

    /// The holders that points of 32 bytes name: those whose point is off, and members whose claim the key does not
    /// give. None unless 2f + 1 points fit. holders lists the senders of the points.
    pub fn named(
        &self,
        (terms, setup): (&Terms, &Digest),
        claims: &[Signed],
        holders: Set,
        points: &[Vec<u8>],
    ) -> Option<Set> {
        let (good, key) = Spot::key(terms, holders, points)?;
        Some(refuted(claims, &self.value(setup, &key), holders & !good))
    }
}

/// Points of 32 bytes each.
fn decoded(points: &[Vec<u8>]) -> Option<Vec<Data>> {
    let mut all = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        if points[i].len() != 32 {
            return None;
        }
        all.push(Data::K(vec![K::decode(&points[i])]));
    }
    Some(all)
}

/// Adds the signers of claims on another value.
fn refuted(claims: &[Signed], value: &[u8], mut out: Set) -> Set {
    for i in 0..claims.len() {
        if claims[i].values[..] != *value {
            out |= 1 << claims[i].by;
        }
    }
    out
}

/// A holder's point of k_B with D, only on valid signatures of two members on different values.
pub fn point(keys: &Keys, roster: &Roster, request: &[u8]) -> Result<(Digest, Vec<u8>), Abort> {
    tested(keys, roster, request, 0)
}

/// The same, with some rules left out.
#[cfg(feature = "lab")]
pub fn point_without(
    keys: &Keys,
    roster: &Roster,
    request: &[u8],
    rules: u64,
) -> Result<(Digest, Vec<u8>), Abort> {
    tested(keys, roster, request, rules)
}

fn tested(keys: &Keys, roster: &Roster, request: &[u8], without: u64) -> Result<(Digest, Vec<u8>), Abort> {
    if request.len() < BYTES {
        return Err(Abort::Malformed);
    }
    let spot = Spot::decode(&keys.terms, &request[..BYTES])?;
    let claims = Signed::list(&request[BYTES..], spot.bytes())?;
    if claims.len() != 2 {
        return Err(Abort::Malformed);
    }
    let second =
        crate::rule::off(without, super::rule::TWO_SIGNATURES) || spot.holds(roster, &keys.name, &claims[1]);
    let differ = claims[0].by != claims[1].by && claims[0].values != claims[1].values;
    if !differ || !spot.holds(roster, &keys.name, &claims[0]) || !second {
        return Err(Abort::Test);
    }
    let mut out = Vec::with_capacity(32);
    ct::open(crew::point(keys, roster.kid(), spot.set)).encode(&mut out);
    Ok((spot.digest(&keys.name), out))
}
