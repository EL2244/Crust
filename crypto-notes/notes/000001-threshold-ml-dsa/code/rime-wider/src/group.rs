//! The public record of a key, and the tables that follow from it.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::accept::PAD_DRAW;
use crate::family;
use crate::hash;
use crate::labels;
use crate::pack;
use crate::pack::Reader;
use crate::params::GRID;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::params::Test;
use crate::piece;
use crate::steer;
use crate::wipe::cut;
use gauss::Shape;
use mldsa::Poly;
use mldsa::PublicKey;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::encode;
use mldsa::ring;

/// Bytes of a public key, and of its low part at 13 bits a coefficient.
pub(crate) const KEY: usize = 1952;
pub(crate) const LOW: usize = 416 * K;

/// A group and its key.
pub struct Group {
    pub(crate) row: Row,
    pub(crate) gid: Digest,
    pub(crate) pk: Vec<u8>,
    pub(crate) key: PublicKey,
    /// The first part of the fraction phi of the sum of all pieces, mod q: the key is that sum less phi.
    pub(crate) fraction: Vec<Poly>,
    /// The salt under which the pieces were expanded.
    pub(crate) salt: Digest,
    /// The digest of the record up to its per-party digests, which a dealer's parcels name.
    pub(crate) head: Digest,
    /// The digest of the description on which key generation ran, or of the enrolments that a dealer served.
    pub(crate) origin: Digest,
    /// The digest of each party's parcel from a dealer, or of its opening in key generation.
    pub(crate) digests: Vec<u8>,
    /// The holder sets of the pieces.
    pub(crate) holders: Vec<Parties>,
    /// t0, the signed low part of the key's image.
    pub(crate) low: Vec<SignedPoly>,
    pub(crate) steer: steer::Table,
    pub(crate) nonce: Shape,
    pub(crate) pad: Shape,
    /// The thresholds of Rime's own test, for the rows that take it.
    pub(crate) trials: [u64; 64],
}

/// t0, from its bytes.
fn low_part(b: &[u8]) -> Vec<SignedPoly> {
    let mut t0 = vec![[0; 256]; K];
    for l in 0..K {
        t0[l] = ring::centred(&encode::unpack_centred(b, 416 * l, 4096, 13));
    }
    t0
}

/// x^e mod q.
pub(crate) fn power(x: u32, e: u32) -> u32 {
    let mut out = 1;
    for step in 0..32 {
        out = ring::mul(out, out);
        if (e >> (31 - step)) & 1 == 1 {
            out = ring::mul(out, x);
        }
    }
    out
}

/// The first part of phi mod q, from its numerators on the grid, or zero where pieces are integers.
fn fraction(grid: u32, b: &[u8]) -> Vec<Poly> {
    if grid == 0 {
        return vec![[0u32; 256]; L];
    }
    let mut out = pack::take(b, GRID, L);
    piece::scale_by(&mut out, power(1 << GRID, mldsa::Q - 2));
    out
}

/// The key pk with its matrix and its hash, unless the bytes of ExpandA run out.
fn expand(pk: &[u8]) -> Option<PublicKey> {
    let (a, whole) = labels::matrix(&cut(pk, 0).0);
    if whole { PublicKey::with_matrix(Set::MlDsa65, pk, &a, &labels::h(pk, &[])) } else { None }
}

/// The thresholds of Rime's own test, for the rows that take it.
fn trials(row: &Row) -> [u64; 64] {
    match &row.test {
        Test::Own { .. } => {
            let d = crate::share::scale(row) as u64;
            crate::own::trials(64 * d * d * row.variance)
        }
        Test::Matched { .. } | Test::None => [0; 64],
    }
}

/// The identifier of a group, from its record.
pub(crate) fn id(_row: &Row, record: &[u8]) -> Digest {
    hash::group(record)
}

/// The tests of a record that build no table: it has the name, the digest and the length of the row, and this origin.
pub(crate) fn comes_from(row: &Row, record: &[u8], origin: &Digest) -> Result<(), Abort> {
    let at = 5 + 64 + KEY + LOW + row.fraction_len() + 64;
    if record.len() != at + 64 + 64 * row.parties() {
        return Err(Abort::Malformed);
    }
    if record[..5] != row.name()[..] || record[5..5 + 64] != row.digest()[..] {
        return Err(Abort::Malformed);
    }
    if record[at..at + 64] == origin[..] { Ok(()) } else { Err(Abort::Refused) }
}

impl Group {
    /// Reads a record: the name and the digest of the row, the public key, its low part, the fraction, the salt, the
    /// digest of the description (or of the enrolments that a dealer served), and a digest for each party (of its
    /// parcel from a dealer, or of its opening in key generation).
    pub fn read(record: &[u8]) -> Result<Group, Abort> {
        match Row::named(&record[..record.len().min(5)]) {
            Some(row) => Group::read_row(record, row),
            None => Err(Abort::Malformed),
        }
    }

    /// Reads a record whose row the caller knows, and refuses it unless the record names that row.
    pub(crate) fn read_row(record: &[u8], row: Row) -> Result<Group, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        if r.take(record, 5)?[..] != row.name()[..] {
            return Err(Abort::Malformed);
        }
        if r.take(record, 64)?[..] != row.digest()[..] {
            return Err(Abort::Malformed);
        }
        let pk = r.take(record, KEY)?.to_vec();
        let low = r.take(record, LOW)?;
        let phi = fraction(row.grid, r.take(record, row.fraction_len())?);
        let mut salt = [0u8; 64];
        salt.copy_from_slice(r.take(record, 64)?);
        let mut origin = [0u8; 64];
        origin.copy_from_slice(r.take(record, 64)?);
        let parties = row.parties();
        let digests = r.take(record, 64 * parties)?.to_vec();
        r.done(record)?;
        let key = match expand(&pk) {
            Some(key) => key,
            None => return Err(Abort::Malformed),
        };
        let low = low_part(low);
        let steer = steer::table(&key.a, &low);
        let nonce = Shape::new((32 * row.variance, 1), (row.variance, 1), L, K);
        // Pads read the first part of a draw alone.
        let pad = Shape::new((PAD_DRAW, 1), (1, 1), L, K);
        let holders = family::holders(&row);
        let trials = trials(&row);
        Ok(Group {
            row,
            gid: hash::group(record),
            pk,
            key,
            low,
            fraction: phi,
            salt,
            head: hash::head(&record[..record.len() - 64 * parties]),
            origin,
            digests,
            holders,
            steer,
            nonce,
            pad,
            trials,
        })
    }
    /// The ML-DSA-65 public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }
    /// The identifier of the group, under which a host files approvals and states.
    pub fn id(&self) -> &Digest {
        &self.gid
    }
    /// The parameters.
    pub fn row(&self) -> &Row {
        &self.row
    }
    /// mu of FIPS 204, for a context of at most 255 bytes.
    pub(crate) fn mu(&self, ctx: &[u8], msg: &[u8]) -> Result<Digest, Abort> {
        if ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        let mut head = self.key.tr.to_vec();
        head.push(0);
        head.push(ctx.len() as u8);
        head.extend_from_slice(ctx);
        Ok(labels::h(&head, msg))
    }
}

/// The record of a key with this matrix seed, its image t mod q, the fraction phi on the grid, the salt and a digest
/// for each party.
pub(crate) fn record(
    row: &Row,
    rho: &[u8; 32],
    t: &[Poly],
    phi: &[Poly],
    salt: &Digest,
    origin: &Digest,
    digests: &[u8],
) -> Vec<u8> {
    let mut t = t.to_vec();
    // The row's name, and the digest of all its numbers, so that a record loads under its own row alone.
    let at = 5 + 64;
    let mut out = vec![0; at + KEY + LOW + row.fraction_len()];
    out[..5].copy_from_slice(&row.name());
    out[5..at].copy_from_slice(&row.digest());
    mldsa::sign::split_public(Set::MlDsa65, rho, &mut t, &mut out[at..at + KEY]);
    for l in 0..K {
        encode::pack_centred(&t[l], 4096, 13, &mut out, at + KEY + 416 * l);
    }
    if row.grid != 0 {
        pack::put(phi, row.grid, &mut out, at + KEY + LOW);
    }
    out.extend_from_slice(salt);
    out.extend_from_slice(origin);
    out.extend_from_slice(digests);
    out
}

impl Group {
    /// The digest of the description on which key generation ran, or of the enrolments that a dealer served. It is a
    /// public digest that anyone can copy beside a key of their own, so it proves nothing alone: a relying party checks a
    /// key by check_record, with the description and the certificate.
    pub fn origin(&self) -> &Digest {
        &self.origin
    }
}
