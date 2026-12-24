//! The public record of a key, and the tables that follow from it.
use crate::Abort;
use crate::Digest;
use crate::accept::PAD_DRAW;
use crate::hash;
use crate::pack::Reader;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::steer;
use crate::wipe::cut;
use gauss::Shape;
use mldsa::PublicKey;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::encode;
use mldsa::ring;

/// Bytes of a public key, and of its low part at 13 bits a coefficient.
pub(crate) const KEY: usize = 1952;
pub(crate) const LOW: usize = 416 * K;
/// Bytes of the head of a record: the name of the row, the key and its low part.
pub(crate) const HEAD: usize = 3 + KEY + LOW;

/// A group and its key.
pub struct Group {
    pub(crate) row: Row,
    pub(crate) gid: Digest,
    pub(crate) pk: Vec<u8>,
    pub(crate) key: PublicKey,
    /// The digest of each party's parcel.
    pub(crate) digests: Vec<u8>,
    pub(crate) steer: steer::Table,
    pub(crate) nonce: Shape,
    pub(crate) pad: Shape,
}

/// The low part of t = 2^13 t1 + t0 mod q by Power2Round, from the key's t1 and the record's t0. A record whose t0 is not
/// that of its t reads as the one that is.
fn low_part(pk: &[u8], b: &[u8]) -> Vec<SignedPoly> {
    let mut t0 = vec![[0; 256]; K];
    for l in 0..K {
        let (high, low) =
            (encode::unpack(pk, 32 + 320 * l, 10), encode::unpack_centred(b, 416 * l, 4096, 13));
        let mut t = [0; 256];
        for i in 0..256 {
            t[i] = ring::add(high[i] << 13, low[i]);
        }
        t0[l] = mldsa::round::power2rounds(&t).1;
    }
    t0
}

impl Group {
    /// Reads a record: the name of the row, the public key, its low part and the digests of the parcels.
    pub fn read(record: &[u8]) -> Result<Group, Abort> {
        let mut r = Reader::new();
        let row = match Row::named(r.take(record, 3)?) {
            Some(row) => row,
            None => return Err(Abort::Malformed),
        };
        let pk = r.take(record, KEY)?.to_vec();
        let low = r.take(record, LOW)?;
        let digests = r.take(record, 32 * row.parties())?.to_vec();
        r.done(record)?;
        let (a, tr) = (hash::matrix(&cut(&pk, 0).0), cut(&hash::h(&pk, &[]), 0));
        let key = match PublicKey::with_matrix(Set::MlDsa65, &pk, &a, &tr.0) {
            Some(key) => key,
            None => return Err(Abort::Malformed),
        };
        let steer = steer::table(&key.a, &low_part(&pk, low));
        let nonce = Shape::new((32 * row.variance, 1), (row.variance, 1), L, K);
        // Pads read the first part of a draw alone.
        let pad = Shape::new((PAD_DRAW, 1), (1, 1), L, K);
        Ok(Group { row, gid: hash::group(record), pk, key, digests, steer, nonce, pad })
    }
    /// The ML-DSA-65 public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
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
        Ok(*cut(&hash::h(&head, msg), 0).0)
    }
}

#[cfg(test)]
#[path = "../tests/unit/low.rs"]
mod tests;
