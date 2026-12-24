//! A vote, its bytes, and what a receiver tests on it.
use crate::field::{BYTES, Elem, decode, encode, eval, point};
use crate::hash::{self, Digest, Salt};
use crate::{Abort, MAX_N, Params};

/// The vote of a party i.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vote {
    /// The salt.
    pub salt: Salt,
    /// The check on the key Φ(0, i).
    pub check: [u8; 24],
    /// The f + 1 coefficients of the row Φ(i, Y).
    pub row: Vec<Elem>,
    /// The tags on the values Φ(j, i), for j from 1 to N.
    pub tags: Vec<u8>,
    /// The payload under the pad.
    pub ciphertext: Vec<u8>,
}

/// The sum of two strings of one length, bit by bit.
pub(crate) fn xor(mut a: Vec<u8>, b: &[u8]) -> Vec<u8> {
    for k in 0..b.len() {
        a[k] ^= b[k];
    }
    a
}

impl Vote {
    /// Salt, check, row, tags and ciphertext, in this order. It takes a reduced row, as a share or decode gives it, and
    /// can panic on another.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.salt.to_vec();
        out.extend_from_slice(&self.check);
        for e in 0..self.row.len() {
            encode(&self.row[e], &mut out);
        }
        out.extend_from_slice(&self.tags);
        out.extend_from_slice(&self.ciphertext);
        out
    }

    /// Reads a vote of the setting's length whose field elements are reduced.
    pub fn decode(p: &Params, bytes: &[u8]) -> Result<Vote, Abort> {
        if bytes.len() != p.vote_len() {
            return Err(Abort::Malformed);
        }
        let Some(row) = decode(bytes, 40, p.f + 1) else { return Err(Abort::Malformed) };
        let mut salt = [0; 16];
        let mut check = [0; 24];
        salt.copy_from_slice(&bytes[..16]);
        check.copy_from_slice(&bytes[16..40]);
        let tags_at = 40 + BYTES * (p.f + 1);
        let cipher_at = tags_at + p.tag * p.n;
        Ok(Vote {
            salt,
            check,
            row,
            tags: bytes[tags_at..cipher_at].to_vec(),
            ciphertext: bytes[cipher_at..].to_vec(),
        })
    }

    /// Whether the check of the party with index i passes under the value of a polynomial at its point.
    pub fn passes(&self, digest: &Digest, i: usize, keys: &[Elem]) -> bool {
        if i >= MAX_N {
            return false;
        }
        let key = eval(keys, 0, 1, keys.len(), point(i));
        hash::check(digest, &self.salt, i as u8 + 1, &key) == self.check
    }

    /// The payload, if the check passes. The check binds the key and not the ciphertext.
    pub fn decrypt(&self, digest: &Digest, i: usize, keys: &[Elem]) -> Option<Vec<u8>> {
        if !self.passes(digest, i, keys) {
            return None;
        }
        let key = eval(keys, 0, 1, keys.len(), point(i));
        Some(xor(hash::pad(digest, &self.salt, i as u8 + 1, &key, self.ciphertext.len()), &self.ciphertext))
    }

    /// Whether the party with index i rejects the row that the party with index j sent. It rejects all rows
    /// from outside the committee.
    pub fn rejects(&self, p: &Params, digest: &Digest, i: usize, j: usize, row: &[Elem]) -> bool {
        if i >= p.n || j >= p.n || self.tags.len() != p.tag * p.n {
            return true;
        }
        let value = eval(row, 0, 1, row.len(), point(i));
        let tag = hash::tag(digest, &self.salt, i as u8 + 1, j as u8 + 1, &value, p.tag);
        tag[..] != self.tags[j * p.tag..(j + 1) * p.tag]
    }
}
