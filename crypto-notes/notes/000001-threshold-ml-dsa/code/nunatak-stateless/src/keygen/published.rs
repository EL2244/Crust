//! The key as a reader outside the committee tests it: kd, rho and t with final signatures.
use super::key::{self, VALUES};
use super::seeds::{FAULTS, Purpose, QUORUM, enough};
use super::wire::{Signatures, put_sigs, put_values, read_sigs, read_values};
use crate::Abort;
use crate::bytes::Reader;
use crate::oracle::View;
use crate::params::{COMMIT_LEN, PK_LEN, Q};
use mldsa::ring::centre;
use mldsa::{MAX_K, Set};

/// The values that final signatures cover, with such signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Published {
    /// kd.
    pub kd: View,
    /// rho.
    pub rho: [u8; 32],
    /// t: 1536 values below q.
    pub t: Vec<u32>,
    /// Final signatures.
    pub finals: Signatures,
}

impl Published {
    /// From kd, four replies of the lengths of a final state, and final signatures.
    pub(super) fn of(kd: &View, replies: &[Vec<u32>], finals: &Signatures) -> Published {
        let rho = key::rho_of(&replies[2][VALUES..]);
        Published { kd: *kd, rho, t: replies[3].clone(), finals: finals.clone() }
    }

    /// The public key, if count distinct parties of the purpose signed these values.
    fn signed_by(&self, purpose: &Purpose, count: usize) -> Option<Vec<u8>> {
        let mut fits = purpose.well_formed() && self.t.len() == COMMIT_LEN;
        for i in 0..self.t.len() {
            fits = fits && self.t[i] < Q;
        }
        let body = key::final_body(&self.kd, &self.rho, &self.t);
        if fits && enough(&purpose.identities, &purpose.digest(), &self.finals, b"final", &body, count) {
            Some(public_key(&self.rho, &self.t).0)
        } else {
            None
        }
    }

    /// The public key, if f + 1 final signatures show that it is the true key of the purpose.
    pub fn proved(&self, purpose: &Purpose) -> Option<Vec<u8>> {
        self.signed_by(purpose, FAULTS + 1)
    }

    /// The public key, if 2 f + 1 final signatures show also that each seed has an honest holder on disk, so that
    /// each honest party can be repaired. A key is put to use only on this test.
    pub fn ready(&self, purpose: &Purpose) -> Option<Vec<u8>> {
        self.signed_by(purpose, QUORUM)
    }

    /// As bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.kd.to_vec();
        out.extend_from_slice(&self.rho);
        put_values(&self.t, &mut out);
        put_sigs(&self.finals, &mut out);
        out
    }

    /// Reads the values, which must fill the bytes.
    pub fn decode(bytes: &[u8]) -> Result<Published, Abort> {
        let mut r = Reader::new(bytes);
        let p = Published {
            kd: r.view()?,
            rho: r.key()?,
            t: read_values(&mut r, COMMIT_LEN)?,
            finals: read_sigs(&mut r)?,
        };
        if r.done() { Ok(p) } else { Err(Abort::Malformed) }
    }
}

/// The public key of rho and t in the encoding of FIPS 204, and t0 centred.
pub(super) fn public_key(rho: &[u8; 32], t: &[u32]) -> (Vec<u8>, Vec<i32>) {
    let mut polys = [[0u32; 256]; MAX_K];
    for i in 0..COMMIT_LEN {
        polys[i / 256][i % 256] = t[i];
    }
    let mut pk = vec![0u8; PK_LEN];
    mldsa::sign::split_public(Set::MlDsa65, rho, &mut polys, &mut pk);
    let mut t0 = vec![0i32; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        t0[i] = centre(polys[i / 256][i % 256]);
    }
    (pk, t0)
}
