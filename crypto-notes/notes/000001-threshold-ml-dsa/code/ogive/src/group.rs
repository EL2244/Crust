//! The group that recovery data fix: the public key and the tables that follow from its row.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::describe::Terms;
use crate::nonce::Sampler;
use crate::params::Form;
use crate::params::K2;
use crate::params::Row;
use crate::score::Scale;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::PublicKey;
use mldsa::Set::MlDsa65;
use mldsa::SignedPoly;
use mldsa::ring;
use rime::parts;

/// The tables of steering, under the filter of the form.
enum Steering {
    /// The bound 1,250, for three signers.
    Tight(all_live::parts::Table),
    /// The bound 2,048, for two pairs.
    Wide(parts::Steering),
}

/// What steering picks for one place.
#[derive(Clone)]
pub(crate) struct Pick {
    /// The number of the offset, below 4,096.
    pub offset: u32,
    pub w1: Vec<Poly>,
    pub ctilde: [u8; 48],
    pub c: SignedPoly,
}

/// A public key with all that follows from the recovery data.
pub struct Group {
    pub(crate) terms: Terms,
    pub(crate) did: Digest,
    pub(crate) gid: Digest,
    pub(crate) sid: Digest,
    /// The identifiers that each party listed in round 3, and the image of each piece in the order of the blocks.
    pub(crate) ids: Vec<Vec<u8>>,
    pub(crate) images: Vec<Vec<Poly>>,
    pub(crate) a: Box<Matrix>,
    pub(crate) pk: Vec<u8>,
    pub(crate) tr: Digest,
    /// The public key as mldsa holds it, for the assembly of signatures.
    pub(crate) public: Box<PublicKey>,
    steering: Steering,
    pub(crate) sampler: Sampler,
    /// The constants of the score, which only three signers read.
    pub(crate) scale: Scale,
    /// The thresholds of Rime's test, which only two pairs read.
    pub(crate) trials: [u64; 64],
}

/// ExpandA, which fails with negligible chance.
pub(crate) fn matrix(rho: &[u8; 32]) -> Result<Box<Matrix>, Abort> {
    let (a, good) = mldsa::sample::try_expand_a(MlDsa65, rho);
    #[cfg(test)]
    let good = crate::switch::unless(crate::switch::Rare::Matrix, good);
    if good { Ok(Box::new(a)) } else { Err(Abort::Nobody) }
}
fn signed(p: &[Poly]) -> Vec<SignedPoly> {
    let mut out = vec![[0; 256]; p.len()];
    for l in 0..p.len() {
        for i in 0..256 {
            out[l][i] = p[l][i] as i32;
        }
    }
    out
}
fn unsigned(p: &[SignedPoly]) -> Vec<Poly> {
    let mut out = vec![[0; 256]; p.len()];
    for l in 0..p.len() {
        for i in 0..256 {
            out[l][i] = p[l][i] as u32;
        }
    }
    out
}
/// The public key of the sum of the images, and the low part t0.
fn public_key(rho: &[u8; 32], images: &[Vec<Poly>]) -> (Vec<u8>, Vec<SignedPoly>) {
    let (mut t, mut pk) = (vec![[0u32; 256]; K2], vec![0; MlDsa65.pk_len()]);
    for a in 0..images.len() {
        for l in 0..K2 {
            ring::add_assign(&mut t[l], &images[a][l]);
        }
    }
    let mut t0 = Vec::new();
    for l in 0..K2 {
        t0.push(mldsa::round::power2rounds(&t[l]).1);
    }
    mldsa::sign::split_public(MlDsa65, rho, &mut t, &mut pk);
    (pk, t0)
}

impl Group {
    /// The group of these terms and names, on images with values below q.
    pub(crate) fn new(
        terms: &Terms,
        did: &Digest,
        gid: &Digest,
        rho: &[u8; 32],
        sid: &Digest,
        ids: Vec<Vec<u8>>,
        images: Vec<Vec<Poly>>,
    ) -> Result<Self, Abort> {
        let a = matrix(rho)?;
        let (pk, t0) = public_key(rho, &images);
        let tr = mldsa::hash::tr(&pk);
        let public = match PublicKey::with_matrix(MlDsa65, &pk, &a, &tr) {
            Some(key) => Box::new(key),
            None => return Err(Abort::Nobody),
        };
        let steering = if terms.form == Form::Three {
            Steering::Tight(all_live::parts::table(&a, &t0))
        } else {
            Steering::Wide(parts::steering(&parts::expand_a(65, rho), &t0))
        };
        Ok(Self {
            did: *did,
            gid: *gid,
            sid: *sid,
            ids,
            images,
            a,
            pk,
            tr,
            public,
            steering,
            sampler: Sampler::new(&terms.row),
            scale: Scale::new(&terms.row),
            trials: parts::trials(64 * terms.row.v),
            terms: terms.clone(),
        })
    }
    /// The public key, in the encoding of FIPS 204.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }
    /// The name of the key.
    pub fn gid(&self) -> &Digest {
        &self.gid
    }
    /// The name of the group description.
    pub fn description_id(&self) -> &Digest {
        &self.did
    }
    /// The form of signing.
    pub fn form(&self) -> Form {
        self.terms.form
    }
    /// The parameters.
    pub fn row(&self) -> &Row {
        &self.terms.row
    }
    /// The number T of approvers that a list names.
    pub fn approvers(&self) -> usize {
        usize::from(self.terms.t)
    }
    /// Whether a set of parties can take part in a pool.
    pub fn serves(&self, s: Parties) -> bool {
        self.terms.serves(s)
    }
    /// Steer on the message hash mu and a vector w with values below q.
    pub(crate) fn steer(&self, mu: &Digest, w: &[Poly]) -> Option<Pick> {
        let hid = self.terms.row.hid;
        match &self.steering {
            Steering::Tight(t) => match all_live::parts::steer(t, hid, mu, w) {
                Some(p) => Some(Pick { offset: p.offset, w1: p.w1, ctilde: p.hash, c: ring::centred(&p.c) }),
                None => None,
            },
            Steering::Wide(t) => match parts::steer(65, t, hid, mu, &signed(w)) {
                Some(p) => {
                    let mut ctilde = [0; 48];
                    ctilde.copy_from_slice(&p.ctilde);
                    Some(Pick { offset: p.shift, w1: unsigned(&p.w1), ctilde, c: p.c })
                }
                None => None,
            },
        }
    }
}
