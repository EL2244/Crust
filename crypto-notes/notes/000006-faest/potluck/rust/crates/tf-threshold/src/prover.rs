//! FAEST's prover inside the black box, up to the point where the message is needed.
//!
//! [`start`] is steps S1 and S2 of `docs/protocols/threshold.md`, and [`prove`] is steps S3 to S6.
//! What happens to the remaining secrets is up to the caller.

use crate::codec::{Reader, encode, take_rows};
use crate::session::{self, Session};
use crate::{KeyShare, PartySet, Sid, keygen};
use faest::challenge::Chall3;
use faest::hash::{self, Chall2, Digest, Iv};
use faest::params::{DEGREE, N_MASK, N_MULT};
use faest::signature::Signature;
use faest::tree::{Opening, Tree};
use faest::vole::{Correlation, VoleHash};
use faest::{Params, PublicKey};
use std::array::from_fn;
use tf_circuit::vole::{self, VoleCommitment};
use tf_circuit::{owf, quicksilver};
use tf_core::{BitMatrix, Gf128, ct};
use tf_mpc::{Abb, Input, Shared};
use tf_net::{Error, Result, cheat, ensure};

/// The proof coefficients `a_0` to `a_6`.
pub(crate) type Coefficients = [Gf128; DEGREE];

/// The part of a signature that is known before the message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Public {
    pub sid: Sid,
    pub signers: PartySet,
    pub iv_pre: Iv,
    /// For each vector, the XOR of its leaves' commitments. An opening determines all of them but one.
    commitment_sums: Vec<u8>,
    pub c: BitMatrix,
    pub c_mult: BitMatrix,
    pub d: BitMatrix,
    pub u_tilde: [Gf128; 4],
    pub chall2: Chall2,
}

tf_core::spare!(Public { sid, signers, iv_pre, commitment_sums, c, c_mult, d, u_tilde, chall2 });

impl Public {
    /// Fails unless this has the shape that `params` requires.
    pub fn check(&self, params: &Params) -> Result<()> {
        let fits = self.commitment_sums.len() == params.tau() * params.leaf_commitment_bytes();
        fits.then_some(()).ok_or(Error::Refused("the presignature is for another parameter set"))
    }

    pub fn iv(&self, key: &PublicKey, mu: &Digest) -> Iv {
        hash::iv(&self.iv_pre, &key.label_for(mu))
    }

    /// The signature on `mu` with proof `a`. `nodes` are the values of the nodes that `chall3` reveals.
    pub fn complete(
        &self,
        key: &PublicKey,
        mu: &Digest,
        a: Coefficients,
        ctr: u32,
        chall3: Chall3,
        nodes: Vec<Gf128>,
    ) -> Vec<u8> {
        // With a vector's sum in the place of its hidden commitment, the vector sums to that commitment.
        let mut opening = Opening { hidden_commitments: self.commitment_sums.clone(), nodes };
        let tree = Tree::reconstruct(&key.scheme.params, &opening, chall3, &self.iv(key, mu));
        opening.hidden_commitments = vector_sums(&key.scheme.params, &tree.leaf_commitments);
        Signature {
            c: self.c.clone(),
            c_mult: self.c_mult.clone(),
            u_tilde: self.u_tilde,
            d: self.d.clone(),
            a: from_fn(|j| a[j + 1]),
            opening,
            chall3,
            iv_pre: self.iv_pre,
            ctr,
        }
        .to_bytes(key, mu)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let [c, c_mult, d] = [&self.c, &self.c_mult, &self.d].map(BitMatrix::to_bytes);
        let (signers, u_tilde) = (self.signers.to_bytes(), encode(&self.u_tilde));
        [
            &self.sid[..],
            &signers,
            &self.iv_pre,
            &self.commitment_sums,
            &c,
            &c_mult,
            &d,
            &u_tilde,
            &self.chall2,
        ]
        .concat()
    }

    pub fn read(reader: &mut Reader, params: &Params) -> Result<Self> {
        Ok(Self {
            sid: reader.array()?,
            signers: PartySet::from_bytes(reader.array()?),
            iv_pre: reader.array()?,
            commitment_sums: reader.bytes(params.tau() * params.leaf_commitment_bytes())?.to_vec(),
            c: reader.matrix(params.tau() - 1, params.ell())?,
            c_mult: reader.matrix(N_MASK, N_MULT)?,
            d: reader.matrix(1, params.ell())?,
            u_tilde: reader.element_array()?,
            chall2: reader.array()?,
        })
    }
}

/// The XOR of the commitments of each vector's leaves.
fn vector_sums(params: &Params, leaf_commitments: &[u8]) -> Vec<u8> {
    let width = params.leaf_commitment_bytes() / 16;
    let mut commitments = leaf_commitments.as_chunks().0.chunks_exact(width);
    let mut sums = vec![Gf128::ZERO; params.tau() * width];
    for (i, sum) in sums.chunks_exact_mut(width).enumerate() {
        for commitment in commitments.by_ref().take(params.vector_leaves(i)) {
            sum.iter_mut().zip(commitment).for_each(|(sum, &block)| *sum ^= Gf128::from_bytes(block));
        }
    }
    encode(&sums)
}

/// A batch whose inputs are fixed and whose IVs are known.
pub(crate) struct Started {
    /// The key, `xi` and their tag, which [`prove`] has yet to check.
    secrets: Shared,
    iv_pres: Vec<Iv>,
    ivs: Vec<Iv>,
    /// The signers' inputs, indexed by presignature and then by signer.
    pub inputs: Vec<Vec<Shared>>,
}

/// One presignature, with the secrets that the signature will partly reveal.
pub(crate) struct Proved {
    pub public: Public,
    /// Row `n - 1` is tree node `n`; the root is left out.
    pub nodes: Shared,
    /// The proof coefficients, one to a row.
    pub a: Shared,
}

/// Takes all inputs of the batch and tosses the IVs.
///
/// A signer inputs `own`: for each presignature, `rows` rows of 128 bits, or nothing if `rows` is 0.
/// The first `t` signers input their key shares.
pub(crate) fn start(
    abb: &mut dyn Abb,
    key: &KeyShare,
    session: &Session,
    rows: usize,
    own: Option<Vec<BitMatrix>>,
) -> Result<Started> {
    keygen::check_box(abb, key.threshold())?;
    let count = session.sids().len();
    let per_signer = if rows == 0 { 0 } else { count };
    let mut own = own.unwrap_or_default();
    assert_eq!(own.len(), if session.is_signer() { per_signer } else { 0 });

    abb.net().meter().stage("inputs");
    let contributors = PartySet::new(session.signers().iter().take(key.threshold()));
    if contributors.contains(key.me()) {
        let mut summands = key.summands(contributors);
        cheat::point_elements("key share", &mut summands);
        own.push(BitMatrix::from_elements(&summands));
    }
    let me = abb.net().me();
    let mut inputs = Vec::new();
    let input =
        |owner, rows, i: usize| Input { owner, shape: (rows, 128), value: (owner == me).then(|| &own[i]) };
    for i in 0..per_signer {
        inputs.extend(session.signer_positions().map(|owner| input(owner, rows, i)));
    }
    let positions = contributors.positions_in(session.committee());
    inputs.extend(positions.map(|owner| input(owner, 3, own.len().saturating_sub(1))));
    let shared = abb.input(&inputs);
    own.iter_mut().for_each(|input| ct::wipe(input.words_mut()));
    let mut shared = shared?.into_iter();
    let inputs = (0..per_signer).map(|_| shared.by_ref().take(session.signers().len()).collect()).collect();
    let secrets = sum(&shared.collect::<Vec<_>>());

    // No product comes before this opening, so the box has none to verify.
    let coins = abb.random(count, 128)?;
    let opened = abb.open(&[&coins])?;
    let iv_pres: Vec<Iv> = opened[0].to_elements().into_iter().map(Gf128::to_bytes).collect();
    let ivs = iv_pres.iter().map(|iv_pre| hash::iv(iv_pre, session.label())).collect();
    Ok(Started { secrets, iv_pres, ivs, inputs })
}

/// Commits, checks the key, and answers the first two challenges, which are hashed in the clear and compared.
pub(crate) fn prove(
    abb: &mut dyn Abb,
    key: &KeyShare,
    session: &Session,
    started: &Started,
) -> Result<Vec<Proved>> {
    let (public_key, Started { secrets, iv_pres, ivs, .. }) = (key.public_key(), started);
    let params = &public_key.scheme.params;

    // Until the key check the witness may be invalid, so nothing may reveal, store or abort on it.
    abb.net().meter().stage("tree");
    let mut encryption = owf::Encryption::new(abb, params, &secrets.select_rows([0]), &public_key.x);
    let voles = vole::vole_commit(abb, params, session.round_price(), ivs, &mut encryption)?;
    let witness = encryption.witness(abb)?;

    abb.net().meter().stage("quicksilver");
    let v: Vec<_> = voles.iter().map(|vole| &vole.v).collect();
    let constraints = quicksilver::coefficients(abb, params, public_key, &witness, &v)?;

    // Signing with a shifted key would leak the real one.
    abb.net().meter().stage("key-check");
    let masked = keygen::masked_tag_error(abb, secrets)?;

    // The box verifies everything above before it opens anything. The rest is linear. The key check
    // must be opened on its own, before anything else that depends on the key.
    abb.net().meter().stage("open");
    ensure(abb.open(&[&masked])?[0].to_elements() == [Gf128::ZERO], "the tag of the key shares")?;
    let d: Vec<_> = voles.iter().map(|vole| vole.u.clone() ^ &witness).collect();
    let outputs =
        voles.iter().zip(&d).flat_map(|(vole, d)| [&vole.leaf_commitments, &vole.c, &vole.c_mult, d]);
    let commitments = abb.open(&outputs.collect::<Vec<_>>())?;

    abb.net().meter().stage("respond");
    let (mut chall1s, mut hashes) = (Vec::new(), Vec::new());
    for (i, [leaf_commitments, c, c_mult, _]) in commitments.as_chunks().0.iter().enumerate() {
        let com = hash::commitment(params, &leaf_commitments.to_bytes());
        chall1s.push(hash::chall1(session.label(), &com, c, c_mult, &iv_pres[i]));
        hashes.push(on_planes(&voles[i], |_, correlation| {
            let VoleHash { u, v } = correlation.hash(&chall1s[i]);
            BitMatrix::from_elements([u, v].as_flattened())
        }));
    }
    session::compare(abb.net(), chall1s.as_flattened(), "agreement on the first challenge")?;
    let hashes = abb.open(&hashes.iter().collect::<Vec<_>>())?.into_iter().map(|hash| {
        let hash: [_; 8] = take_rows(hash);
        VoleHash { u: from_fn(|j| hash[j]), v: from_fn(|j| hash[4 + j]) }
    });
    let hashes: Vec<_> = hashes.collect();
    let chall2s: Vec<_> =
        (0..hashes.len()).map(|i| hash::chall2(&chall1s[i], &hashes[i], &commitments[4 * i + 3])).collect();
    session::compare(abb.net(), chall2s.as_flattened(), "agreement on the second challenge")?;

    let mut commitments = commitments.into_iter();
    let proved = voles.into_iter().zip(hashes).enumerate().map(|(i, (vole, hash))| {
        let [leaf_commitments, c, c_mult, d] = from_fn(|_| commitments.next().expect("four outputs each"));
        let chall2 = chall2s[i];
        let a = on_planes(&vole, |plane, correlation| {
            let (rows, count) = (constraints[i].planes()[plane].to_elements(), params.constraints());
            let rows: Vec<_> =
                (0..count).map(|constraint| from_fn(|j| rows[j * count + constraint])).collect();
            BitMatrix::from_elements(&faest::quicksilver::respond(&chall2, &rows, correlation))
        });
        let (sid, signers, iv_pre) = (session.sids()[i], session.signers(), iv_pres[i]);
        let commitment_sums = vector_sums(params, &leaf_commitments.to_bytes());
        let public = Public { sid, signers, iv_pre, commitment_sums, c, c_mult, d, u_tilde: hash.u, chall2 };
        Proved { public, nodes: vole.nodes.select_rows(1..params.nodes()), a }
    });
    Ok(proved.collect())
}

/// The sum of at least one secret.
pub(crate) fn sum(terms: &[Shared]) -> Shared {
    terms[1..].iter().fold(terms[0].clone(), |sum, term| sum ^ term)
}

/// Applies one of the single signer's F2-linear functions to a secret VOLE, plane by plane.
fn on_planes(vole: &VoleCommitment, linear: impl Fn(usize, &Correlation) -> BitMatrix) -> Shared {
    let correlation = |plane: usize| Correlation {
        u: vole.u.planes()[plane].clone(),
        v: vole.v.planes()[plane].to_elements(),
        u_bar: take_rows(vole.u_bar.planes()[plane].clone()),
        v_bar: take_rows(vole.v_bar.planes()[plane].clone()),
    };
    Shared::from_planes((0..vole.u.planes().len()).map(|plane| linear(plane, &correlation(plane))).collect())
}
