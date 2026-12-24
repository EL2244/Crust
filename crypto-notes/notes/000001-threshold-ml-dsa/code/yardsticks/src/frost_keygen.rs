//! Key generation for FROST without a dealer, through an untrusted coordinator.
//!
//! It has the shape of ChillDKG, moved to Ed25519: each party deals a polynomial with a proof of
//! possession, shares are encrypted under Diffie-Hellman pads, and all parties sign the transcript. It
//! does not follow that draft's encodings and has no investigation or recovery.

use crate::frost::{
    Group, KeyShare, decompress, evaluate, evaluate_points, hash_to_scalar, point, scalar, torsion_free,
};
use crate::{Error, hash, misfit};
use curve25519_dalek::edwards::EdwardsPoint;
use curve25519_dalek::scalar::Scalar;
use curve25519_dalek::traits::Identity;
use zeroize::{Zeroize, Zeroizing};

/// A party's long-term key, which decrypts shares and signs transcripts.
pub struct HostKey(Box<Scalar>);

impl Drop for HostKey {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl HostKey {
    /// Derives the key from a seed.
    pub fn new(seed: &[u8; 32]) -> HostKey {
        HostKey(Box::new(hash_to_scalar(&[b"yardsticks/host", seed])))
    }

    /// The public key.
    pub fn public(&self) -> [u8; 32] {
        ct::open(EdwardsPoint::mul_base(&self.0).compress().to_bytes())
    }
}

/// What all parties agree on before they start: the threshold and the host keys in order.
#[derive(Clone)]
pub struct Session {
    threshold: usize,
    hosts: Vec<EdwardsPoint>,
    id: [u8; 64],
}

impl Session {
    /// Checks the parameters. Party i (from 1) holds the host key at position i - 1.
    pub fn new(threshold: u16, hosts: &[[u8; 32]]) -> Result<Session, Error> {
        let t = usize::from(threshold);
        if t < 2 || t > hosts.len() || hosts.len() > usize::from(u16::MAX) {
            return Err(Error::Threshold);
        }
        let mut points = Vec::with_capacity(hosts.len());
        for (i, host) in hosts.iter().enumerate() {
            if hosts[..i].contains(host) {
                return Err(Error::Malformed);
            }
            points.push(point(host)?);
        }
        let keys = hosts.concat();
        let id = hash(&[b"yardsticks/session", &threshold.to_le_bytes(), &keys]);
        Ok(Session { threshold: t, hosts: points, id })
    }

    fn parties(&self) -> usize {
        self.hosts.len()
    }

    /// The bytes of a transcript.
    fn transcript_length(&self) -> usize {
        160 * self.parties() + 32 * (self.threshold - 1)
    }

    /// The pad that hides the share from one dealer to one receiver.
    fn pad(&self, shared: &EdwardsPoint, ephemeral: &[u8], dealer: u16, receiver: u16) -> Scalar {
        hash_to_scalar(&[
            b"yardsticks/pad",
            &self.id,
            shared.compress().as_bytes(),
            ephemeral,
            &dealer.to_le_bytes(),
            &receiver.to_le_bytes(),
        ])
    }

    /// The digest of a transcript, which all parties sign.
    fn digest(&self, transcript: &[u8]) -> [u8; 64] {
        hash(&[b"yardsticks/transcript", &self.id, transcript])
    }

    /// Checks the signatures of a certificate on the digest of a transcript, and gives the place of the
    /// first that is false.
    fn check(&self, digest: &[u8; 64], certificate: &[u8]) -> Result<(), Error> {
        if certificate.len() != 64 * self.parties() {
            return Err(Error::Malformed);
        }
        for (i, signature) in certificate.as_chunks::<64>().0.iter().enumerate() {
            let id = i as u16 + 1;
            if !verify(AGREEMENT, &self.hosts[i], id, digest, signature) {
                return Err(Error::Cheater(id));
            }
        }
        Ok(())
    }
}

/// The challenge of the signatures below.
fn challenge(label: &[u8], r: &[u8], key: &[u8], id: &[u8], message: &[u8]) -> Scalar {
    hash_to_scalar(&[label, b"/challenge", r, key, id, message])
}

/// A Schnorr signature with a deterministic nonce, under a label and the signer's identifier.
fn sign(label: &[u8], secret: &Scalar, id: u16, message: &[u8]) -> [u8; 64] {
    let id = id.to_le_bytes();
    let key = EdwardsPoint::mul_base(secret).compress();
    let mut nonce = hash_to_scalar(&[label, b"/nonce", secret.as_bytes(), &id, message]);
    let r = EdwardsPoint::mul_base(&nonce).compress();
    let c = challenge(label, r.as_bytes(), key.as_bytes(), &id, message);
    let mut signature = [0u8; 64];
    signature[..32].copy_from_slice(r.as_bytes());
    signature[32..].copy_from_slice((nonce + c * secret).as_bytes());
    nonce.zeroize();
    signature
}

/// Checks such a signature: [z] B - [c] A must encode to R. Encodings are canonical, so R is compared
/// by its bytes. All values are public, so the product takes variable time.
fn verify(label: &[u8], key: &EdwardsPoint, id: u16, message: &[u8], signature: &[u8]) -> bool {
    let Ok(z) = scalar(&signature[32..]) else {
        return false;
    };
    let encoded = key.compress();
    let c = challenge(label, &signature[..32], encoded.as_bytes(), &id.to_le_bytes(), message);
    EdwardsPoint::vartime_double_scalar_mul_basepoint(&-c, key, &z).compress().as_bytes()[..]
        == signature[..32]
}

const POSSESSION: &[u8] = b"yardsticks/possession";
const AGREEMENT: &[u8] = b"yardsticks/agreement";

/// A party that has sent its dealing.
pub struct Dealt {
    session: Session,
    id: u16,
    own: Vec<u8>,
}

/// A party that has signed the transcript and waits for the certificate.
pub struct Signed {
    session: Session,
    transcript: [u8; 64],
    share: KeyShare,
}

/// Round one. The message holds T commitments, a proof of possession of the constant term, an
/// ephemeral key and N encrypted shares: 32 T + 96 + 32 N bytes. The seed alone guards the secrets of
/// the dealing, so it must be fresh and secret.
pub fn start(session: &Session, id: u16, seed: &[u8; 32]) -> Result<(Dealt, Vec<u8>), Error> {
    if id == 0 || usize::from(id) > session.parties() {
        return Err(Error::Malformed);
    }
    let draw = |k: usize| {
        let index = (k as u32).to_le_bytes();
        hash_to_scalar(&[b"yardsticks/keygen", seed, &session.id, &index])
    };
    let mut polynomial: Vec<Scalar> = (0..session.threshold).map(draw).collect();
    let mut ephemeral = draw(session.threshold);
    let ephemeral_key = EdwardsPoint::mul_base(&ephemeral).compress().to_bytes();
    let mut message = Vec::new();
    for c in &polynomial {
        message.extend_from_slice(EdwardsPoint::mul_base(c).compress().as_bytes());
    }
    message.extend_from_slice(&sign(POSSESSION, &polynomial[0], id, &session.id));
    message.extend_from_slice(&ephemeral_key);
    for (j, host) in session.hosts.iter().enumerate() {
        let receiver = j as u16 + 1;
        let pad = session.pad(&(host * ephemeral), &ephemeral_key, id, receiver);
        message.extend_from_slice((evaluate(&polynomial, receiver) + pad).as_bytes());
    }
    polynomial.zeroize();
    ephemeral.zeroize();
    ct::open_slice(&message);
    let mut own = message[..32].to_vec();
    own.extend_from_slice(&message[32 * session.threshold..32 * session.threshold + 96]);
    let dealt = Dealt { session: session.clone(), id, own };
    Ok((dealt, message))
}

/// The coordinator joins the N dealings into one transcript. For each dealer it keeps the commitment to
/// the constant term, the proof and the ephemeral key (128 bytes). It sums the other commitments and the
/// encrypted shares of each receiver.
pub fn combine(session: &Session, dealings: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
    let (t, n) = (session.threshold, session.parties());
    if dealings.len() != n {
        return Err(Error::Malformed);
    }
    let mut transcript = Vec::with_capacity(session.transcript_length());
    let mut commitments = vec![EdwardsPoint::identity(); t - 1];
    let mut shares = vec![Scalar::ZERO; n];
    for (i, dealing) in dealings.iter().enumerate() {
        let cheater = Error::Cheater(i as u16 + 1);
        if dealing.len() != 32 * t + 96 + 32 * n {
            return Err(misfit(i, dealing));
        }
        transcript.extend_from_slice(&dealing[..32]);
        transcript.extend_from_slice(&dealing[32 * t..32 * t + 96]);
        for k in 1..t {
            commitments[k - 1] += decompress(&dealing[32 * k..32 * k + 32]).map_err(|_| cheater)?;
        }
        for j in 0..n {
            let at = 32 * t + 96 + 32 * j;
            shares[j] += scalar(&dealing[at..at + 32]).map_err(|_| cheater)?;
        }
    }
    // Only the sums matter, so each is checked once. A sum outside the subgroup of prime order has a
    // summand outside it, and that summand names its dealer.
    for k in 1..t {
        if !torsion_free(&commitments[k - 1]) {
            for (i, dealing) in dealings.iter().enumerate() {
                if !torsion_free(&decompress(&dealing[32 * k..32 * k + 32])?) {
                    return Err(Error::Cheater(i as u16 + 1));
                }
            }
        }
    }
    for commitment in &commitments {
        transcript.extend_from_slice(commitment.compress().as_bytes());
    }
    for share in &shares {
        transcript.extend_from_slice(share.as_bytes());
    }
    Ok(transcript)
}

/// After round two the coordinator checks the N signatures on its own transcript, names a party whose
/// signature is false, and derives the group's public data, by which it later names a party whose
/// signature share is false. If the call passes, it sends all signatures in order to all.
pub fn group(session: &Session, transcript: &[u8], signatures: &[Vec<u8>]) -> Result<Group, Error> {
    let (t, n) = (session.threshold, session.parties());
    if transcript.len() != session.transcript_length() || signatures.len() != n {
        return Err(Error::Malformed);
    }
    if let Some(i) = signatures.iter().position(|signature| signature.len() != 64) {
        return Err(misfit(i, &signatures[i]));
    }
    session.check(&session.digest(transcript), &signatures.concat())?;
    // All parties signed the transcript after checking each of its points, so here the points are
    // decoded only to be added.
    let mut commitment = vec![EdwardsPoint::identity()];
    for entry in transcript[..128 * n].as_chunks::<128>().0 {
        commitment[0] += decompress(&entry[..32])?;
    }
    for entry in transcript[128 * n..128 * n + 32 * (t - 1)].as_chunks::<32>().0 {
        commitment.push(decompress(entry)?);
    }
    Ok(Group::from_commitment(&commitment, n as u16))
}

impl Dealt {
    /// Round two. The party checks all proofs, decrypts its share, checks it against the summed
    /// commitment and signs the transcript (64 bytes).
    pub fn sign(self, host: &HostKey, transcript: &[u8]) -> Result<(Signed, [u8; 64]), Error> {
        let session = self.session;
        let (t, n) = (session.threshold, session.parties());
        let me = usize::from(self.id) - 1;
        if transcript.len() != session.transcript_length()
            || transcript[128 * me..128 * (me + 1)] != self.own[..]
        {
            return Err(Error::Malformed);
        }
        let at = 128 * n + 32 * (t - 1) + 32 * me;
        let mut secret = Zeroizing::new(scalar(&transcript[at..at + 32])?);
        let mut commitment = vec![EdwardsPoint::identity()];
        for (i, entry) in transcript[..128 * n].as_chunks::<128>().0.iter().enumerate() {
            let dealer = i as u16 + 1;
            let cheater = Error::Cheater(dealer);
            let constant = point(&entry[..32]).map_err(|_| cheater)?;
            let ephemeral = point(&entry[96..]).map_err(|_| cheater)?;
            if !verify(POSSESSION, &constant, dealer, &session.id, &entry[32..96]) {
                return Err(cheater);
            }
            commitment[0] += constant;
            *secret -= session.pad(&(ephemeral * *host.0), &entry[96..], dealer, self.id);
        }
        for entry in transcript[128 * n..128 * n + 32 * (t - 1)].as_chunks::<32>().0 {
            commitment.push(point(entry)?);
        }
        // A party needs the image of its own share alone; the coordinator derives all of them.
        if ct::open(EdwardsPoint::mul_base(&secret) != evaluate_points(&commitment, self.id)) {
            return Err(Error::Malformed);
        }
        let transcript = session.digest(transcript);
        let signature = sign(AGREEMENT, &host.0, self.id, &transcript);
        let key = commitment[0].compress().to_bytes();
        let share = KeyShare::new(self.id, *secret, t, n, key);
        let signed = Signed { session, transcript, share };
        Ok((signed, signature))
    }
}

impl Signed {
    /// Accepts the key once all N parties have signed the same transcript. The certificate is their
    /// signatures in order. A false certificate gives the state back, so that the party can take the key
    /// from another copy of the certificate.
    #[allow(clippy::result_large_err)]
    pub fn finish(self, certificate: &[u8]) -> Result<KeyShare, (Signed, Error)> {
        match self.session.check(&self.transcript, certificate) {
            Ok(()) => Ok(self.share),
            Err(Error::Cheater(_)) => Err((self, Error::Invalid)),
            Err(error) => Err((self, error)),
        }
    }
}
