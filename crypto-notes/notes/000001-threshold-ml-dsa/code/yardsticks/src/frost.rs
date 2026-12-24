//! FROST(Ed25519, SHA-512), as RFC 9591 specifies it.
//!
//! Each party commits to two nonces before the message is known. The coordinator checks the list of
//! commitments and hands it to the signers, and each signer then answers the message with one scalar. The
//! output is an ordinary Ed25519 signature.

use crate::{Error, hash};
use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};
use curve25519_dalek::scalar::Scalar;
use curve25519_dalek::traits::{Identity, IsIdentity, VartimeMultiscalarMul};
use zeroize::{Zeroize, Zeroizing};

const CONTEXT: &[u8] = b"FROST-ED25519-SHA512-v1";

/// Bytes of one entry of the commitment list as it is sent: an identifier in two bytes and two points.
/// The hashes of RFC 9591 (4.3) take the identifier as a scalar of 32 bytes.
const ENTRY: usize = 66;

pub(crate) fn hash_to_scalar(parts: &[&[u8]]) -> Scalar {
    Scalar::from_bytes_mod_order_wide(&hash(parts))
}

/// Decodes a point with no check of its order, for a sum whose order is checked afterwards.
pub(crate) fn decompress(bytes: &[u8]) -> Result<EdwardsPoint, Error> {
    let encoded = CompressedEdwardsY::from_slice(bytes).map_err(|_| Error::Malformed)?;
    encoded.decompress().ok_or(Error::Malformed)
}

/// Whether a point lies in the subgroup of prime order L: [L - 1] P = -P holds exactly when [L] P is the
/// identity. The points are public, so the product takes variable time.
pub(crate) fn torsion_free(point: &EdwardsPoint) -> bool {
    EdwardsPoint::vartime_double_scalar_mul_basepoint(&-Scalar::ONE, point, &Scalar::ZERO) == -point
}

/// Decodes a point. It refuses the identity and any point outside the subgroup of prime order
/// (RFC 9591, 6.1). Every non-canonical encoding decodes to such a point, or to none.
pub(crate) fn point(bytes: &[u8]) -> Result<EdwardsPoint, Error> {
    let decoded = decompress(bytes)?;
    if decoded.is_identity() || !torsion_free(&decoded) {
        return Err(Error::Malformed);
    }
    Ok(decoded)
}

pub(crate) fn scalar(bytes: &[u8]) -> Result<Scalar, Error> {
    let bytes: [u8; 32] = bytes.try_into().map_err(|_| Error::Malformed)?;
    let value = Scalar::from_canonical_bytes(bytes);
    // The bytes may be secret, and a refusal is public.
    if ct::open(value.is_some().unwrap_u8()) == 1 {
        Ok(value.unwrap_or(Scalar::ZERO))
    } else {
        Err(Error::Malformed)
    }
}

/// Evaluates a polynomial, lowest coefficient first, at a party's identifier.
pub(crate) fn evaluate(coefficients: &[Scalar], id: u16) -> Scalar {
    let x = Scalar::from(id);
    coefficients.iter().rev().fold(Scalar::ZERO, |sum, c| sum * x + c)
}

/// Multiplies a public point by a small public number, by doubling and adding.
fn times(point: &EdwardsPoint, x: u16) -> EdwardsPoint {
    let mut product = EdwardsPoint::identity();
    for bit in (0..16 - x.leading_zeros()).rev() {
        product = product + product;
        if (x >> bit) & 1 == 1 {
            product += point;
        }
    }
    product
}

/// Evaluates a polynomial in the exponent at a party's identifier, by Horner's rule. All inputs are
/// public.
pub(crate) fn evaluate_points(commitment: &[EdwardsPoint], id: u16) -> EdwardsPoint {
    let mut value = EdwardsPoint::identity();
    for c in commitment.iter().rev() {
        value = times(&value, id) + c;
    }
    value
}

/// The public data that the coordinator keeps: the threshold, the group key and the public image of each
/// share, by which it names a party whose signature share is false.
#[derive(Clone, PartialEq, Eq)]
pub struct Group {
    threshold: usize,
    key: EdwardsPoint,
    encoded: [u8; 32],
    shares: Vec<EdwardsPoint>,
}

impl Group {
    /// Derives the public data from the commitment to the sharing polynomial (RFC 9591, C.2).
    pub(crate) fn from_commitment(commitment: &[EdwardsPoint], parties: u16) -> Group {
        Group {
            threshold: commitment.len(),
            key: commitment[0],
            encoded: commitment[0].compress().to_bytes(),
            shares: (1..=parties).map(|id| evaluate_points(commitment, id)).collect(),
        }
    }

    /// The Ed25519 public key of the group.
    pub fn key(&self) -> [u8; 32] {
        self.encoded
    }

    /// Before the message is known: decodes and checks a commitment list, and names the party whose
    /// point fails first.
    pub fn prepare(&self, list: &[u8]) -> Result<Signers, Error> {
        Signers::parse(self.threshold, self.shares.len(), list)
    }
}

/// One party's share of the signing key, with the public values that signing needs. Identifiers run
/// from 1. The share lies in a box, so that a move leaves no copy of it.
pub struct KeyShare {
    id: u16,
    secret: Box<Scalar>,
    threshold: usize,
    parties: usize,
    key: [u8; 32],
}

impl Drop for KeyShare {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

/// The two nonces of one session. Signing consumes them, so that they answer one message.
pub struct Nonces {
    hiding: Box<Scalar>,
    binding: Box<Scalar>,
    commitment: [u8; 64],
}

impl Drop for Nonces {
    fn drop(&mut self) {
        self.hiding.zeroize();
        self.binding.zeroize();
    }
}

/// A commitment list, decoded and checked, with what follows from it before the message is known.
pub struct Signers {
    ids: Vec<u16>,
    hiding: Vec<EdwardsPoint>,
    binding: Vec<EdwardsPoint>,
    hiding_sum: EdwardsPoint,
    list_hash: [u8; 64],
}

/// A party's nonces with a checked commitment list, waiting for the message.
pub struct Prepared {
    id: u16,
    nonces: Nonces,
    signers: Signers,
    position: usize,
    lagrange: Scalar,
}

/// Shares the constant term of a polynomial, given by its coefficients, among the parties
/// (RFC 9591, Appendix C). The threshold is the number of coefficients. A zero constant term would make
/// the group key the identity, and a zero top coefficient would lower the threshold, so both are refused.
pub fn deal_polynomial(coefficients: &[[u8; 32]], parties: u16) -> Result<(Group, Vec<KeyShare>), Error> {
    let t = coefficients.len();
    if t < 2 || t > usize::from(parties) {
        return Err(Error::Threshold);
    }
    let mut polynomial = Zeroizing::new(Vec::with_capacity(t));
    for c in coefficients {
        polynomial.push(scalar(c)?);
    }
    if ct::open((polynomial[0] == Scalar::ZERO) | (polynomial[t - 1] == Scalar::ZERO)) {
        return Err(Error::Malformed);
    }
    let commitment: Vec<EdwardsPoint> = polynomial.iter().map(EdwardsPoint::mul_base).collect();
    let group = Group::from_commitment(&commitment, parties);
    let shares = (1..=parties)
        .map(|id| KeyShare::new(id, evaluate(&polynomial, id), t, usize::from(parties), group.encoded))
        .collect();
    Ok((group, shares))
}

/// A trusted dealer makes a fresh key from a seed, which it hashes with the threshold and the number of
/// parties.
pub fn deal(seed: &[u8; 32], threshold: u16, parties: u16) -> Result<(Group, Vec<KeyShare>), Error> {
    let setting = [threshold.to_le_bytes(), parties.to_le_bytes()].concat();
    let mut coefficients: Vec<[u8; 32]> = (0..threshold)
        .map(|k| hash_to_scalar(&[b"yardsticks/deal", seed, &setting, &k.to_le_bytes()]).to_bytes())
        .collect();
    let dealt = deal_polynomial(&coefficients, parties);
    coefficients.zeroize();
    dealt
}

impl Signers {
    /// Parses a list: for each signer, in ascending order of identifiers, its identifier and its two
    /// commitments. Each point is decoded and checked (RFC 9591, 5.2), and a point that fails names its
    /// party.
    fn parse(threshold: usize, parties: usize, list: &[u8]) -> Result<Signers, Error> {
        if !list.len().is_multiple_of(ENTRY) {
            return Err(Error::Malformed);
        }
        let count = list.len() / ENTRY;
        if count < threshold || count > parties {
            return Err(Error::Threshold);
        }
        let (mut ids, mut hiding, mut binding) = (Vec::new(), Vec::new(), Vec::new());
        // The list as RFC 9591 encodes it for its hash (4.3), with each identifier as a scalar.
        let mut encoded = Vec::with_capacity(96 * count);
        for entry in list.as_chunks::<ENTRY>().0 {
            let id = u16::from_le_bytes([entry[0], entry[1]]);
            if id <= ids.last().copied().unwrap_or(0) || usize::from(id) > parties {
                return Err(Error::Malformed);
            }
            ids.push(id);
            hiding.push(point(&entry[2..34]).map_err(|_| Error::Cheater(id))?);
            binding.push(point(&entry[34..]).map_err(|_| Error::Cheater(id))?);
            encoded.extend_from_slice(Scalar::from(id).as_bytes());
            encoded.extend_from_slice(&entry[2..]);
        }
        let hiding_sum = hiding.iter().fold(EdwardsPoint::identity(), |sum, p| sum + p);
        let list_hash = hash(&[CONTEXT, b"com", &encoded]);
        Ok(Signers { ids, hiding, binding, hiding_sum, list_hash })
    }

    /// The binding factors, the group commitment and the challenge for a message (RFC 9591, 4.4 to 4.6).
    fn bind(&self, key: &[u8; 32], message: &[u8]) -> (Vec<Scalar>, EdwardsPoint, Scalar) {
        let message_hash = hash(&[CONTEXT, b"msg", message]);
        let mut factors = Vec::with_capacity(self.ids.len());
        for id in &self.ids {
            let id = Scalar::from(*id);
            factors.push(hash_to_scalar(&[
                CONTEXT,
                b"rho",
                key,
                &message_hash,
                &self.list_hash,
                id.as_bytes(),
            ]));
        }
        let commitment = EdwardsPoint::vartime_multiscalar_mul(&factors, &self.binding) + self.hiding_sum;
        let challenge = hash_to_scalar(&[commitment.compress().as_bytes(), key, message]);
        (factors, commitment, challenge)
    }

    /// The Lagrange coefficient at zero of the signer at this position.
    fn lagrange(&self, position: usize) -> Scalar {
        let x = Scalar::from(self.ids[position]);
        let (mut numerator, mut denominator) = (Scalar::ONE, Scalar::ONE);
        for (other, id) in self.ids.iter().enumerate() {
            if other != position {
                numerator *= Scalar::from(*id);
                denominator *= Scalar::from(*id) - x;
            }
        }
        numerator * denominator.invert()
    }
}

impl KeyShare {
    pub(crate) fn new(id: u16, secret: Scalar, threshold: usize, parties: usize, key: [u8; 32]) -> KeyShare {
        KeyShare { id, secret: Box::new(secret), threshold, parties, key }
    }

    /// The identifier of the party.
    pub fn id(&self) -> u16 {
        self.id
    }

    /// The Ed25519 public key of the group.
    pub fn key(&self) -> [u8; 32] {
        self.key
    }

    /// Round one, before the message: draws two nonces from 64 fresh random bytes and returns them with
    /// their commitment (RFC 9591, 5.1).
    pub fn commit(&self, random: &[u8; 64]) -> (Nonces, [u8; 64]) {
        let secret = self.secret.as_bytes();
        let mut nonces = Nonces {
            hiding: Box::new(hash_to_scalar(&[CONTEXT, b"nonce", &random[..32], secret])),
            binding: Box::new(hash_to_scalar(&[CONTEXT, b"nonce", &random[32..], secret])),
            commitment: [0; 64],
        };
        nonces.commitment[..32].copy_from_slice(EdwardsPoint::mul_base(&nonces.hiding).compress().as_bytes());
        nonces.commitment[32..]
            .copy_from_slice(EdwardsPoint::mul_base(&nonces.binding).compress().as_bytes());
        ct::open_slice(&nonces.commitment);
        let commitment = nonces.commitment;
        (nonces, commitment)
    }

    /// Checks the commitment list before the message is known. The party refuses a list that does not
    /// hold its own commitment.
    pub fn prepare(&self, nonces: Nonces, list: &[u8]) -> Result<Prepared, Error> {
        let signers = Signers::parse(self.threshold, self.parties, list)?;
        let position = signers.ids.binary_search(&self.id).map_err(|_| Error::Malformed)?;
        if list[ENTRY * position + 2..ENTRY * (position + 1)] != nonces.commitment {
            return Err(Error::Malformed);
        }
        let lagrange = signers.lagrange(position);
        Ok(Prepared { id: self.id, nonces, signers, position, lagrange })
    }

    /// Round two: answers the message with a signature share (RFC 9591, 5.2). The caller approves the
    /// message first (RFC 9591, 7.7).
    pub fn sign(&self, prepared: Prepared, message: &[u8]) -> Result<[u8; 32], Error> {
        if prepared.id != self.id {
            return Err(Error::Malformed);
        }
        let (factors, _, challenge) = prepared.signers.bind(&self.key, message);
        let nonces = &prepared.nonces;
        let share = *nonces.hiding
            + *nonces.binding * factors[prepared.position]
            + prepared.lagrange * *self.secret * challenge;
        Ok(share.to_bytes())
    }
}

/// The commitment list that the coordinator sends, from the commitments in ascending order of
/// identifiers.
pub fn list(commitments: &[(u16, [u8; 64])]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(ENTRY * commitments.len());
    for (id, commitment) in commitments {
        bytes.extend_from_slice(&id.to_le_bytes());
        bytes.extend_from_slice(commitment);
    }
    bytes
}

/// Adds the shares, given in the order of the list, into a signature (RFC 9591, 5.3). If the signature
/// fails, each share is checked alone and the first false one is named.
pub fn aggregate(
    group: &Group,
    signers: &Signers,
    message: &[u8],
    shares: &[[u8; 32]],
) -> Result<[u8; 64], Error> {
    // A list that another group prepared may name parties that this group does not have.
    let last = signers.ids.last().map_or(0, |id| usize::from(*id));
    if shares.len() != signers.ids.len() || last > group.shares.len() {
        return Err(Error::Malformed);
    }
    let mut decoded = Vec::with_capacity(shares.len());
    for (share, id) in shares.iter().zip(&signers.ids) {
        decoded.push(scalar(share).map_err(|_| Error::Cheater(*id))?);
    }
    let (factors, commitment, challenge) = signers.bind(&group.encoded, message);
    let response: Scalar = decoded.iter().sum();
    if EdwardsPoint::vartime_double_scalar_mul_basepoint(&-challenge, &group.key, &response) != commitment {
        for (i, id) in signers.ids.iter().enumerate() {
            let own = signers.hiding[i] + signers.binding[i] * factors[i];
            let key_part = group.shares[usize::from(*id) - 1] * (challenge * signers.lagrange(i));
            if EdwardsPoint::mul_base(&decoded[i]) != own + key_part {
                return Err(Error::Cheater(*id));
            }
        }
        return Err(Error::Invalid);
    }
    let mut signature = [0u8; 64];
    signature[..32].copy_from_slice(commitment.compress().as_bytes());
    signature[32..].copy_from_slice(response.as_bytes());
    Ok(signature)
}
