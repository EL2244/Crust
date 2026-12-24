//! Section G: the prover's randomness and the salt, both derived with KMAC256, which makes no call to H.
use crate::oracle::*;
use crate::relation::Statement;
use crate::setup::Setup;
use fips204::traits::{SerDes, Signer};
use mldsa::native::{self, Set};
use prover::hash::{h, tweak, T_APP};
use tiny_keccak::{Hasher, IntoXof, Kmac};

pub type Bytes32 = [u8; 32];
pub const BUILD: &Bytes32 = include_bytes!(concat!(env!("OUT_DIR"), "/build_digest"));
fn kmac(key: &[u8], label: &[u8], parts: &[&[u8]]) -> Kmac { let mut k = Kmac::v256(key, label); for p in parts { k.update(p); } k }
fn prf(key: &[u8], label: &[u8], parts: &[&[u8]]) -> Bytes32 { let mut o = [0; 32]; kmac(key, label, parts).finalize(&mut o); o }
pub fn prover_key(seed: &Bytes32) -> Bytes32 { prf(seed, b"prover key", &[]) }
pub fn salt_key(shared: &Bytes32) -> Bytes32 { prf(shared, b"salt key", &[]) }

/// PRF(k; I). The transcript key sid is also the digest of the relation and shape, and it fixes the lengths of all fields.
pub fn coins(key: &Bytes32, build: &Bytes32, st: &Setup, mu: &Statement, witness: &[u64], tip: &Bytes32, fresh: &Bytes32, attempt: u64) -> Coins {
    Coins::xof(kmac(key, b"prover randomness", &[&bytes(&st.sid), build, &bytes(mu), &bytes(witness), tip, fresh, &attempt.to_le_bytes()]).into_xof())
}
/// A proof under the five rules. An attempt whose challenges are not good is followed by another, up to four in all.
pub fn prove_seeded(st: &Setup, key: &Bytes32, mu: &Statement, witness: &[u64], tip: &Bytes32, fresh: &Bytes32) -> Result<Vec<u8>, Reject> {
    (0..4).map(|n| crate::prove(st, mu, witness, &mut coins(key, BUILD, st, mu, witness, tip, fresh, n))).find(|r| *r != Err(Reject::NotGood)).unwrap_or(Err(Reject::NotGood))
}
/// The salt of the digest in the given place, 0 or 1, of a part.
pub fn salt(key: &Bytes32, st: &Setup, handle: &Bytes32, message: &Bytes32, tip: &Bytes32, fresh: &Bytes32, place: u8) -> Bytes32 {
    prf(key, b"salt", &[&bytes(&st.sid), handle, message, tip, fresh, &[place]])
}
// The wallet proof recomputes the next two hashes, with one call each.
fn call(domain: u64, k: &[u8], m: &[u8]) -> Bytes32 { bytes(&h(tweak(T_APP, 0, domain, 0), &words(k).try_into().unwrap(), &words(m).try_into().unwrap())).try_into().unwrap() }
/// The handle of a key: a hash of the scheme's name, the type "direct" and tr.
pub fn handle(st: &Setup, pk: &[u8]) -> Bytes32 {
    let name = crate::setup::shake256(&[b"ML-DSA, digest form", &[st.shape.set.k as u8], &st.instance.rho]);
    call(1, &[&bytes(&name[..3]), &b"direct\0\0"[..]].concat(), &native::h(pk, 64))
}
pub fn salted(message: &Bytes32, salt: &Bytes32) -> Bytes32 { call(2, &[0; 32], &[&message[..], salt].concat()) }

/// A signing device whose key uses the shared matrix. Signing is that of FIPS 204.
pub struct Device { set: Set, pub pk: Vec<u8>, sk: Vec<u8> }
impl Device {
    pub fn new(st: &Setup, seed: &Bytes32) -> Device {
        let (pk, sk) = native::keygen(&st.shape.set, &prf(seed, b"signing key", &[&st.instance.rho]), Some(&st.instance.rho));
        Device { set: st.shape.set, pk, sk }
    }
    pub fn sign(&self, ctx: &[u8], m: &[u8], random: &Bytes32) -> Vec<u8> {
        macro_rules! sign { ($set:ident) => { fips204::$set::PrivateKey::try_from_bytes(self.sk.clone().try_into().unwrap()).unwrap().try_sign_with_seed(random, m, ctx).unwrap().to_vec() } }
        if self.set.k == 6 { sign!(ml_dsa_65) } else { sign!(ml_dsa_87) }
    }
    /// Signs M until the signature has a witness.
    pub fn witness(&self, st: &Setup, m: &Bytes32, random: &Bytes32) -> (Statement, Vec<u64>) {
        (0u64..).find_map(|n| st.instance.witness(&self.pk, m, &self.sign(&st.instance.ctx, m, &prf(random, b"signing attempt", &[&n.to_le_bytes()])))).unwrap()
    }
}
/// The host's secrets: its own seed, and one that it shares with all who can prove the part.
pub struct Host { pub seed: Bytes32, pub shared: Bytes32 }
/// One finish: salt, signature and proof. The fresh bytes are the host's and the device's.
pub fn finish(st: &Setup, host: &Host, device: &Device, message: &Bytes32, place: u8, tip: &Bytes32, fresh: [&Bytes32; 2]) -> Result<(Statement, Vec<u8>), Reject> {
    let m = salted(message, &salt(&salt_key(&host.shared), st, &handle(st, &device.pk), message, tip, fresh[0], place));
    let (mu, witness) = device.witness(st, &m, fresh[1]);
    Ok((mu, prove_seeded(st, &prover_key(&host.seed), &mu, &witness, tip, fresh[0])?))
}
