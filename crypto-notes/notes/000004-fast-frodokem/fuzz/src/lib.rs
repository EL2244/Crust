//! Runs the crate and liboqs on the same inputs. An input names a parameter set, a seed and a list of
//! edits. The seed gives a valid key and ciphertext, and the edits change one message. [`transcript`] is
//! all that an implementation then returns.

#[cfg(feature = "liboqs")]
pub mod liboqs;
pub mod ours;

use fastfrodo::frodo::{self, ephemeral};
use sha3::digest::ExtendableOutput;

/// Bytes of one read of the random source.
pub const DRAW: usize = 112;
pub const TARGETS: [&str; 5] = ["draws", "from_seed", "private_key", "public_key", "ciphertext"];

#[derive(Clone, Copy)]
pub enum Set {
    Standard(&'static frodo::Algorithm),
    Ephemeral(&'static ephemeral::Algorithm),
}

pub static SETS: [Set; 12] = [
    Set::Standard(&frodo::FRODO_640_AES),
    Set::Standard(&frodo::FRODO_640_SHAKE),
    Set::Standard(&frodo::FRODO_976_AES),
    Set::Standard(&frodo::FRODO_976_SHAKE),
    Set::Standard(&frodo::FRODO_1344_AES),
    Set::Standard(&frodo::FRODO_1344_SHAKE),
    Set::Ephemeral(&ephemeral::EFRODO_640_AES),
    Set::Ephemeral(&ephemeral::EFRODO_640_SHAKE),
    Set::Ephemeral(&ephemeral::EFRODO_976_AES),
    Set::Ephemeral(&ephemeral::EFRODO_976_SHAKE),
    Set::Ephemeral(&ephemeral::EFRODO_1344_AES),
    Set::Ephemeral(&ephemeral::EFRODO_1344_SHAKE),
];

/// The sizes of a set in bytes, taken from the draft's tables rather than the crate.
pub struct Sizes {
    pub n: usize,
    pub secret: usize,
    pub seed: usize,
    pub public: usize,
    pub private: usize,
    pub ciphertext: usize,
    /// The largest absolute value that the sampler returns.
    pub bound: i16,
}

impl Set {
    pub fn name(self) -> &'static str {
        match self {
            Self::Standard(alg) => alg.name(),
            Self::Ephemeral(alg) => alg.name(),
        }
    }

    pub fn sizes(self) -> Sizes {
        let (n, log_q, secret, bound) = match self.name().split('-').nth(1) {
            Some("640") => (640, 15, 16, 12),
            Some("976") => (976, 16, 24, 10),
            _ => (1344, 16, 32, 6),
        };
        let (se, salt) = if let Self::Standard(_) = self { (2 * secret, 2 * secret) } else { (secret, 0) };
        let public = 16 + n * log_q;
        let (private, ciphertext) = (2 * secret + public + 16 * n, (n + 8) * log_q + salt);
        Sizes { n, secret, seed: secret + se + 16, public, private, ciphertext, bound }
    }

    /// The hash of a public key.
    pub fn pkh(self, public: &[u8]) -> Vec<u8> {
        let mut out = vec![0; self.sizes().secret];
        match self.sizes().n {
            640 => sha3::Shake128::digest_xof(public, &mut out),
            _ => sha3::Shake256::digest_xof(public, &mut out),
        }
        out
    }
}

/// An implementation. `None` is a refusal.
pub trait Kem {
    /// The private key, in the draft's encoding.
    fn generate(&self, set: Set, draw: &[u8]) -> Option<Vec<u8>>;
    /// The same from seeds and the hash of their public key. Standard sets only.
    fn from_seed(&self, set: Set, bytes: &[u8]) -> Option<Vec<u8>>;
    /// The ciphertext and the secret.
    fn encapsulate(&self, set: Set, public: &[u8], draw: &[u8]) -> Option<(Vec<u8>, Vec<u8>)>;
    fn decapsulate(&self, set: Set, private: &[u8], ciphertext: &[u8]) -> Option<Vec<u8>>;
}

/// Applies edits of six bytes: the kind, a value, the place and the length of a run. The place is
/// counted from one of the `parts` of the message, and is often near it, so that short parts and borders are met.
fn edit(message: &mut Vec<u8>, parts: &[usize], bound: i16, edits: &[u8]) {
    for &[kind, value, a, b, c, d] in edits.as_chunks().0 {
        let from = parts[usize::from(kind >> 4) % parts.len()];
        let offset = i16::from_le_bytes([a, b]) >> [0, 11, 0, 14][usize::from(a % 4)];
        let at = from.wrapping_add_signed(offset.into()) % message.len().max(1);
        let long = usize::from(u16::from_le_bytes([c, d]));
        let run = if kind & 8 == 0 { [1, 1, 2, 4][long % 4] } else { long };
        let (len, end) = (message.len(), message.len().min(at + run));
        match kind & 7 {
            0 | 1 => message[at..end].iter_mut().for_each(|x| *x ^= 1 << (value % 8)),
            2 => message[at..end].iter_mut().for_each(|x| *x ^= value),
            3 => message[at..end].fill(value),
            4 => message[at..end].fill(if value & 1 == 0 { 0 } else { 0xff }),
            // Words at the bounds of the secret matrix.
            5 | 6 => {
                let word = [0, 1, bound, bound + 1][usize::from(value % 4)] * if value < 128 { 1 } else { -1 };
                message[at & !1..len.min(end + 1)].as_chunks_mut().0.fill(word.to_le_bytes());
            }
            _ if value == 0 => message.resize((len + run).saturating_sub(3) % 0x1_0000, 0),
            _ => message.copy_within(at..end, (long * 7) % (len - (end - at) + 1)),
        }
    }
}

pub fn set_of(input: &[u8]) -> Set {
    SETS[usize::from(input.first().copied().unwrap_or(0)) % SETS.len()]
}

/// What `kem` returns on `input`: a byte for the set, a byte of options, 8 bytes of seed, and edits.
pub fn transcript(kem: &dyn Kem, target: &str, input: &[u8]) -> Vec<Option<Vec<u8>>> {
    let Some((head, edits)) = input.split_at_checked(10) else { return Vec::new() };
    let (set, rehash) = (set_of(input), head[1] & 1 == 1);
    let s = set.sizes();
    let mut draws = vec![0; 2 * DRAW];
    sha3::Shake128::digest_xof(&head[2..], &mut draws);
    if target == "draws" {
        edit(&mut draws, &[0, s.secret, s.seed - 16, s.seed, DRAW, DRAW + s.secret], s.bound, edits);
        draws.resize(2 * DRAW, 0);
    }
    let (first, second) = draws.split_at(DRAW);
    let Some(mut private) = kem.generate(set, first) else { return vec![None] };
    let (public_at, matrix_at, pkh_at) = (s.secret, s.secret + s.public, s.private - s.secret);
    let mut public = private[public_at..matrix_at].to_vec();
    let mut out = vec![Some(private.clone())];
    match target {
        "from_seed" => {
            let Set::Standard(_) = set else { return Vec::new() };
            let mut seed = [&first[..s.seed], &private[pkh_at..]].concat();
            edit(&mut seed, &[0, s.secret, s.seed - 16, s.seed], s.bound, edits);
            if rehash && seed.len() == s.seed + s.secret {
                let draw = [&seed[..s.seed], &first[s.seed..]].concat();
                if let Some(key) = kem.generate(set, &draw) {
                    seed[s.seed..].copy_from_slice(&key[pkh_at..]);
                }
            }
            out.push(kem.from_seed(set, &seed));
            return out;
        }
        "private_key" => {
            let row = |i| matrix_at + 2 * s.n * i;
            let parts = [0, public_at, public_at + 16, row(0), row(2), row(5), row(7), pkh_at];
            edit(&mut private, &parts, s.bound, edits);
            if rehash && private.len() == s.private {
                public.copy_from_slice(&private[public_at..matrix_at]);
                private[pkh_at..].copy_from_slice(&set.pkh(&public));
            }
        }
        "public_key" => edit(&mut public, &[0, 16, s.public / 2, s.public], s.bound, edits),
        _ => (),
    }
    let Some((mut ciphertext, secret)) = kem.encapsulate(set, &public, second) else {
        out.push(None);
        return out;
    };
    out.extend([Some(ciphertext.clone()), Some(secret)]);
    if target == "ciphertext" {
        let c2 = s.public - 16;
        edit(&mut ciphertext, &[0, c2 / 2, c2, c2 + c2 / s.n * 8, s.ciphertext], s.bound, edits);
    }
    out.push(kem.decapsulate(set, &private, &ciphertext));
    out
}

/// A fuzz target. The crate runs on every input and must agree with liboqs at the sets that it has.
#[cfg(feature = "liboqs")]
pub fn compare(target: &str, input: &[u8]) {
    let found = transcript(&ours::Ours, target, input);
    if liboqs::has(set_of(input)) {
        assert!(found == transcript(&liboqs::Liboqs, target, input), "the crate and liboqs differ");
    } else {
        assert!(liboqs::version().starts_with("0.15") && matches!(set_of(input), Set::Standard(_)));
    }
}
