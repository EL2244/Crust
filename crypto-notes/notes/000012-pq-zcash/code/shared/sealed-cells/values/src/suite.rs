//! The hashes outside circuits, and the commitment.
use base::{bytes, kdom, keyed, words, Dg};
use prover::field::kmul;
use std::{cell::RefCell, collections::HashMap, sync::OnceLock};
use tiny_keccak::{CShake, Hasher, Kmac};

/// The network byte of the test network.
pub const NET: u8 = 0x74;
/// The mask of a commitment: twelve words.
pub type Mask = [u64; 12];

/// Which functions stand for H2, G, F, Ex and the constants of the commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Suite {
    /// cSHAKE256 and SHAKE256, as in A.11 of the sealed-cell design.
    #[default]
    Sealed,
    /// BLAKE2b-512 in counter mode, and KMAC256 on the seed, as in A.1 of the standard-parts design.
    Standard,
}

/// The output of Ex: a 32-byte value and a mask. Circuits take both as free witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Expanded {
    pub x: Dg,
    pub s: Mask,
}

/// KH_g: keyed BLAKE3 on whole words, under the public key named g.
pub fn kh(g: &'static str, w: &[u64]) -> Dg {
    base::other_hash().map_or_else(|| keyed(&kdom(g), w), |h| (h.hash)(g, w))
}

pub fn digest(b: &[u8]) -> Dg {
    words(b).try_into().unwrap()
}

/// B2: BLAKE2b-256, personalized by the tag (padded to 15 bytes) and the network.
pub fn b2(tag: &str, x: &[u8]) -> Dg {
    let mut p = [0u8; 16];
    p[..15][..tag.len()].copy_from_slice(tag.as_bytes());
    p[15] = NET;
    digest(blake2b_simd::Params::new().hash_length(32).personal(&p).hash(x).as_bytes())
}

/// L: a list of digests with its length.
pub fn list(tag: &str, d: &[Dg]) -> Dg {
    b2(tag, &[&(d.len() as u32).to_le_bytes()[..], &bytes(&d.concat())].concat())
}

/// Bl: a list of byte strings.
pub fn blobs(tag: &str, b: &[&[u8]]) -> Dg {
    list(tag, &b.iter().map(|x| b2("SCBlob", x)).collect::<Vec<_>>())
}

/// SH: SHAKE256 on a length-prefixed tag.
pub fn sh(tag: &str, x: &[u8], n: usize) -> Vec<u8> {
    base::shake(tag, x, n)
}

fn cshake(letter: char, tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
    // the state after the customization string is kept for each tag
    thread_local!(static START: RefCell<HashMap<(char, String), CShake>> = RefCell::new(HashMap::new()));
    let start = || CShake::v256(b"", format!("pq shielded test/{letter}/{tag}").as_bytes());
    let mut h = START.with_borrow_mut(|m| m.entry((letter, tag.into())).or_insert_with(start).clone());
    for p in parts {
        h.update(p);
    }
    let mut o = vec![0; n];
    h.finalize(&mut o);
    o
}

fn blake2x(letter: u8, tag: &str, key: &[u8], parts: &[&[u8]], n: usize) -> Vec<u8> {
    let mut p = [0u8; 16];
    p[0] = letter;
    p[1..15][..tag.len()].copy_from_slice(tag.as_bytes());
    p[15] = NET;
    let mut o = Vec::with_capacity(n + 64);
    for i in 0..n.div_ceil(64) as u64 {
        let salt = [i.to_le_bytes(), (n as u64).to_le_bytes()].concat();
        let mut s = blake2b_simd::Params::new().hash_length(64).key(key).salt(&salt).personal(&p).to_state();
        for x in parts {
            s.update(x);
        }
        o.extend_from_slice(s.finalize().as_bytes());
    }
    o.truncate(n);
    o
}

/// Ks: KMAC256 on the seed or the randomness key (standard-parts A.1); n bytes.
pub fn ks(key: &[u8], tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
    let mut t = [0u8; 9];
    t[..8][..tag.len()].copy_from_slice(tag.as_bytes());
    t[8] = NET;
    let mut h = Kmac::v256(key, b"pq shielded test seed");
    h.update(&t);
    for p in parts {
        h.update(p);
    }
    let mut o = vec![0; n];
    h.finalize(&mut o);
    o
}

impl Suite {
    pub fn h2n(self, tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
        match self {
            Suite::Sealed => cshake('H', tag, parts, n),
            Suite::Standard => blake2x(b'H', tag, &[], parts, n),
        }
    }
    pub fn gn(self, tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
        match self {
            Suite::Sealed => cshake('G', tag, parts, n),
            Suite::Standard => blake2x(b'G', tag, &[], parts, n),
        }
    }
    /// F(key; tag, x), n bytes.
    pub fn fnn(self, key: &[u8], tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
        match self {
            Suite::Sealed => cshake('F', tag, &[&[key], parts].concat(), n),
            Suite::Standard => blake2x(b'F', tag, key, parts, n),
        }
    }
    pub fn h2(self, tag: &str, parts: &[&[u8]]) -> Dg {
        digest(&self.h2n(tag, parts, 32))
    }
    pub fn g(self, tag: &str, parts: &[&[u8]]) -> Dg {
        digest(&self.gn(tag, parts, 32))
    }
    pub fn f(self, key: &Dg, tag: &str, parts: &[&[u8]]) -> Dg {
        digest(&self.fnn(&bytes(key), tag, parts, 32))
    }
    /// A call on the seed, or on the randomness key: F in the sealed-cell design, Ks in the other.
    pub fn seeded(self, seed: &Dg, tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
        match self {
            Suite::Sealed => self.fnn(&bytes(seed), tag, parts, n),
            Suite::Standard => ks(&bytes(seed), tag, parts, n),
        }
    }
    /// Ex(tag; x). The tags are ow, pk, cm, pol, rk, lk and gate.
    pub fn ex(self, tag: &str, x: &Dg) -> Expanded {
        let w = words(&match self {
            Suite::Sealed => sh(&format!("pq shielded test std X 96 {tag}"), &bytes(x), 128),
            Suite::Standard => blake2x(b'X', tag, &[], &[&bytes(x)], 128),
        });
        Expanded { x: w[..4].try_into().unwrap(), s: w[4..].try_into().unwrap() }
    }
    /// The 15 words of the Hankel matrix T.
    pub fn alpha(self) -> &'static [u64] {
        static A: OnceLock<Vec<u64>> = OnceLock::new();
        match self {
            Suite::Sealed => base::tmat(),
            Suite::Standard => A.get_or_init(|| words(&blake2x(b'X', "al", &[], &[], 120))),
        }
    }
    /// m + T s
    pub fn shifted(self, m: &Dg, s: &Mask) -> Dg {
        let a = self.alpha();
        std::array::from_fn(|q| (0..12).fold(m[q], |y, i| y ^ kmul(a[q + i], s[i])))
    }
    /// Com_g(m; s)
    pub fn com(self, g: &'static str, m: &Dg, s: &Mask) -> Dg {
        kh(g, &[&self.shifted(m, s)[..], s].concat())
    }
}
