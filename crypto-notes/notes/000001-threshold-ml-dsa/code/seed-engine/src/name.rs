//! Salts, requests and the name of a batch.
use crate::Abort;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::blank;

/// A party's newest salt, for one key and one set-up. Naming a batch consumes it.
pub struct Salt {
    kid: Digest,
    /// The name of the set-up, or another value if the salt serves no request.
    setup: Digest,
    bytes: Digest,
    #[cfg(feature = "sealed")]
    pub(crate) print: Option<Box<zeroize::Zeroizing<Digest>>>,
}

impl Salt {
    /// From 64 fresh bytes, of which only a hash is sent. They must never repeat, since one repeat lets a coordinator
    /// play a recorded batch again with changed replies. No request admits a salt on bytes that are all zero.
    pub fn draw(keys: &Keys, kid: &Digest, fresh: &[u8; 64]) -> Salt {
        ct::wiped!(1 << 12, {
            let bytes = hash::digest("seed-engine/salt", &[fresh, kid, &keys.name, &[keys.me as u8]]);
            let mut setup = keys.name;
            if blank(fresh) {
                setup[0] ^= 1;
            }
            Salt {
                kid: *kid,
                setup,
                bytes: ct::open(bytes),
                #[cfg(feature = "sealed")]
                print: None,
            }
        })
    }

    /// On sealed keys, from 64 bytes that need not be secret, where share is a digest of the share with its group and
    /// profile, or of the profile
    /// in key generation. Order on plain keys and after 2^32 - 1 salts.
    #[cfg(feature = "sealed")]
    pub fn sealed(keys: &mut Keys, kid: &Digest, share: &Digest, fresh: &[u8; 64]) -> Result<Salt, Abort> {
        ct::wiped!(1 << 13, {
            let bytes = keys.next_salt(kid, share, fresh).ok_or(Abort::Order)?;
            Ok(Salt { kid: *kid, setup: keys.name, bytes, print: keys.print() })
        })
    }

    /// The bytes that the party sends.
    pub fn bytes(&self) -> Digest {
        self.bytes
    }
}

/// The name of a key that a batch has made, from its last digest.
pub fn key_name(last: &Digest) -> Digest {
    hash::digest("seed-engine/keyname", &[last])
}

/// The name of the streams of an item in runs, from the name of its batch and its index there.
pub fn item(rid: &Digest, index: u16) -> Digest {
    hash::digest("seed-engine/item", &[rid, &index.to_le_bytes()])
}

/// The name g_0 of a run.
pub fn run(request: &[u8]) -> Digest {
    hash::digest("seed-engine/run", &[request])
}

/// Bytes of a request before its body.
const HEAD: usize = 140;

fn number(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn digest(b: &[u8], at: usize) -> Digest {
    let mut out = [0; 64];
    out.copy_from_slice(&b[at..at + 64]);
    out
}

/// A request: kid, the name of the set-up, preparers and outsiders in four bytes each, the length of the body in four
/// bytes, the body, and the salts of all targets in rising order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The name of the key.
    pub kid: Digest,
    /// The name of the set-up.
    pub setup: Digest,
    /// The preparers.
    pub preparers: Set,
    /// The outsiders.
    pub outsiders: Set,
    /// What fixes the program, and the carried items.
    pub body: Vec<u8>,
    /// The salts.
    pub salts: Vec<Digest>,
}

impl Request {
    /// The bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(HEAD + self.body.len() + 64 * self.salts.len());
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&self.preparers.to_le_bytes());
        out.extend_from_slice(&self.outsiders.to_le_bytes());
        out.extend_from_slice(&(self.body.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.body);
        for i in 0..self.salts.len() {
            out.extend_from_slice(&self.salts[i]);
        }
        out
    }

    /// From bytes, with a test of all lengths.
    pub fn decode(bytes: &[u8]) -> Result<Request, Abort> {
        if bytes.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let (preparers, outsiders, len) =
            (number(bytes, 128), number(bytes, 132), number(bytes, 136) as usize);
        let count = (preparers | outsiders).count_ones() as usize;
        if len > bytes.len() - HEAD || bytes.len() - HEAD - len != 64 * count {
            return Err(Abort::Malformed);
        }
        let mut salts = Vec::with_capacity(count);
        for i in 0..count {
            salts.push(digest(bytes, HEAD + len + 64 * i));
        }
        let body = bytes[HEAD..HEAD + len].to_vec();
        Ok(Request { kid: digest(bytes, 0), setup: digest(bytes, 64), preparers, outsiders, body, salts })
    }

    /// rid = H'(seed-engine/name; the length of the request in four bytes, the request, held), where held lists what
    /// the parties take from memory for the carried items.
    pub fn name(&self, held: &[u8]) -> Digest {
        let bytes = self.encode();
        hash::digest("seed-engine/name", &[&(bytes.len() as u32).to_le_bytes(), &bytes, held])
    }

    /// Order unless the request names the salt's key and set-up, its sets are disjoint sets of holders with 2f + 1 or
    /// more preparers, and the salt stands at this party's place. It does not consume the salt, so that the caller can
    /// make its own tests first.
    pub fn admits(&self, keys: &Keys, salt: &Salt) -> Result<(), Abort> {
        self.fits(keys, salt)?;
        let before = (self.preparers | self.outsiders) & ((1 << keys.me) - 1);
        if self.salts[before.count_ones() as usize] == salt.bytes { Ok(()) } else { Err(Abort::Order) }
    }

    /// All tests of admits but the one on the place of the salt.
    pub(crate) fn fits(&self, keys: &Keys, salt: &Salt) -> Result<(), Abort> {
        let targets = self.preparers | self.outsiders;
        let good = self.kid == salt.kid
            && self.setup == salt.setup
            && self.setup == keys.name
            && self.preparers & self.outsiders == 0
            && targets >> keys.terms.n == 0
            && (targets >> keys.me) & 1 == 1
            && self.preparers.count_ones() as usize > 2 * keys.terms.f
            && self.salts.len() == targets.count_ones() as usize;
        if good { Ok(()) } else { Err(Abort::Order) }
    }
}
