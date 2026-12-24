//! The header of a list, its identifier and the size classes (scheme, sections 2 and 5).

pub use crate::api::open_error::OpenError;
use crate::inner_hash::Salt;
use crate::register::matrix::RANK;
use crate::register::matrix::WIDTH;
use alloc::vec::Vec;

/// The bytes of a list's salt.
pub const SALT_BYTES: usize = 56;
/// A salt as drawn.
pub type SaltBytes = [u8; SALT_BYTES];
pub(crate) const DRAWN_WORDS: usize = SALT_BYTES / 8;
pub(crate) type SaltWords = [u64; DRAWN_WORDS];
/// The words of a digest of the inner hash.
const ROOT_WORDS: usize = crate::inner_hash::hw::<4>();
/// The words before the weights.
const HEAD: usize = 1 + ROOT_WORDS + DRAWN_WORDS;
/// The most bytes that Open copies and hashes.
pub(crate) const MAX_BYTES: usize = 8 * (HEAD + crate::domains::MAX_KEYS as usize);

/// The salt words of the inner hash: the low five bits of word 5 are cleared, since a transcript counts its
/// buffers there.
pub(crate) fn salt_of(sigma: &SaltWords) -> Salt {
    [sigma[0], sigma[1], sigma[2], sigma[3], sigma[4], sigma[5] & !31, sigma[6]]
}
fn all_one(weights: &[u64]) -> bool {
    for i in 0..weights.len() {
        if weights[i] != 1 {
            return false;
        }
    }
    true
}
/// The sum of the weights. None from 2^64 on.
pub(crate) fn total_of(weights: &[u64]) -> Option<u64> {
    let mut total = 0u64;
    for i in 0..weights.len() {
        total = total.checked_add(weights[i])?
    }
    Some(total)
}
/// The class (lc, ln) of n keys: 2^(lc - ln) shards of 2^ln slots.
pub(crate) fn class_of(s: Version, n: u64) -> Option<(u8, u8)> {
    match (n, s) {
        (1..=256, _) => Some((8, 8)),
        (257..=1024, _) => Some((10, 10)),
        (1025..=16384, Version::Tree) => Some((14, 10)),
        (1025..=RING_KEYS, Version::Ring) => Some((14, LARGE_LN)),
        (1025..=MODULE_KEYS, Version::Module) => Some((14, LARGE_LN)),
        _ => None,
    }
}

/// The slots of a shard in the largest class of the two-layer forms, as a power of two.
pub(crate) const LARGE_LN: u8 = 12;
/// The most keys of a list on the ring digest.
pub(crate) const RING_KEYS: u64 = (keys_a_shard(Version::Ring, 14, LARGE_LN) as u64) << (14 - LARGE_LN);
/// The most keys of a list on the module digest.
const MODULE_KEYS: u64 = (keys_a_shard(Version::Module, 14, LARGE_LN) as u64) << (14 - LARGE_LN);
/// The keys of a full shard. With several shards, the two-layer forms leave out the spare slots, so that one
/// inner proof can hold a whole shard.
pub(crate) const fn keys_a_shard(s: Version, lc: u8, ln: u8) -> u32 {
    if s.wide() && lc > ln { (1 << ln) - s.spare() as u32 } else { 1 << ln }
}
/// The spare slots that hold the ring digest.
pub(crate) const RING_SPARE: usize = 16;
/// The digits of a signature.
const DIGITS: usize = 11;
/// The spare slots that hold the module digest, two entries to a slot.
pub(crate) const MODULE_SPARE: usize =
    (DIGITS.div_ceil(WIDTH) * RANK + DIGITS).div_ceil(2).next_power_of_two();

/// A form with registered keys, named by the version byte of its headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Version {
    /// 0x6f: the tree.
    Tree,
    /// 0x6b: the form near category 3.
    Level3,
    /// 0x77: two layers on the ring digest.
    Ring,
    /// 0x7d: two layers on the module digest.
    Module,
}
impl Version {
    /// The version byte.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Tree => 0x6f,
            Self::Level3 => 0x6b,
            Self::Ring => 0x77,
            Self::Module => 0x7d,
        }
    }
    /// Whether the calls of this form take a header of the form s.
    pub(crate) fn serves(self, s: Self) -> bool {
        self == s
    }
    /// Whether an aggregate has an entry for each of several inner proofs, with a message for each index.
    pub(crate) const fn wide(self) -> bool {
        matches!(self, Self::Ring | Self::Module)
    }
    /// The spare slots of an inner proof.
    pub(crate) const fn spare(self) -> usize {
        if matches!(self, Self::Module) { MODULE_SPARE } else { RING_SPARE }
    }
    pub(crate) const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0x6f => Some(Self::Tree),
            0x6b => Some(Self::Level3),
            0x77 => Some(Self::Ring),
            0x7d => Some(Self::Module),
            _ => None,
        }
    }
}

/// The identifier of a header: 64 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Id([u64; 8]);
impl Id {
    /// The identifier in these bytes, which the caller trusts. None for another length than 64.
    pub fn trusted(bytes: &[u8]) -> Option<Self> {
        let w = crate::words(<&[u8; 64]>::try_from(bytes).ok()?).ok()?;
        Some(Self(<[u64; 8]>::try_from(&w[..]).ok()?))
    }
    /// The identifier's bytes.
    pub fn to_bytes(&self) -> [u8; 64] {
        core::array::from_fn(|i| (self.0[i / 8] >> (8 * (i % 8))) as u8)
    }
    pub(crate) fn words(&self) -> &[u64; 8] {
        &self.0
    }
    fn of(words: &[u64]) -> Self {
        Self(crate::oracle::list_id(words))
    }
}
impl core::fmt::Debug for Id {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        for x in self.to_bytes() {
            write!(f, "{x:02x}")?
        }
        Ok(())
    }
}

/// A checked header: form, count of keys, top of the tree of shards, salt and weights.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    version: Version,
    n: u32,
    lc: u8,
    ln: u8,
    words: Vec<u64>,
    total: u64,
    id: Id,
}

impl Header {
    /// The header that Register makes. The weights are not zero.
    pub(crate) fn from_parts(
        version: Version,
        root: &[u64],
        sigma: &SaltWords,
        weights: &[u64],
    ) -> Option<Self> {
        let n = weights.len() as u64;
        let (lc, ln) = class_of(version, n)?;
        let unit = all_one(weights);
        let mut words = alloc::vec![u64::from(version.byte()) | u64::from(unit) << 8 | n << 32];
        words.extend_from_slice(root);
        words.extend_from_slice(sigma);
        if words.len() != HEAD {
            return None;
        }
        if !unit {
            words.extend_from_slice(weights)
        }
        Some(Self { version, n: n as u32, lc, ln, total: total_of(weights)?, id: Id::of(&words), words })
    }

    /// Open, with its refusals in the order of the specification.
    pub(crate) fn open(entry: Version, bytes: &[u8], trusted: &Id) -> Result<Self, OpenError> {
        if bytes.is_empty() || bytes.len() > MAX_BYTES {
            return Err(OpenError::Malformed);
        }
        let words = crate::words(bytes).map_err(|_| OpenError::Malformed)?;
        let w0 = words[0];
        crate::demand(w0 as u8 == entry.byte(), OpenError::UnknownVersion)?;
        let named = Version::from_byte(w0 as u8);
        let version = named.unwrap_or(entry);
        let id = Id::of(&words);
        crate::demand(*trusted == id, OpenError::WrongId)?;
        let (unit, n) = (w0 >> 8 & 1 == 1, w0 >> 32);
        if w0 & 0xffff_fe00 != 0 {
            return Err(OpenError::Malformed);
        }
        let (lc, ln) = class_of(version, n).ok_or(OpenError::Malformed)?;
        if words.len() != HEAD + if unit { 0 } else { n as usize } {
            return Err(OpenError::Malformed);
        }
        let weights = &words[HEAD..];
        if weights.contains(&0) || (!unit && all_one(weights)) {
            return Err(OpenError::Malformed);
        }
        let total = if unit { n } else { total_of(weights).ok_or(OpenError::Malformed)? };
        Ok(Self { version, n: n as u32, lc, ln, words, total, id })
    }

    /// The longest aggregate under this header.
    pub fn max_len(&self) -> usize {
        crate::systems::max_len(self)
    }
    /// The identifier.
    pub fn id(&self) -> Id {
        self.id
    }
    /// The header's bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(8 * self.words.len());
        for i in 0..self.words.len() {
            bytes.extend_from_slice(&self.words[i].to_le_bytes())
        }
        bytes
    }
    pub(crate) fn id_ref(&self) -> &Id {
        &self.id
    }
    pub(crate) fn version(&self) -> Version {
        self.version
    }
    pub(crate) fn n(&self) -> u32 {
        self.n
    }
    pub(crate) fn ln(&self) -> u8 {
        self.ln
    }
    pub(crate) fn lc(&self) -> u8 {
        self.lc
    }
    pub(crate) fn keys_a_shard(&self) -> u32 {
        keys_a_shard(self.version, self.lc, self.ln)
    }
    pub(crate) fn used_shards(&self) -> u32 {
        self.n.div_ceil(self.keys_a_shard())
    }
    /// The top of the tree of shards.
    pub(crate) fn root(&self) -> &[u64] {
        &self.words[1..1 + ROOT_WORDS]
    }
    /// The salt as drawn.
    pub(crate) fn sigma(&self) -> SaltWords {
        core::array::from_fn(|i| self.words[1 + ROOT_WORDS + i])
    }
    /// The salt words of the inner hash.
    pub(crate) fn salt(&self) -> Salt {
        salt_of(&self.sigma())
    }
    pub(crate) fn total(&self) -> u64 {
        self.total
    }
    /// The weight of index i, below n.
    pub(crate) fn weight(&self, i: usize) -> u64 {
        if HEAD + i < self.words.len() { self.words[HEAD + i] } else { 1 }
    }
}
