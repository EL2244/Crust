//! Versions, classes, Open and needs (scheme 1, 2 and 5; variants 1 and 2).
use crate::inner_hash::{Seven, cleared};
use crate::{Checked, Refusal, ensure};
use shared::hash::{NO_KEY, Output, counted};
use shared::{bytes_of, words_of};

/// A form with registered keys, as its version byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    /// The ring digest.
    Ring = 0x77,
    /// Tree Moraine.
    Tree = 0x6f,
    /// The form near category 3.
    Level3 = 0x6b,
}

impl Version {
    /// The most keys of a list.
    pub fn most(self) -> usize {
        match self {
            Version::Ring => 16_320,
            Version::Tree => 16_384,
            Version::Level3 => 1024,
        }
    }
    /// nu, ht and the keys H of a shard, for a list of n keys.
    pub fn class(self, n: usize) -> [usize; 3] {
        match n {
            ..=256 => [8, 0, 256],
            257..=1024 => [10, 0, 1024],
            _ if self == Version::Tree => [10, 4, 1024],
            _ => [12, 2, 4080],
        }
    }
}

/// id of a header.
pub fn identifier(header: &[u64]) -> Output {
    counted("aggregate/id", &NO_KEY, header)
}

/// A header that passed Open. Its salt is sg_0, ..., sg_6.
pub struct Header {
    pub(crate) version: Version,
    pub(crate) weights: Vec<u64>,
    pub(crate) top: Seven,
    pub(crate) salt: Seven,
    pub(crate) id: Output,
}

impl Header {
    /// The weight of each key.
    pub fn weights(&self) -> &[u64] {
        &self.weights
    }
}

/// Open(bytes, id) of a form.
pub fn open(version: Version, bytes: &[u8], id: &[u8]) -> Checked<Header> {
    let whole = !bytes.is_empty() && bytes.len().is_multiple_of(8) && bytes.len() <= 8 * (15 + (1 << 16));
    ensure(whole, Refusal::Malformed)?;
    ensure(bytes[0] == version as u8, Refusal::UnknownVersion)?;
    let words = words_of(bytes);
    let own = identifier(&words);
    ensure(bytes_of(&own) == id, Refusal::WrongId)?;
    let (n, unit) = ((words[0] >> 32) as usize, (words[0] >> 8) & 1 == 1);
    let shape = words[0] % (1 << 32) < 512 && (1..=version.most()).contains(&n);
    ensure(shape && words.len() == if unit { 15 } else { 15 + n }, Refusal::Malformed)?;
    let weights = if unit { vec![1; n] } else { words[15..].to_vec() };
    ensure(weights_pass(&weights) && unit == weights.iter().all(|&w| w == 1), Refusal::Malformed)?;
    let top = core::array::from_fn(|i| words[1 + i]);
    Ok(Header { version, weights, top, salt: cleared(&words[8..15]), id: own })
}

/// No weight is zero, and the total is below 2^64.
pub fn weights_pass(weights: &[u64]) -> bool {
    !weights.contains(&0) && weights.iter().map(|&w| u128::from(w)).sum::<u128>() < 1 << 64
}

/// A need.
#[derive(Clone, Copy)]
pub enum Need {
    /// Weight at least a, with a >= 1.
    AtLeast(u64),
    /// Weight above the fraction a / b of the total, with a < b.
    Above(u32, u32),
}

impl Need {
    /// Whether the need is well formed.
    pub fn is_need(self) -> bool {
        match self {
            Need::AtLeast(a) => a >= 1,
            Need::Above(a, b) => a < b,
        }
    }
    /// Refuses BelowNeed unless the distinct indices meet the need.
    pub fn test(self, header: &Header, indices: &[usize]) -> Checked<()> {
        let weight: u128 = indices.iter().map(|&i| u128::from(header.weights[i])).sum();
        let total: u128 = header.weights.iter().map(|&w| u128::from(w)).sum();
        let met = match self {
            Need::AtLeast(a) => weight >= a.into(),
            Need::Above(a, b) => weight * u128::from(b) > total * u128::from(a),
        };
        ensure(met, Refusal::BelowNeed)
    }
}
