//! The statement, which the prover and the verifier build alike, and its known words in message 0.
//! It follows moraine-flat.md, section 3 for the refusals, section 5 for message 0 and the values
//! c~_j, and section 7, step 1 for the known words of the whole forms at category 1.
use super::put_words;
use crate::Check;
use crate::Refused;
use crate::keys::Held;
use crate::keys::Key;
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::W1_BYTES;
use crate::pins::Form;
use crate::pins::Pin;
use crate::primes;
use crate::run::Runner;
use crate::run::Serial;
use alloc::vec::Vec;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
#[cfg(not(feature = "vector"))]
use plain::{apart, challenges, representatives};
#[cfg(feature = "vector")]
use quick::{apart, challenges, representatives};

/// Gives the formatted messages M' of the indices. Only those of set indices are read.
pub trait Texts: Sync {
    /// The count of messages if each index has its own, and None if all share one.
    fn count(&self) -> Option<usize>;
    /// The message of an index below the count.
    fn of(&self, index: usize) -> &[u8];
}
/// The formatted messages M' of the indices.
#[derive(Clone, Copy, Debug)]
pub enum Messages<'a> {
    /// One message for all indices.
    One(&'a [u8]),
    /// One message for each index of the list, in index order.
    ByIndex(&'a [&'a [u8]]),
}
impl<'a> Messages<'a> {
    fn listed(self) -> Option<usize> {
        match self {
            Self::One(_) => None,
            Self::ByIndex(all) => Some(all.len()),
        }
    }
    fn at(self, index: usize) -> &'a [u8] {
        match self {
            Self::One(m) => m,
            Self::ByIndex(all) => all[index],
        }
    }
}
impl Texts for Messages<'_> {
    fn count(&self) -> Option<usize> {
        self.listed()
    }
    fn of(&self, index: usize) -> &[u8] {
        self.at(index)
    }
}
/// The hashes that a statement holds.
#[doc(hidden)]
pub struct Hashed {
    mu: Vec<[u8; 64]>,
    challenges: Vec<[u8; CHALLENGE_BYTES]>,
}
/// The statement of one proof: the held keys, the bitmap, the signers' mu and the digest's bytes.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct Statement<'a> {
    /// The parameters of the form, the category and the class.
    pub pin: &'a Pin,
    held: &'a Held,
    bitmap: &'a [u8],
    /// The set indices, rising; the set index of rank j is served by slot j.
    indices: &'a [usize],
    /// mu_j = H(tr || M', 64) of each signer.
    pub mu: &'a [[u8; 64]],
    /// In the half form, w1Encode(w1_j) of each signer; empty in the other forms.
    pub w1: &'a [[u8; W1_BYTES]],
    /// In the half form, c~_j = H(mu_j || w1_j, 48) of each signer; empty in the other forms.
    pub challenges: &'a [[u8; CHALLENGE_BYTES]],
    /// The digest's ciphertext `ct`; empty in the form with no digest.
    pub ct: &'a [u8],
}
/// The keys and mu of the set indices for the form of `pin`.
///
/// A form with no digest tests neither addresses nor matrices, and so never refuses Address.
#[doc(hidden)]
pub fn signers_for<'a>(
    pin: &Pin,
    held: &'a Held,
    indices: &[usize],
    messages: impl Texts,
) -> Result<(Vec<&'a Key>, Vec<[u8; 64]>), Refused> {
    admit(pin, held, indices, &messages)?;
    let keys = indices.iter().map(|i| &*held.keys()[*i]).collect();
    Ok((keys, representatives(&Serial, held, indices, &messages)))
}
/// Whether each index lies below the count of keys.
fn listed(indices: &[usize], keys: usize) -> bool {
    for j in 0..indices.len() {
        if indices[j] >= keys {
            return false;
        }
    }
    true
}
fn addresses(held: &Held, indices: &[usize]) -> Vec<u64> {
    let mut out = Vec::new();
    for j in 0..indices.len() {
        out.push(held.keys()[indices[j]].address())
    }
    out
}
/// Whether no set index has a short matrix.
fn with_matrices(held: &Held, indices: &[usize]) -> bool {
    for j in 0..indices.len() {
        if held.keys()[indices[j]].has_short_matrix() {
            return false;
        }
    }
    true
}
/// The refusals of section 3 on messages, indices and addresses, in their order.
///
/// A form with a digest refuses Address for two set indices with one address, or for a set index with a short matrix.
fn admit(pin: &Pin, held: &Held, indices: &[usize], messages: &impl Texts) -> Result<(), Refused> {
    let keys = held.keys().len();
    let counted = match messages.count() {
        Some(count) => count == keys,
        None => true,
    };
    if !counted || !listed(indices, keys) {
        return Err(Refused::Unsupported);
    }
    if pin.digested() && !(apart(addresses(held, indices)) && with_matrices(held, indices)) {
        return Err(Refused::Address);
    }
    Ok(())
}
fn put_representatives(out: &mut Vec<u64>, mu: &[[u8; 64]]) {
    for j in 0..mu.len() {
        put_words(out, &mu[j])
    }
}
/// In the half form c~_j and w1_j follow for each j in turn; the other forms have none.
fn put_clear(out: &mut Vec<u64>, challenges: &[[u8; CHALLENGE_BYTES]], w1: &[[u8; W1_BYTES]]) {
    for j in 0..w1.len() {
        put_words(out, &challenges[j]);
        put_words(out, &w1[j])
    }
}
impl Hashed {
    /// Tests the parts of a statement and hashes its messages; `indices` lists the set bits of the bitmap, rising.
    ///
    /// It refuses Unsupported if no index is set or the slots in use exceed the class, and Proof if
    /// `w1` or `ct` has another length than the form asks.
    pub fn new(
        run: &impl Runner,
        pin: &Pin,
        held: &Held,
        indices: &[usize],
        messages: impl Texts,
        w1: &[[u8; W1_BYTES]],
        ct: &[u8],
    ) -> Result<Self, Refused> {
        if indices.is_empty() || pin.slots(indices.len()) > 1 << pin.n {
            return Err(Refused::Unsupported);
        }
        admit(pin, held, indices, &messages)?;
        let clear = if pin.form == Form::Half { indices.len() } else { 0 };
        // These lengths come from the object, where a wrong one means that it ended early.
        if w1.len() != clear || ct.len() != primes::ct_bytes(pin) {
            return Err(Refused::Proof(Check::ObjectShort));
        }
        let mu = representatives(run, held, indices, &messages);
        let challenges = challenges(run, &mu, w1);
        Ok(Self { mu, challenges })
    }
}
impl<'a> Statement<'a> {
    /// The statement on the parts that `hashed` was made from.
    pub fn new(
        pin: &'a Pin,
        held: &'a Held,
        bitmap: &'a [u8],
        indices: &'a [usize],
        w1: &'a [[u8; W1_BYTES]],
        ct: &'a [u8],
        hashed: &'a Hashed,
    ) -> Self {
        Self { pin, held, bitmap, indices, mu: &hashed.mu, w1, challenges: &hashed.challenges, ct }
    }
    /// The count s of signers.
    pub fn count(self) -> usize {
        self.indices.len()
    }
    /// The key of slot j.
    pub fn signer(self, j: usize) -> &'a Key {
        &self.held.keys()[self.indices[j]]
    }
    /// The keys of all slots with a signer.
    pub fn signers(self) -> Vec<&'a Key> {
        (0..self.count()).map(|j| self.signer(j)).collect()
    }
    /// The slots in use, s': the signers' slots, then the error slots of a rounded digest.
    pub fn slots(self) -> usize {
        self.pin.slots(self.count())
    }
    /// The known words of message 0, which also form the body of `st`.
    pub fn words(self) -> Vec<u64> {
        let mut o = Vec::new();
        // Section 7 puts `kd` first; section 5 puts it after `s`.
        #[cfg(feature = "gf128")]
        o.extend_from_slice(self.held.digest());
        o.push(self.held.keys().len() as u64);
        put_words(&mut o, self.bitmap);
        o.push(self.count() as u64);
        #[cfg(not(feature = "gf128"))]
        o.extend_from_slice(self.held.digest());
        put_representatives(&mut o, self.mu);
        put_clear(&mut o, self.challenges, self.w1);
        put_words(&mut o, self.ct);
        o
    }
}

#[cfg(all(test, feature = "vector"))]
mod tests;
