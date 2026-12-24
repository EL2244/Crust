//! Register, Rebuild and the check of one signature (scheme, sections 4 and 5).

use crate::api::BadSignature;
use crate::api::PublicKey;
use crate::api::message::Message;
use crate::domains::INDEX;
use crate::domains::SHARD;
use crate::header::Header;
use crate::header::Id;
use crate::header::SaltBytes;
use crate::header::SaltWords;
use crate::header::Version;
use crate::header::class_of;
use crate::header::keys_a_shard;
use crate::header::salt_of;
use crate::header::total_of;
use crate::register;
use crate::register::PK_BYTES;
use crate::register::Runner;
use crate::register::draws::address;
use crate::register::signature::SIG_BYTES;
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::num::NonZeroU64;

/// Why Register or Rebuild refuses a list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListError {
    /// No key.
    Empty,
    /// More keys than the largest class holds.
    TooMany,
    /// Two equal keys: the least index j that repeats an earlier one, after the least such earlier index.
    Duplicate(usize, usize),
    /// A total weight of 2^64 or more.
    Weights,
    /// Two keys with one address, named as for Duplicate. They would share a matrix.
    SameAddress(usize, usize),
    /// The least index whose matrix is short. No salt cures it.
    Short(usize),
    /// The list does not give the header, or, near category 3, the header's salt is a hashed salt of the list.
    OtherHeader,
    /// A hashed salt under the form near category 3, which takes drawn salts alone.
    SaltKind,
}

/// The kind of a list's salt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Salt {
    /// Uniform bytes that serve this list alone, and that no corruption reveals before the list is fixed.
    Drawn(SaltBytes),
    /// A hash of the keys in their order, which each holder of the list can compute.
    Hashed,
}

/// The parameters of the key table of a shard with 2^ln slots (inner proof, section 1).
pub(crate) fn par(ln: u8) -> Option<[u64; 7]> {
    let (t, g, cap_log) = match ln {
        8 => (25, 19, 4),
        10 => (34, 17, 5),
        12 => (50, 19, 5),
        _ => return None,
    };
    Some([ln.into(), 512, t, g, cap_log, 2, 1])
}

/// A signature that passed its check, with the identifier, the index and the message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    id: Id,
    message: Message,
    index: u32,
    sig: Box<[u8; SIG_BYTES]>,
}
impl Checked {
    pub(crate) fn id(&self) -> &Id {
        &self.id
    }
    pub(crate) fn message(&self) -> &Message {
        &self.message
    }
    pub(crate) fn index(&self) -> u32 {
        self.index
    }
    pub(crate) fn sig(&self) -> &[u8; SIG_BYTES] {
        &self.sig
    }
}

#[derive(Debug)]
struct Inner {
    header: Header,
    keys: Vec<PublicKey>,
    /// The levels of the tree of shards, from the descriptors up.
    index: Vec<Vec<Vec<u64>>>,
}
/// A header with its keys. A clone shares them.
#[derive(Clone, Debug)]
pub struct KeyList(Arc<Inner>);

/// Register. The runner spreads work over threads and cannot change the result.
pub(crate) fn register_with<R: Runner + ?Sized>(
    entry: Version,
    s: Version,
    list: &[(PublicKey, NonZeroU64)],
    salt: Salt,
    runner: &R,
) -> Result<KeyList, ListError> {
    let (trs, weights) = screened(entry, s, list, salt)?;
    let (lc, ln) = class_of(s, list.len() as u64).ok_or(ListError::TooMany)?;
    let sigma = sigma_of(s, salt, &trs);
    let par = par(ln).ok_or(ListError::TooMany)?;
    let mut digests = shards(s, &par, &sigma, list, keys_a_shard(s, lc, ln) as usize, runner)?;
    digests.resize(1 << (lc - ln), alloc::vec![0; ROOT_WORDS]);
    let index = index_tree(digests, &salt_of(&sigma)).ok_or(ListError::TooMany)?;
    let top = index.last().ok_or(ListError::TooMany)?;
    let root = top.first().ok_or(ListError::TooMany)?;
    let header = Header::from_parts(s, root, &sigma, &weights).ok_or(ListError::Weights)?;
    let mut keys = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        keys.push(list[i].0.clone())
    }
    Ok(KeyList(Arc::new(Inner { header, keys, index })))
}

/// Steps 1 to 4. A list that passes gives each key's tr and weight.
fn screened(
    entry: Version,
    s: Version,
    list: &[(PublicKey, NonZeroU64)],
    salt: Salt,
) -> Result<(Vec<[u8; 64]>, Vec<u64>), ListError> {
    crate::demand(entry.serves(s), ListError::Empty)?;
    if list.is_empty() {
        return Err(ListError::Empty);
    }
    crate::demand(s != Version::Level3 || matches!(salt, Salt::Drawn(_)), ListError::SaltKind)?;
    class_of(s, list.len() as u64).ok_or(ListError::TooMany)?;
    let trs = trs_of(list);
    if let Some((i, j)) = register::duplicate(&trs) {
        return Err(ListError::Duplicate(i, j));
    }
    let weights = weights_of(list);
    if total_of(&weights).is_none() {
        return Err(ListError::Weights);
    }
    if let Some((i, j)) = register::first_repeat(&addresses_of(&trs)) {
        return Err(ListError::SameAddress(i, j));
    }
    Ok((trs, weights))
}
fn keys_of(list: &[(PublicKey, NonZeroU64)]) -> Vec<&[u8; PK_BYTES]> {
    list.iter().map(|(k, _)| k.as_bytes()).collect()
}
#[cfg(feature = "vector")]
fn trs_of(list: &[(PublicKey, NonZeroU64)]) -> Vec<[u8; 64]> {
    register::tr_many(&keys_of(list))
}
#[cfg(not(feature = "vector"))]
fn trs_of(list: &[(PublicKey, NonZeroU64)]) -> Vec<[u8; 64]> {
    let mut trs = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        trs.push(mldsa::hash::tr(list[i].0.as_bytes()))
    }
    trs
}
fn weights_of(list: &[(PublicKey, NonZeroU64)]) -> Vec<u64> {
    let mut weights = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        weights.push(crate::number(list[i].1))
    }
    weights
}
fn addresses_of(trs: &[[u8; 64]]) -> Vec<u64> {
    let mut addresses = Vec::with_capacity(trs.len());
    for i in 0..trs.len() {
        addresses.push(address(&trs[i]))
    }
    addresses
}

/// The descriptor of each shard that holds keys, or the least index with a short matrix.
fn shards<R: Runner + ?Sized>(
    s: Version,
    par: &[u64; 7],
    sigma: &SaltWords,
    list: &[(PublicKey, NonZeroU64)],
    per: usize,
    runner: &R,
) -> Result<Vec<Vec<u64>>, ListError> {
    let (mut digests, mut from) = (Vec::new(), 0);
    while from < list.len() {
        let to = from + per.min(list.len() - from);
        let digest = shard(s, par, sigma, &list[from..to], from, runner)?;
        digests.push(digest);
        from = to
    }
    Ok(digests)
}
/// The descriptor of the shard whose first index is "from".
fn shard<R: Runner + ?Sized>(
    s: Version,
    par: &[u64; 7],
    sigma: &SaltWords,
    list: &[(PublicKey, NonZeroU64)],
    from: usize,
    runner: &R,
) -> Result<Vec<u64>, ListError> {
    let com = match com_of(s, par, sigma, list, runner) {
        Ok(com) => com,
        Err(ListError::Short(i)) => return Err(ListError::Short(from + i)),
        Err(other) => return Err(other),
    };
    let mut described = register::prefix(par).to_vec();
    described.extend_from_slice(&com);
    let d = aggregate_registry::hash(&described, SHARD, 0, &salt_of(sigma));
    Ok(d.to_vec())
}

const ROOT_WORDS: usize = crate::inner_hash::hw::<4>();

/// The binary tree over the descriptors, level by level.
pub(crate) fn index_tree(
    digests: Vec<Vec<u64>>,
    salt: &crate::inner_hash::Salt,
) -> Option<Vec<Vec<Vec<u64>>>> {
    let mut levels = Vec::new();
    let mut level = digests;
    while level.len() > 1 {
        let up = index_level(&level, salt);
        levels.push(level);
        level = up
    }
    levels.push(level);
    Some(levels)
}
/// The nodes above an even count of digests.
fn index_level(below: &[Vec<u64>], salt: &crate::inner_hash::Salt) -> Vec<Vec<u64>> {
    let mut up = Vec::with_capacity(below.len() / 2);
    for i in 0..below.len() / 2 {
        let mut both = below[2 * i].clone();
        both.extend_from_slice(&below[2 * i + 1]);
        up.push(aggregate_registry::hash(&both, INDEX, 0, salt).to_vec())
    }
    up
}

/// The salt as drawn, or as hashed from the keys.
pub(crate) fn sigma_of(version: Version, salt: Salt, trs: &[[u8; 64]]) -> SaltWords {
    match salt {
        Salt::Drawn(bytes) => {
            let w = crate::whole_words(&bytes);
            [w[0], w[1], w[2], w[3], w[4], w[5], w[6]]
        }
        Salt::Hashed => crate::oracle::list_salt(version.byte(), &crate::whole_words(trs.as_flattened())),
    }
}

/// Whether the header's salt, in the bits that the inner hash takes, is the hashed salt of these keys in this
/// order under some version byte.
pub(crate) fn salt_is_hashed(list: &[(PublicKey, NonZeroU64)], c: &Header) -> bool {
    let trs = crate::whole_words(trs_of(&list[..list.len().min(c.n() as usize)]).as_flattened());
    (0..=u8::MAX).any(|version| salt_of(&crate::oracle::list_salt(version, &trs)) == c.salt())
}

/// A runner of any size, for calls that take a trait object.
struct Lent<'a, R: ?Sized>(&'a R);
impl<R: Runner + ?Sized> Runner for Lent<'_, R> {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        self.0.run(jobs, f)
    }
}

/// The commitment to a shard's key table. Short names an offset in the shard.
fn com_of<R: Runner + ?Sized>(
    s: Version,
    par: &[u64; 7],
    sigma: &SaltWords,
    list: &[(PublicKey, NonZeroU64)],
    runner: &R,
) -> Result<Vec<u64>, ListError> {
    #[cfg(not(feature = "vector"))]
    if s == Version::Module {
        return com_plain(par, sigma, list);
    }
    com_in_lanes(s, par, sigma, list, runner)
}
/// The plain form, on one thread.
#[cfg(not(feature = "vector"))]
fn com_plain(
    par: &[u64; 7],
    sigma: &SaltWords,
    list: &[(PublicKey, NonZeroU64)],
) -> Result<Vec<u64>, ListError> {
    let mut keys = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        keys.push(*list[i].0.as_bytes())
    }
    match aggregate_registry::commitment(par[0] as usize, par[4] as usize, &salt_of(sigma), &keys) {
        Ok(com) => Ok(com),
        Err(i) => Err(ListError::Short(i)),
    }
}
/// The form that works on many columns at once.
fn com_in_lanes<R: Runner + ?Sized>(
    s: Version,
    par: &[u64; 7],
    sigma: &SaltWords,
    list: &[(PublicKey, NonZeroU64)],
    runner: &R,
) -> Result<Vec<u64>, ListError> {
    let (keys, runner) = (&keys_of(list)[..], &Lent(runner));
    match s {
        Version::Tree | Version::Level3 | Version::Ring => {
            listed_or_short(register::shard_com_ring::<4>(par, &salt_of(sigma), keys, runner))
        }
        Version::Module => {
            listed_or_short(register::shard_com_module::<4>(par, &salt_of(sigma), keys, runner))
        }
    }
}
fn listed_or_short(answer: Result<Result<Vec<u64>, usize>, crate::Error>) -> Result<Vec<u64>, ListError> {
    match answer {
        Ok(Ok(com)) => Ok(com),
        Ok(Err(i)) => Err(ListError::Short(i)),
        Err(_) => Err(ListError::TooMany),
    }
}

/// Rebuild: Register under the header's salt, refused unless it gives the header.
pub(crate) fn rebuild_with<R: Runner + ?Sized>(
    entry: Version,
    list: &[(PublicKey, NonZeroU64)],
    c: &Header,
    runner: &R,
) -> Result<KeyList, ListError> {
    crate::demand(c.version() == entry, ListError::OtherHeader)?;
    let sigma = c.sigma();
    let salt = Salt::Drawn(core::array::from_fn(|i| (sigma[i / 8] >> (8 * (i % 8))) as u8));
    // The cheap tests come before the tables, so that the supplier of a list cannot set the cost.
    screened(entry, entry, list, salt)?;
    crate::demand(list.len() as u64 == u64::from(c.n()), ListError::OtherHeader)?;
    let r = register_with(entry, entry, list, salt, runner)?;
    crate::demand(r.header() == c, ListError::OtherHeader)?;
    Ok(r)
}
impl KeyList {
    /// The header.
    pub fn header(&self) -> &Header {
        &self.0.header
    }
    /// The check of one signature. The caller has tested the form.
    pub(crate) fn check_signature(
        &self,
        m: &Message,
        index: u32,
        sig: &[u8],
    ) -> Result<Checked, BadSignature> {
        let key = self.key(index).ok_or(BadSignature::Index)?;
        crate::demand(sig.len() == SIG_BYTES, BadSignature::Signature)?;
        let mut copy = [0; SIG_BYTES];
        copy.copy_from_slice(sig);
        let sig = Box::new(copy);
        let valid =
            mldsa::verify::verify_internal(mldsa::params::Set::MlDsa65, key.as_bytes(), m.mprime(), &copy);
        crate::demand(
            valid && ball_fits(&copy[..48], crate::register::signature::stream_cap(m.mprime().len())),
            BadSignature::Signature,
        )?;
        Ok(Checked { id: self.0.header.id(), message: m.clone(), index, sig })
    }
    pub(crate) fn key(&self, index: u32) -> Option<&PublicKey> {
        self.0.keys.get(index as usize)
    }
    /// The siblings on the path of shard t to the top, lowest first.
    pub(crate) fn path(&self, t: u32) -> Option<Vec<&[u64]>> {
        let (levels, mut at) = (&self.0.index, t as usize);
        levels.first()?.get(at)?;
        let mut out = Vec::new();
        for level in &levels[..levels.len() - 1] {
            out.push(&level.get(at ^ 1)?[..]);
            at /= 2;
        }
        Some(out)
    }
}
/// Whether SampleInBall ends within "cap" bytes of its stream, which is all that the circuit reads.
fn ball_fits(c_tilde: &[u8], cap: usize) -> bool {
    let mut bytes = [0u8; 264];
    mldsa::keccak::Xof::shake256().with(c_tilde).finish().squeeze(&mut bytes);
    let mut kept = 0;
    for t in 8..cap {
        if kept < 49 && usize::from(bytes[t]) <= 207 + kept {
            kept += 1
        }
    }
    kept == 49
}

#[cfg(test)]
mod tests;
