//! Inner proofs over registered keys: the prover, and the check that each aggregator runs.
use super::common::*;
use crate::forms::common::Class;
use crate::forms::common::InnerWitness;
use crate::forms::common::check_inner;
use crate::forms::common::check_inner_each;
use crate::forms::common::climb;
use crate::forms::common::com_words;
use crate::forms::common::descriptor;
use crate::forms::common::inner_words;
use crate::forms::common::key_table;
use crate::forms::common::prove_inner;
use crate::forms::common::prove_inner_each;
use crate::forms::common::salt_of;
use crate::forms::messages;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::key_table::KeyTable;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::field::E;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use aggregate_verify::Check;
use aggregate_verify::Checked;
use aggregate_verify::Header;
use aggregate_verify::Id;
use aggregate_verify::KeyList;
use aggregate_verify::Message;
use aggregate_verify::PairList;
use aggregate_verify::Refusal;
use aggregate_verify::Version;
use aggregate_verify::prover as read;
use core::num::NonZeroUsize;
use rayon::ThreadPool;
/// The two-layer form that this build serves.
pub const TWO_LAYER: Version = if cfg!(feature = "module") { Version::Module } else { Version::Ring };
pub(super) fn serves(c: &Header) -> bool {
    (read::version(c) == Version::Module) == cfg!(feature = "module")
}
/// The bytes of an inner proof: shard, bitmap, commitment, path and proof.
pub fn inner_bytes(inner: &InnerWitness) -> Vec<u8> {
    let mut b = vec![inner.shard as u8];
    for w in [&inner.bits[..], &inner.com, inner.path.as_flattened(), &inner.proof] {
        put_words(&mut b, w)
    }
    b
}
/// The key table of one shard, with its path to the top.
struct Shard {
    number: usize,
    key_table: KeyTable,
    path: Vec<Digest>,
}
/// A prover of inner proofs. It holds the key tables of its shards.
pub struct Prover {
    key_list: KeyList,
    shards: Vec<Shard>,
    base: InnerSystem,
    inner_words: usize,
    threads: Threads,
}
impl Prover {
    /// A prover for all shards of the list.
    pub fn new(r: &KeyList, threads: NonZeroUsize) -> Result<Self, Fault> {
        Self::on(r, 0..read::used_shards(r.header()), threads)
    }
    /// A prover for one shard.
    pub fn of_shard(r: &KeyList, shard: u8, threads: NonZeroUsize) -> Result<Self, Fault> {
        Self::on(r, shard.into()..u32::from(shard) + 1, threads)
    }
    fn on(r: &KeyList, numbers: core::ops::Range<u32>, threads: NonZeroUsize) -> Result<Self, Fault> {
        if !serves(r.header()) {
            return Err(Fault::System);
        }
        let (c, threads) = (r.header(), Threads::new(threads)?);
        let (ln, full) = (read::ln(c), read::keys_a_shard(c));
        let shard = |base: &InnerSystem, t: u32| {
            let keys: Vec<_> = (t * full..(t + 1) * full).filter_map(|i| read::key(r, i)).collect();
            let digest = |d: &[u64]| d.try_into().ok();
            let path = read::path(r, t)
                .filter(|_| !keys.is_empty())?
                .into_iter()
                .map(digest)
                .collect::<Option<_>>()?;
            let s =
                Shard { number: t as usize, key_table: key_table(base, &keys, &read::sigma(c)).ok()?, path };
            leads_to_top(base, c, &s.key_table.com_words(), s.number, &s.path).then_some(s)
        };
        let set_up = || {
            let base = InnerSystem::registered(ln.into()).for_version(read::version(c).byte().into());
            let shards = numbers.map(|t| shard(&base, t)).collect::<Option<_>>();
            Ok((shards.ok_or(Fault::KeyTable)?, inner_words(&base), base))
        };
        let (shards, inner_words, base) = threads.call(|| Fault::Panic, |pool| pool.install(set_up))?;
        Ok(Self { key_list: r.clone(), shards, base, inner_words, threads })
    }
    /// ProveInner: one proof for checked signatures of one shard.
    pub fn prove_inner(&mut self, signatures: &[Checked]) -> Result<Vec<u8>, ProveError> {
        let Self { key_list, shards, base, inner_words, threads } = self;
        threads.call(
            || ProveError::Fault(Fault::Panic),
            |pool| prove_in(pool, key_list.header(), shards, base, *inner_words, signatures),
        )
    }
}
fn prove_in(
    pool: &ThreadPool,
    c: &Header,
    shards: &[Shard],
    base: &mut InnerSystem,
    inner_words: usize,
    signatures: &[Checked],
) -> Result<Vec<u8>, ProveError> {
    let first = signatures.first().ok_or(ProveError::Empty)?;
    let (m, ln, full) = (read::checked_message(first), read::ln(c), read::keys_a_shard(c));
    let shard_of = |v: &Checked| (read::checked_index(v) / full) as usize;
    let each = read::version(c) == TWO_LAYER;
    let other = |v: &Checked| !each && read::checked_message(v) != m;
    let mismatch = |v: &Checked| *read::checked_id(v) != c.id() || other(v) || shard_of(v) != shard_of(first);
    if signatures.iter().any(mismatch) {
        return Err(ProveError::Mismatch);
    }
    let shard = shards.iter().find(|s| s.number == shard_of(first)).ok_or(ProveError::Mismatch)?;
    let mut by_index: Vec<&Checked> = signatures.iter().collect();
    by_index.sort_by_key(|v| read::checked_index(v));
    by_index.dedup_by(|a, b| {
        read::checked_index(a) == read::checked_index(b)
            && read::checked_message(a) == read::checked_message(b)
    });
    if by_index.windows(2).any(|x| read::checked_index(x[0]) == read::checked_index(x[1])) {
        return Err(ProveError::Mismatch);
    }
    if by_index.len() > (1 << ln) - SPARE {
        return Err(ProveError::TooMany);
    }
    let indices: Vec<usize> = by_index.iter().map(|v| (read::checked_index(v) % full) as usize).collect();
    let sigs: Vec<_> = by_index.iter().map(|v| read::checked_signature(v)).collect();
    let listed: Vec<&Message> = by_index.iter().map(|v| read::checked_message(v)).collect();
    pool.install(|| {
        let named = match each {
            true => Some((
                read::message_digest(c, &listed).ok_or(ProveError::TooMany)?,
                slots_of(listed.iter().copied()),
            )),
            false => None,
        };
        if each {
            base.set_each()
        } else {
            base.set_message(read::bytes_of(m))
        }
        base.set_salt(&salt_of(&read::sigma(c)));
        attempts(|counter| {
            let l = match &named {
                Some((digest, slots)) => {
                    prove_inner_each(base, &shard.key_table, &indices, &sigs, digest, slots, counter)
                }
                None => prove_inner(base, &shard.key_table, &indices, &sigs, counter),
            };
            let b = inner_bytes(&InnerWitness {
                shard: shard.number,
                path: shard.path.clone(),
                ..l.map_err(|_| Fault::Prover)?
            });
            let signed = listed[..if each { listed.len() } else { 1 }].iter().map(|&m| m.clone()).collect();
            let (witness, _) = parsed(c, base, inner_words, &b).map_err(|_| Fault::Refused)?;
            checked(base, c, signed, witness).map_err(|_| Fault::Refused)?;
            Ok(b)
        })
    })
}
/// The words of the messages by slot.
pub(super) fn slots_of<'a>(listed: impl Iterator<Item = &'a Message>) -> Vec<messages::Words> {
    messages::slots(listed.map(|m| *read::words_of(m)))
}
/// Whether a commitment and its path lead to the header's top.
fn leads_to_top(base: &InnerSystem, c: &Header, com: &[u64], shard: usize, path: &[Digest]) -> bool {
    let (salt, class) = (salt_of(&read::sigma(c)), Class { lc: read::lc(c).into(), ln: read::ln(c).into() });
    com.len() == com_words(base)
        && climb(&salt, class, descriptor(base, &salt, com), shard, path)
            .is_some_and(|top| top == read::root(c))
}
/// Runs the inner verifier, and keeps what the next proof needs.
fn checked(
    base: &InnerSystem,
    c: &Header,
    messages: Vec<Message>,
    mut witness: InnerWitness,
) -> Result<InnerProof, &'static str> {
    if !leads_to_top(base, c, &witness.com, witness.shard, &witness.path) {
        return Err("the inner proof is over another key table");
    }
    let salt = salt_of(&read::sigma(c));
    witness.lanes = if read::version(c) == TWO_LAYER {
        let listed: Vec<&Message> =
            messages.iter().cycle().take(indices_in(&witness.bits, 0).count()).collect();
        let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
        let mut value = None;
        let table = |slot: &[E], row: &[E]| {
            value = read::message_table_value(read::version(c), &listed, &limbs(slot), &limbs(row));
            E(value.unwrap_or_default())
        };
        let digest = read::message_digest(c, &listed).ok_or("the messages have no digest")?;
        check_inner_each(base, &salt, &digest, &witness, table)?;
        [&digest[..], &value.ok_or("the messages have no table")?].concat()
    } else {
        let words = read::words_of(&messages[0]);
        check_inner(base, &salt, words, &witness)?;
        words.to_vec()
    };
    let first = witness.shard as u32 * read::keys_a_shard(c);
    Ok(InnerProof { id: c.id(), messages, first, witness })
}

/// What an inner proof is checked against.
#[derive(Clone, Copy, Debug)]
pub enum Signed<'a> {
    /// One message for all signers.
    One(&'a Message),
    /// A pair list, of which the pairs of the proof's signers are read.
    PairList(&'a PairList),
}
impl<'a> From<&'a Message> for Signed<'a> {
    fn from(m: &'a Message) -> Self {
        Self::One(m)
    }
}
impl<'a> From<&'a PairList> for Signed<'a> {
    fn from(s: &'a PairList) -> Self {
        Self::PairList(s)
    }
}

/// An inner proof that passed its check.
#[derive(Clone)]
pub struct InnerProof {
    id: Id,
    messages: Vec<Message>,
    first: u32,
    witness: InnerWitness,
}
impl core::fmt::Debug for InnerProof {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        f.debug_struct("InnerProof")
            .field("id", &self.id)
            .field("indices", &self.indices().collect::<Vec<_>>())
            .finish()
    }
}
impl InnerProof {
    /// The indices of its signers.
    pub fn indices(&self) -> impl Iterator<Item = u32> + '_ {
        indices_in(&self.witness.bits, self.first)
    }
    pub(super) fn id(&self) -> &Id {
        &self.id
    }
    #[cfg(not(feature = "module"))]
    pub(super) fn message(&self) -> &Message {
        &self.messages[0]
    }
    pub(super) fn listed(&self) -> impl Iterator<Item = &Message> {
        self.messages.iter().cycle().take(self.indices().count())
    }
    pub(super) fn witness(&self) -> &InnerWitness {
        &self.witness
    }
}
/// The answer of a check that did not end, through a panic or a thread that could not start. It accepts nothing.
fn failed() -> Refusal {
    refused(Check::InnerProof)
}
/// CheckInner.
pub(super) fn check_one(
    threads: &Threads,
    c: &Header,
    base: &InnerSystem,
    inner_words: usize,
    on: Signed,
    bytes: &[u8],
) -> Result<InnerProof, Refusal> {
    let check_one = || check_here(c, base, inner_words, on, bytes);
    threads.call(failed, |pool| pool.install(check_one))
}
/// CheckInner on several proofs side by side.
pub(super) fn check_all(
    threads: &Threads,
    c: &Header,
    base: &InnerSystem,
    inner_words: usize,
    on: Signed,
    all: &[&[u8]],
) -> Vec<Result<InnerProof, Refusal>> {
    use rayon::prelude::*;
    let one = |b: &&[u8]| caught(failed, || check_here(c, base, inner_words, on, b));
    let done = threads.call(|| (), |pool| Ok(pool.install(|| all.par_iter().map(one).collect())));
    done.unwrap_or_else(|()| all.iter().map(|_| Err(failed())).collect())
}
fn check_here(
    c: &Header,
    base: &InnerSystem,
    inner_words: usize,
    on: Signed,
    bytes: &[u8],
) -> Result<InnerProof, Refusal> {
    let (witness, first) = parsed(c, base, inner_words, bytes)?;
    let messages = match on {
        Signed::One(m) => vec![m.clone()],
        Signed::PairList(s) => {
            read::messages_in(s, indices_in(&witness.bits, first)).ok_or(Refusal::Cover)?
        }
    };
    checked(base, c, messages, witness).map_err(|_| refused(Check::InnerProof))
}
/// The parts of an inner proof, and the first index of its shard.
fn parsed(
    c: &Header,
    base: &InnerSystem,
    inner_words: usize,
    bytes: &[u8],
) -> Result<(InnerWitness, u32), Refusal> {
    let (size, steps, com) = (1 << read::ln(c), usize::from(read::lc(c) - read::ln(c)), com_words(base));
    if bytes.len() != 1 + size / 8 + 8 * (com + HW * steps + inner_words) {
        return Err(Refusal::Length);
    }
    let shard = usize::from(bytes[0]);
    let (map, rest) = bytes[1..].split_at(size / 8);
    let full = read::keys_a_shard(c) as usize;
    let indices = (read::indices(c) as usize).saturating_sub(shard * full).min(full);
    let bits = bitmap(map, indices, size / 64)?;
    if indices_in(&bits, 0).count() > size - SPARE {
        return Err(Refusal::Bitmap);
    }
    let rest = words(rest);
    let (com, rest) = rest.split_at(com);
    let (path, proof) = rest.split_at(HW * steps);
    let path = path.as_chunks().0.to_vec();
    Ok((
        InnerWitness { lanes: Vec::new(), com: com.to_vec(), shard, path, bits, proof: proof.to_vec() },
        (shard * full) as u32,
    ))
}

#[cfg(test)]
pub(super) mod cheats;
#[cfg(feature = "cheat")]
mod forge;
