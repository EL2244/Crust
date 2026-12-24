//! The prover and the aggregator for unregistered keys (unregistered-keys.md).
use super::common::*;
use crate::forms::any_keys;
use crate::forms::any_keys::AnyKeysProver;
pub use crate::forms::any_keys::ParamSet;
use crate::forms::any_keys::inner_words;
use crate::forms::common::com_words;
use crate::forms::common::descriptor;
use crate::forms::common::salt_of;
use crate::forms::inner_any_keys::verify_native;
use crate::forms::pinned::pinned_any;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::key_table::KeyTable;
use crate::lattice::inner::pins;
use crate::lattice::inner::system::Entry;
use crate::lattice::inner::system::InnerSystem;
use crate::lattice::inner::system::prove_any_keys;
use crate::lattice::set::PK_BYTES;
use crate::lattice::set::SIG_BYTES;
use crate::outer::field::E;
use crate::outer::hash::Salt;
use crate::outer::keccak::Digest;
use aggregate_verify::Check;
use aggregate_verify::Refusal;
use aggregate_verify::any_keys::Key;
use aggregate_verify::any_keys::Message;
use aggregate_verify::any_keys::Systems;
use aggregate_verify::any_keys::load;
use aggregate_verify::any_keys::verify;
use aggregate_verify::prover::any as read;
use aggregate_verify::prover::any::Row as Words;
use core::num::NonZeroUsize;

#[cfg(feature = "cheat")]
mod forge;
#[cfg(feature = "cheat")]
pub use forge::value_at;

/// An entry with its signature.
#[derive(Clone, Copy)]
pub struct Signed<'a> {
    /// The key.
    pub pk: &'a [u8; PK_BYTES],
    /// The message.
    pub message: &'a Message,
    /// The signature.
    pub sig: &'a [u8; SIG_BYTES],
}
/// Why ProveInner gave no proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoProof {
    /// The signature of this entry cannot be proved. Among several, this is the first that is not valid.
    Entry(usize),
    /// Another reason.
    ProveError(ProveError),
}
/// The least entry that ML-DSA refuses, or the entry at which the prover stopped if it refuses none.
fn blamed(signed: &[Signed], stopped: usize) -> usize {
    let valid =
        |x: &Signed| mldsa::verify::verify_internal(mldsa::Set::MlDsa65, x.pk, x.message.as_bytes(), x.sig);
    signed.iter().position(|x| !valid(x)).unwrap_or(stopped)
}
/// The digest of the constant table with this commitment.
pub fn table_root(base: &InnerSystem, com: &[u64]) -> Digest {
    descriptor(base, &salt_of(&read::sigma()), com)
}
/// Runs the inner verifier, and keeps what the outer proof needs.
fn checked(
    base: &InnerSystem,
    salt: Salt,
    rows: &[Words],
    com: Vec<u64>,
    proof: Vec<u64>,
) -> Option<any_keys::Inner> {
    let (digest, count) = (read::message_digest(&salt, rows)?, (SPARE + rows.len()) as u64);
    let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    let mut valued = false;
    let table = |slot: &[E], at: &[E]| {
        let value = read::key_table_value(rows, &limbs(slot), &limbs(at));
        valued = value.is_some();
        E(value.unwrap_or_default())
    };
    let value = verify_native(base, &salt, &digest, &com, rows.len(), &proof, table).ok()?;
    valued.then_some(any_keys::Inner { com, count, salt, digest, value, proof })
}
/// The prover's test of its own proof.
fn own_check(
    base: &InnerSystem,
    salt: &Salt,
    rows: &[Words],
    digest: &Digest,
    com: &[u64],
    proof: &[u64],
) -> bool {
    let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    let mut valued = false;
    let table = |slot: &[E], at: &[E]| {
        let value = read::key_table_value(rows, &limbs(slot), &limbs(at));
        valued = value.is_some();
        E(value.unwrap_or_default())
    };
    verify_native(base, salt, digest, com, rows.len(), proof, table).is_ok() && valued
}

/// A prover of inner proofs of one size.
pub struct Prover {
    base: InnerSystem,
    table: KeyTable,
    threads: Threads,
}
impl Prover {
    /// A prover for 2^ln slots. It builds the constant table and compares it with the pin.
    pub fn new(ln: usize, threads: NonZeroUsize) -> Result<Self, Fault> {
        if !any_keys::CIRCUITS.iter().any(|c| c.0 == ln) {
            return Err(Fault::System);
        }
        let threads = Threads::new(threads)?;
        let set_up = || {
            let p = pins::any(ln).par().with_pairs_alone();
            let (base, table) = rayon::join(|| InnerSystem::any(ln), || KeyTable::table(&p, &read::sigma()));
            let table = table.map_err(|_| Fault::KeyTable)?;
            let pinned =
                base.p == p && read::roots().contains(&(ln as u8, table_root(&base, &table.com_words())));
            pinned.then_some((base, table)).ok_or(Fault::KeyTable)
        };
        let (base, table) = threads.call(|| Fault::Panic, |pool| pool.install(set_up))?;
        Ok(Self { base, table, threads })
    }
    /// The digest of its constant table.
    pub fn table_digest(&self) -> Digest {
        table_root(&self.base, &self.table.com_words())
    }
    /// ProveInner.
    pub fn prove_inner(&self, signed: &[Signed]) -> Result<Vec<u8>, NoProof> {
        let (base, ln) = (&self.base, self.base.p.log_keys);
        if signed.is_empty()
            || SPARE + signed.len() > 1 << ln
            || !read::within_cap(signed.iter().map(|x| x.message))
        {
            return Err(NoProof::ProveError(if signed.is_empty() {
                ProveError::Empty
            } else {
                ProveError::TooMany
            }));
        }
        let system = NoProof::ProveError(ProveError::Fault(Fault::System));
        let make = || {
            let keys = Key::many(&signed.iter().map(|x| x.pk).collect::<Vec<_>>()).map_err(|_| system)?;
            let listed = read::rows(&keys.iter().zip(signed.iter().map(|x| x.message)).collect::<Vec<_>>());
            let mut by: Vec<usize> = (0..signed.len()).collect();
            by.sort_by(|&a, &b| read::order(&listed[a], &listed[b]));
            let rows: Vec<Words> = by.iter().map(|&i| listed[i]).collect();
            let mu = |r: &Words| core::array::from_fn(|i| (r[r.len() - 8 + i / 8] >> (8 * (i % 8))) as u8);
            let mus: Vec<[u8; 64]> = rows.iter().map(mu).collect();
            let entries: Vec<_> = by
                .iter()
                .zip(&mus)
                .map(|(&i, mu)| Entry { pk: signed[i].pk, mu, sig: signed[i].sig })
                .collect();
            let salt = salt_of(&read::inner_salt(by.iter().map(|&i| &keys[i])));
            let digest = read::message_digest(&salt, &rows).ok_or(system)?;
            let attempt = |counter| {
                let proof =
                    match prove_any_keys(base, &salt, &self.table, &entries, &digest, [counter, 0, 0, 0]) {
                        Ok(proof) => proof,
                        Err(j) => {
                            return Ok(Err(NoProof::Entry(blamed(signed, *by.get(j).ok_or(Fault::Prover)?))));
                        }
                    };
                let com = self.table.com_words();
                own_check(base, &salt, &rows, &digest, &com, &proof).then_some(()).ok_or(Fault::Refused)?;
                let mut b = vec![ln as u8];
                put_words(&mut b, &[com, proof].concat());
                Ok(Ok(b))
            };
            attempts(attempt).map_err(NoProof::ProveError)?
        };
        self.threads.call(|| NoProof::ProveError(ProveError::Fault(Fault::Panic)), |pool| pool.install(make))
    }
}

/// An inner proof that passed its check.
#[derive(Clone)]
pub struct InnerProof {
    ln: usize,
    entries: Vec<(Key, Message)>,
    rows: Vec<Words>,
    witness: any_keys::Inner,
}
impl InnerProof {
    /// The count of its entries.
    pub fn entries(&self) -> usize {
        self.rows.len()
    }
}
/// The ordered list of the entries of all proofs, and the bitmap of each proof over it. An entry stands as often as
/// the proof that holds it most often.
fn union<'a>(proofs: &[&'a InnerProof]) -> (Vec<(&'a Key, &'a Message)>, Vec<Vec<u64>>) {
    let mut all: Vec<_> = proofs.iter().flat_map(|l| l.rows.iter().zip(&l.entries)).collect();
    let mut bits = vec![vec![0u64; all.len().div_ceil(64)]; proofs.len()];
    all.sort_by(|a, b| read::order(a.0, b.0));
    all.dedup_by(|a, b| a.0 == b.0);
    let (mut list, mut at) = (Vec::new(), vec![0; proofs.len()]);
    for (row, entry) in all {
        let mut most = 0;
        for (c, inner) in proofs.iter().enumerate() {
            let held = inner.rows[at[c]..].iter().take_while(|r| *r == row).count();
            (list.len()..list.len() + held).for_each(|i| bits[c][i / 64] |= 1 << (i % 64));
            (at[c], most) = (at[c] + held, most.max(held))
        }
        list.extend(core::iter::repeat_n((&entry.0, &entry.1), most))
    }
    (list, bits)
}

/// The last step of CheckInner: the commitment hashes to the root of the constant table, and the verifier accepts.
fn checked_under(
    base: &InnerSystem,
    root: &Digest,
    entries: &[(&Key, &Message)],
    bytes: &[u8],
) -> Option<InnerProof> {
    let mut by: Vec<_> = read::rows(entries).into_iter().zip(entries).collect();
    by.sort_by(|a, b| read::order(&a.0, &b.0));
    let (rows, entries): (Vec<_>, Vec<(Key, Message)>) =
        by.into_iter().map(|(row, e)| (row, (e.0.clone(), e.1.clone()))).unzip();
    let mut com = words(bytes);
    let proof = com.split_off(com_words(base));
    let ours = table_root(base, &com) == *root;
    let salt = salt_of(&read::inner_salt(entries.iter().map(|e| &e.0)));
    let witness = ours.then(|| checked(base, salt, &rows, com, proof))??;
    Some(InnerProof { ln: base.p.log_keys, entries, rows, witness })
}

struct Held {
    q: AnyKeysProver,
    root: Digest,
    inner_words: usize,
}
/// Checks inner proofs and proves aggregates.
pub struct Aggregator {
    set: Vec<Held>,
    loaded: Systems,
    threads: Threads,
}
impl Aggregator {
    /// An aggregator for all sizes.
    pub fn new(threads: NonZeroUsize) -> Result<Self, Fault> {
        let threads = Threads::new(threads)?;
        let held = |q: AnyKeysProver| {
            let root = read::roots().iter().find(|r| usize::from(r.0) == q.form.ln).ok_or(Fault::System)?.1;
            Ok(Held { root, inner_words: inner_words(&q.base.sys), q })
        };
        let build = || {
            let (systems, loaded) = rayon::join(pinned_any, load);
            let systems = systems.ok().filter(|_| loaded.whole()).ok_or(Fault::System)?;
            Ok((systems.into_iter().map(held).collect::<Result<_, _>>()?, loaded))
        };
        let (set, loaded) = threads.call(|| Fault::Panic, |pool| pool.install(build))?;
        Ok(Self { set, loaded, threads })
    }
    /// CheckInner, on exactly the entries of the proof, in any order.
    pub fn check_inner(&self, entries: &[(&Key, &Message)], bytes: &[u8]) -> Result<InnerProof, Refusal> {
        if !read::within_cap(entries.iter().map(|e| e.1)) {
            return Err(Refusal::Unsupported);
        }
        let (&ln, rest) = bytes.split_first().ok_or(Refusal::Length)?;
        let held =
            self.set.iter().find(|x| x.q.form.ln == usize::from(ln)).ok_or(refused(Check::InnerProof))?;
        let (base, ln) = (&held.q.base.sys, held.q.form.ln);
        if rest.len() != 8 * (com_words(base) + held.inner_words) {
            return Err(Refusal::Length);
        }
        if entries.is_empty() || SPARE + entries.len() > 1 << ln {
            return Err(Refusal::Bitmap);
        }
        let check_one = || checked_under(base, &held.root, entries, rest).ok_or(refused(Check::InnerProof));
        self.threads.call(|| refused(Check::InnerProof), |pool| pool.install(check_one))
    }
    /// Aggregate, over one to four inner proofs of one size.
    pub fn aggregate(&self, proofs: &[&InnerProof], row: ParamSet) -> Result<Vec<u8>, ProveError> {
        let last = *proofs.last().ok_or(ProveError::Empty)?;
        if proofs.iter().any(|l| l.ln != last.ln) {
            return Err(ProveError::Mismatch);
        }
        let fits = |x: &&Held| x.q.form.ln == last.ln && x.q.form.k >= proofs.len();
        let q = &self.set.iter().find(fits).ok_or(ProveError::TooMany)?.q;
        let filled: Vec<&InnerProof> = (0..q.form.k).map(|c| *proofs.get(c).unwrap_or(&last)).collect();
        let (id, sigma) = read::named(
            &filled.iter().map(|l| read::inner_salt(l.entries.iter().map(|e| &e.0))).collect::<Vec<_>>(),
        );
        let w = any_keys::Witness {
            salt: salt_of(&sigma),
            proofs: filled.iter().map(|l| l.witness.clone()).collect(),
        };
        let (list, bits) = union(&filled);
        if !read::within_cap(list.iter().map(|e| e.1)) {
            return Err(ProveError::TooMany);
        }
        let attempt = |counter| {
            let pf = q.prove(row, &w, &id, counter).map_err(|_| Fault::Prover)?;
            let mut b = vec![q.at(row).ok_or(Fault::System)?.0.byte()];
            bits.iter().for_each(|x| put_bitmap(&mut b, list.len(), x));
            put_words(&mut b, &q.acc_of(&pf));
            put_words(&mut b, &pf.words);
            verify(&self.loaded, &list, &b).map_err(|_| Fault::Refused)?;
            Ok(b)
        };
        self.threads.call(|| ProveError::Fault(Fault::Panic), |pool| pool.install(|| attempts(attempt)))
    }
}

#[cfg(test)]
mod tests {
    use super::super::inner::cheats::Pool;
    use super::*;
    use mldsa::Set::MlDsa65;

    /// A proof on two records passes under the count 18 alone, with all else as the honest check has it.
    #[test]
    fn an_inner_proof_passes_under_its_own_count_alone() {
        let message = Message::new(b"", b"a message").unwrap();
        let made = [1, 2].map(|i| {
            let (mut pk, mut sk, mut sig) = ([0; PK_BYTES], vec![0; MlDsa65.sk_len()], [0; SIG_BYTES]);
            assert!(mldsa::sign::keygen(MlDsa65, &[i; 32], &mut pk, &mut sk));
            assert!(mldsa::sign::sign(MlDsa65, &sk, &[], b"a message", &[0; 32], &mut sig));
            (pk, sig)
        });
        let four = NonZeroUsize::new(4).unwrap();
        let prover = Prover::new(6, four).unwrap();
        let signed = made.each_ref().map(|(pk, sig)| Signed { pk, message: &message, sig });
        let mut com = words(&prover.prove_inner(&signed).unwrap()[1..]);
        let proof = com.split_off(com_words(&prover.base));
        let mut keys = made.map(|x| Key::new(&x.0).unwrap());
        let mut rows = read::rows(&keys.each_ref().map(|k| (k, &message)));
        if read::order(&rows[0], &rows[1]).is_gt() {
            keys.reverse();
            rows.reverse()
        }
        let salt = salt_of(&read::inner_salt(keys.iter()));
        let digest = read::message_digest(&salt, &rows).unwrap();
        let under = |records: usize| {
            let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
            let table =
                |slot: &[E], at: &[E]| E(read::key_table_value(&rows, &limbs(slot), &limbs(at)).unwrap());
            verify_native(&prover.base, &salt, &digest, &com, records, &proof, table).map(drop)
        };
        assert!(under(2).is_ok() && under(1).is_err() && under(3).is_err() && under(48).is_err());
        assert_eq!([under(0), under(49)], [Err("signer count"); 2]);
        // More words than the verifier reads, and a verifier whose wirings differ from those that its key names.
        assert!(checked(&prover.base, salt, &rows, com.clone(), proof.clone()).is_some());
        assert!(checked(&prover.base, salt, &rows, com.clone(), [&proof[..], &[0]].concat()).is_none());
        let mut other = InnerSystem::any(6);
        let limbs = std::sync::Arc::make_mut(&mut other.shape.alpha);
        *limbs.iter_mut().find(|x| **x != crate::outer::exponent::NONE).unwrap() ^= 1;
        assert!(checked(&other, salt, &rows, com.clone(), proof.clone()).is_none());
        // The same for the two slot tables.
        for (which, name) in ["signature table", "block table"].into_iter().enumerate() {
            let mut other = InnerSystem::any(6);
            let wide = other.setup.prep.wide.as_mut().and_then(std::sync::Arc::get_mut).unwrap();
            [&mut wide.sig, &mut wide.block][which].gen_rows[0].a1.konst ^= 1;
            let table = |slot: &[E], at: &[E]| {
                let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
                E(read::key_table_value(&rows, &limbs(slot), &limbs(at)).unwrap())
            };
            assert_eq!(verify_native(&other, &salt, &digest, &com, 2, &proof, table).err(), Some(name))
        }
        // A true proof over other pairs under the constant salt passes under its own root alone.
        let slots: Vec<u64> = (SPARE as u64..64).rev().collect();
        let pairs = aggregate_verify::prover::table_pairs(&read::sigma(), &slots, &Pool).unwrap();
        let pairs = [vec![0; pairs.len() / slots.len() * SPARE], pairs].concat();
        let table = KeyTable::table_of(&prover.base.p, &prover.table.salt, pairs).unwrap();
        let (root, entries) = (prover.table_digest(), keys.each_ref().map(|k| (k, &message)));
        let other = Prover { base: InnerSystem::any(6), table, threads: Threads::new(four).unwrap() };
        let bytes = other.prove_inner(&signed).unwrap();
        let taken = |root| checked_under(&prover.base, &root, &entries, &bytes[1..]).is_some();
        assert_eq!([other.table_digest(), root].map(taken), [true, false]);
        let verdict = Aggregator::new(four).unwrap().check_inner(&entries, &bytes).err();
        assert_eq!(verdict, Some(refused(Check::InnerProof)));
        let (_turn, wrong) = (crate::SWITCH.lock(), signed.map(|x| Signed { sig: &[0; SIG_BYTES], ..x }));
        assert_eq!(prover.prove_inner(&wrong).err(), Some(NoProof::Entry(0)));
        assert_eq!(prover.prove_inner(&[signed[0], wrong[1]]).err(), Some(NoProof::Entry(1)))
    }
}
