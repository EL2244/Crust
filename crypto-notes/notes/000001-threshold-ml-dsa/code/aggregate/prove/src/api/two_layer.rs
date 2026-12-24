//! The aggregator of the two-layer form, on the digest of this build.
use super::common::*;
use super::inner::InnerProof;
use super::inner::Signed;
use super::inner::TWO_LAYER;
use super::inner::check_all;
use super::inner::check_one;
use super::inner::slots_of;
use crate::forms::common::InnerWitness;
use crate::forms::common::inner_words;
use crate::forms::common::salt_of;
use crate::forms::pinned::pinned_two_layer;
use crate::forms::two_layer::Class;
pub use crate::forms::two_layer::ParamSet;
use crate::forms::two_layer::TwoLayerProver;
use crate::forms::two_layer::Witness;
use crate::outer::system::Proof;
use aggregate_verify::Header;
use aggregate_verify::PairList;
use aggregate_verify::Refusal;
use aggregate_verify::prover as read;
#[cfg(not(feature = "module"))]
use aggregate_verify::ring as form;
#[cfg(feature = "module")]
use aggregate_verify::two_layer as form;
use core::num::NonZeroUsize;

#[cfg(feature = "cheat")]
mod forge;

/// The bytes of an aggregate: system byte, entries, accumulator and proof.
pub fn aggregate_bytes(
    q: &TwoLayerProver,
    param_set: ParamSet,
    c: &Header,
    entries: &[(&InnerWitness, u8)],
    pf: &Proof,
) -> Option<Vec<u8>> {
    let mut b = vec![q.at(param_set)?.0.byte()];
    for (inner, pair_list) in entries {
        b.push(inner.shard as u8 + 16 * pair_list);
        put_bitmap(&mut b, read::indices(c).min(read::keys_a_shard(c)) as usize, &inner.bits)
    }
    put_words(&mut b, &q.acc_of(pf));
    put_words(&mut b, &pf.words);
    Some(b)
}
/// The pair lists that the proofs give under their numbers. None if a number is left out, or an index has two messages.
fn pair_lists_of(proofs: &[(&InnerProof, u8)]) -> Option<Vec<PairList>> {
    let pair_list = |r: u8| {
        let mut pairs: Vec<_> =
            proofs.iter().filter(|x| x.1 == r).flat_map(|x| x.0.indices().zip(x.0.listed())).collect();
        pairs.sort_by_key(|x| x.0);
        pairs.dedup();
        PairList::new(pairs.into_iter()).ok()
    };
    (0..=proofs.iter().map(|x| x.1).max().filter(|&r| r < 4)?).map(pair_list).collect()
}

#[cfg(feature = "module")]
const _: () = assert!(
    crate::lattice::inner::module_digest::RANK == aggregate_verify::prover::MODULE_RANK
        && crate::lattice::inner::module_digest::WIDTH == aggregate_verify::prover::MODULE_WIDTH,
    "the verifier's rank and width differ from the circuits'"
);
const _: () = assert!(
    crate::lattice::inner::digest::SPARE == aggregate_verify::prover::spare(TWO_LAYER),
    "the verifier's count of spare slots differs from the circuits'"
);

/// Checks inner proofs and proves aggregates. It holds no key and no signature.
pub struct Aggregator {
    header: Header,
    systems: Vec<TwoLayerProver>,
    loaded: form::Systems,
    inner_words: usize,
    threads: Threads,
}
impl Aggregator {
    /// An aggregator for the header. It builds the systems of the class from their pins.
    pub fn new(c: &Header, threads: NonZeroUsize) -> Result<Self, Fault> {
        if read::version(c) != TWO_LAYER {
            return Err(Fault::System);
        }
        let class = Class { lc: read::lc(c).into(), ln: read::ln(c).into() };
        let threads = Threads::new(threads)?;
        let build = || {
            let (systems, loaded) = rayon::join(|| pinned_two_layer(class), || form::load_for(c));
            let systems = systems.ok().filter(|_| loaded.serves(c)).ok_or(Fault::System)?;
            Ok((inner_words(&systems[0].base.sys), systems, loaded))
        };
        let (inner_words, systems, loaded) = threads.call(|| Fault::Panic, |pool| pool.install(build))?;
        Ok(Self { header: c.clone(), systems, loaded, inner_words, threads })
    }
    /// CheckInner, on one message or on a pair list.
    pub fn check_inner<'a>(
        &self,
        signed: impl Into<Signed<'a>>,
        bytes: &[u8],
    ) -> Result<InnerProof, Refusal> {
        check_one(
            &self.threads,
            &self.header,
            &self.systems[0].base.sys,
            self.inner_words,
            signed.into(),
            bytes,
        )
    }
    /// CheckInner on several proofs side by side.
    pub fn check_inner_all<'a>(
        &self,
        signed: impl Into<Signed<'a>>,
        all: &[&[u8]],
    ) -> Vec<Result<InnerProof, Refusal>> {
        check_all(
            &self.threads,
            &self.header,
            &self.systems[0].base.sys,
            self.inner_words,
            signed.into(),
            all,
        )
    }
    /// Aggregate: one to four inner proofs, each with the number of its pair list.
    pub fn aggregate(
        &self,
        proofs: &[(&InnerProof, u8)],
        param_set: ParamSet,
    ) -> Result<Vec<u8>, ProveError> {
        let (c, last) = (&self.header, proofs.len().checked_sub(1).ok_or(ProveError::Empty)?);
        let ours = proofs.iter().all(|x| *x.0.id() == c.id());
        let pair_lists = pair_lists_of(proofs).filter(|_| ours).ok_or(ProveError::Mismatch)?;
        let q = self.systems.iter().find(|q| q.form.k >= proofs.len()).ok_or(ProveError::TooMany)?;
        let inner = proofs.iter().map(|x| x.0.witness().clone()).collect();
        let w = Witness::filled(q.form.k, &salt_of(&read::sigma(c)), inner);
        let slots: Vec<_> = proofs.iter().map(|x| slots_of(x.0.listed())).collect();
        let tables: Vec<_> = (0..q.form.k).map(|i| &slots[i.min(last)][..]).collect();
        let entries: Vec<_> = w.proofs.iter().enumerate().map(|(i, w)| (w, proofs[i.min(last)].1)).collect();
        let attempt = |counter| {
            let pf =
                q.prove(param_set, &w, &tables, read::id_words(c), counter).map_err(|_| Fault::Prover)?;
            let b = aggregate_bytes(q, param_set, c, &entries, &pf).ok_or(Fault::System)?;
            form::verify_each(&self.loaded, c, &pair_lists, &b).map_err(|_| Fault::Refused)?;
            Ok(b)
        };
        self.threads.call(|| ProveError::Fault(Fault::Panic), |pool| pool.install(|| attempts(attempt)))
    }
}
