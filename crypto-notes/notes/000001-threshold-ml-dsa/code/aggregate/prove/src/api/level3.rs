//! The aggregator of the form near category 3 (two-layer-variants.md, section 2).
use super::common::*;
use super::inner::InnerProof;
use super::inner::check_one;
pub use crate::forms::common::ParamSet;
use crate::forms::common::inner_words;
use crate::forms::common::salt_of;
use crate::forms::level3::FORMS;
use crate::forms::level3::Form;
use crate::forms::level3::Level3Prover;
use crate::forms::level3::Witness;
use crate::forms::pinned::pinned_level3;
use crate::forms::pinned::with_pinned_set;
use crate::outer::system::Proof;
use aggregate_verify::Header;
use aggregate_verify::Message;
use aggregate_verify::Need;
use aggregate_verify::Refusal;
use aggregate_verify::Version;
use aggregate_verify::level3::Systems;
use aggregate_verify::level3::load_for;
use aggregate_verify::level3::verify;
use aggregate_verify::prover as read;
use core::num::NonZeroU64;
use core::num::NonZeroUsize;

#[cfg(feature = "cheat")]
mod forge;

/// The bytes of an aggregate: system byte, bitmap, digest words, accumulator and proof.
fn aggregate_bytes(class: u8, q: &Level3Prover, n: usize, pf: &Proof) -> Vec<u8> {
    let mut b = vec![class];
    put_bitmap(&mut b, n, &pf.stmt[q.k().fmt.payload_at()..]);
    put_words(&mut b, q.shown_of(pf));
    put_words(&mut b, &q.acc_of(pf));
    put_words(&mut b, &pf.words);
    b
}
/// Checks inner proofs and proves aggregates. It holds no key and no signature.
pub struct Aggregator {
    header: Header,
    q: Level3Prover,
    loaded: Systems,
    inner_words: usize,
    threads: Threads,
}
impl Aggregator {
    /// An aggregator for the header.
    pub fn new(c: &Header, threads: NonZeroUsize) -> Result<Self, Fault> {
        let fits = |f: &Form| {
            read::version(c) == Version::Level3
                && f.ln == usize::from(read::ln(c))
                && f.param_set == ParamSet::Small
        };
        let form = FORMS.into_iter().find(fits).ok_or(Fault::System)?;
        let threads = Threads::new(threads)?;
        let build = || {
            let (q, loaded) =
                rayon::join(|| with_pinned_set(pinned_level3(form)?, ParamSet::Fast), || load_for(c));
            let q = q.ok().filter(|_| loaded.serves(c)).ok_or(Fault::System)?;
            Ok((inner_words(&q.base.sys), q, loaded))
        };
        let (inner_words, q, loaded) = threads.call(|| Fault::Panic, |pool| pool.install(build))?;
        Ok(Self { header: c.clone(), q, loaded, inner_words, threads })
    }
    /// CheckInner.
    pub fn check_inner(&self, m: &Message, bytes: &[u8]) -> Result<InnerProof, Refusal> {
        check_one(&self.threads, &self.header, &self.q.base.sys, self.inner_words, m.into(), bytes)
    }
    /// Aggregate, over one inner proof.
    pub fn aggregate(&self, inner: &InnerProof, param_set: ParamSet) -> Result<Vec<u8>, ProveError> {
        let (c, q, m) = (&self.header, &self.q, inner.message());
        if *inner.id() != c.id() {
            return Err(ProveError::Mismatch);
        }
        let class = q.at(param_set).ok_or(ProveError::Fault(Fault::System))?.0.class();
        let w = Witness {
            lanes: read::words_of(m).to_vec(),
            salt: salt_of(&read::sigma(c)),
            inner: inner.witness().clone(),
        };
        let attempt = |counter| {
            let pf = q.prove(param_set, &w, read::id_words(c), counter).map_err(|_| Fault::Prover)?;
            let b = aggregate_bytes(class, q, read::indices(c) as usize, &pf);
            verify(&self.loaded, c, m, &b, Need::AtLeast(NonZeroU64::MIN)).map_err(|_| Fault::Refused)?;
            Ok(b)
        };
        self.threads.call(|| ProveError::Fault(Fault::Panic), |pool| pool.install(|| attempts(attempt)))
    }
}
