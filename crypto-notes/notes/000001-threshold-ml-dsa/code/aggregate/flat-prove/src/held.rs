//! Makes an object of the whole or half form on held keys: the refusals of Aggregate, the slots, the digest, `ct`.
//! It follows moraine-flat.md, sections 3 to 5, and section 7 for the whole forms at category 1.
use crate::Error;
use crate::Pool;
use crate::Signature;
use crate::SlotOracle;
use crate::bitmap;
use crate::boolean::Slot;
use crate::link;
use crate::primes;
use crate::primes::Digested;
use crate::writer::Writer;
#[cfg(not(feature = "gf128"))]
use flat_verify::Form;
use flat_verify::Held;
use flat_verify::Kind;
use flat_verify::Messages;
use flat_verify::Refused;
use flat_verify::link::BitClaim;
use flat_verify::link::Shape;
use flat_verify::mldsa::KEY_BYTES;
use flat_verify::mldsa::Shake256;
use flat_verify::mldsa::W1_BYTES;
use flat_verify::object;
use flat_verify::pins;
use flat_verify::pins::Pin;
use flat_verify::statement;
use flat_verify::statement::Hashed;
use flat_verify::statement::Statement;
use rayon::prelude::*;

/// The prover's rounds for the whole forms at category 1 (moraine-flat.md, section 7).
#[cfg(feature = "gf128")]
mod level1;
/// The prover's rounds at category 3 (moraine-flat.md, sections 5 and 6).
#[cfg(not(feature = "gf128"))]
mod level3;

/// The signatures to aggregate, with the list they answer to.
#[derive(Clone, Copy)]
pub struct Votes<'a> {
    /// The keys in index order, 1,952 bytes each.
    pub keys: &'a [[u8; KEY_BYTES]],
    /// What `Hold` kept of these keys.
    pub held: &'a Held,
    /// The set indices, rising.
    pub indices: &'a [usize],
    /// The messages M', one for all indices or one for each index.
    pub messages: Messages<'a>,
    /// One signature for each set index, in the order of `indices`.
    pub signatures: &'a [&'a Signature],
}
/// The points at which a caller of `attempt` may change what an honest prover made.
#[doc(hidden)]
pub enum Stage<'a> {
    /// The slot oracle (C1) and each `w1`, before the digest.
    Built(&'a mut SlotOracle, &'a mut [[u8; W1_BYTES]]),
    /// C1 with its error digits, and `ct`.
    Digested(&'a mut SlotOracle, &'a mut [u8]),
    /// C1 after its commitment, as the later steps read it.
    Committed(&'a mut SlotOracle),
    /// A grinding value of section 7, steps 3 to 10, whose first nonce is then 0. Honest provers name none.
    #[cfg(feature = "gf128")]
    Started(&'a mut Option<u32>),
    /// The last claim and its 64 slices, before they are written (section 7, step 11).
    #[cfg(feature = "gf128")]
    Sliced(&'a flat_verify::claims::Claim, &'a mut [engine::boolean::field::E]),
}
/// What a prover builds once and uses for every proof.
#[derive(Default)]
pub struct Prover {
    /// The slot circuit, which fills the words of each slot.
    pub slot: Slot,
}
/// Proves moraine-flat.md, section 5, steps 2 to 9, from the grinding after the sample `v1`.
/// Returns the bit claim that the link leaves on the plane blocks.
fn link_to_primes(tr: &mut Writer, st: &Statement, c1: &SlotOracle, digested: &Digested) -> BitClaim {
    let ends = primes::prove(tr, st, c1, digested);
    link::prove(
        tr,
        st.pin.form,
        Shape::new(st.pin, st.slots()),
        st.pin.grind_roots,
        c1.block(),
        &ends.ring,
        &ends.ring_weights,
        &ends.digest,
        &ends.digit_weights,
    )
}
impl Prover {
    /// Returns the bytes of an object that the verifier accepts, after checking each attempt with the verifier.
    /// A rare draw can make a proof fail, so the proof carries a counter of attempts.
    pub fn aggregate(&self, form: Kind, votes: Votes) -> Result<Vec<u8>, Error> {
        let pin = pins::pin(form, votes.indices.len()).ok_or(Refused::Unsupported)?;
        let checked = |i: u64| {
            let object = self.attempt(&pin, votes, votes, i, &|_| ())?;
            let verdict = flat_verify::verify(form, votes.held, votes.messages, &object, &Pool);
            verdict.map(|_| object).map_err(Error::Attempts)
        };
        crate::attempts(checked)
    }
    /// Makes one attempt and does not check it. The statement takes its keys and messages from `claimed`.
    /// All else, the digest included, comes from `votes`. `tamper` may change what the steps made.
    /// An honest prover passes the same votes twice and a `tamper` that does nothing.
    #[doc(hidden)]
    pub fn attempt(
        &self,
        pin: &Pin,
        votes: Votes,
        claimed: Votes,
        counter: u64,
        tamper: &dyn Fn(Stage),
    ) -> Result<Vec<u8>, Error> {
        let Votes { keys, held, indices, messages, signatures } = votes;
        let fits = keys.len() == held.keys().len()
            && indices.len() == signatures.len()
            && indices.is_sorted_by(|a, b| a < b)
            && indices.last().is_some_and(|i| *i < keys.len())
            && pin.slots(indices.len()) <= 1 << pin.n;
        // The keys at the set indices must be those that the held list holds, compared by their tr.
        let other = |i: &usize| Shake256::new(&[&keys[*i]]).bytes() != held.keys()[*i].tr;
        if !fits || indices.par_iter().any(other) {
            return Err(Refused::Unsupported.into());
        }
        let (signers, mu) = statement::signers_for(pin, held, indices, messages)?;
        let whole = || {
            let bytes: Vec<_> = indices.iter().map(|i| &keys[*i]).collect();
            Ok((self.slot.witness(pin.n, &bytes, &mu, signatures)?, vec![]))
        };
        #[cfg(feature = "gf128")]
        let built = whole();
        #[cfg(not(feature = "gf128"))]
        let built = match pin.form {
            Form::Whole => whole(),
            Form::Half => primes::half_planes(pin, &signers, &mu, signatures),
        };
        let (mut c1, mut w1) = built.map_err(Error::Signature)?;
        tamper(Stage::Built(&mut c1, &mut w1));
        // The statement takes the keys and messages of `claimed`, but the digest keeps the keys of `votes`.
        let (held, messages) = (claimed.held, claimed.messages);
        let mut digested = primes::digest(pin, &signers, &mut c1);
        tamper(Stage::Digested(&mut c1, &mut digested.ct));
        let bitmap = bitmap(keys.len(), indices);
        let hashed = Hashed::new(&Pool, pin, held, indices, messages, &w1, &digested.ct)?;
        let st = Statement::new(pin, held, &bitmap, indices, &w1, &digested.ct, &hashed);
        let proof = self.prove(&st, counter, c1, &digested, tamper);
        Ok(object::join(&bitmap, &w1, &digested.ct, &proof))
    }
}
