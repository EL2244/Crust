//! Writes the proof of the whole and half forms with held keys at category 3.
//! It follows moraine-flat.md, section 5: the salt and the slot oracle's root, the sample `v1` of step 2,
//! the ring rounds and the link of steps 2 to 9, and the Boolean half of step 10.
//! The opening of section 6 then settles the claims that leave, as step 11 requires.
use super::Prover;
use super::Stage;
use super::link_to_primes;
use crate::SlotOracle;
use crate::opening;
use crate::primes::Digested;
use crate::writer;
use crate::writer::Writer;
use crate::writer::from_engine;
use engine::boolean::field::E;
use engine::boolean::field::eq_table;
use engine::boolean::transcript::Challenger;
use flat_verify::Form;
use flat_verify::claims::Sample;
use flat_verify::claims::half_claims;
use flat_verify::statement::Statement;
use rayon::prelude::*;

/// Draws the slot point `p1s` and the word point `p1w` of the half form and writes the sample `v1`.
///
/// The value weighs bit `b` of each word by `X^b`, as the half form's sample claim requires.
fn sample_planes(tr: &mut Writer, c1: &SlotOracle) -> Sample {
    let (n, w) = (c1.words.n, &c1.words);
    let (slot, word) = (tr.challenges(n), tr.challenges(w.log_words));
    let slots = eq_table(&slot);
    // Each chunk holds one word index across all 2^n slots, so it folds with the slot point's table.
    let column = |c: &[u64]| {
        let mut sum = engine::boolean::field::EAcc::default();
        for (x, weight) in c.iter().zip(&slots) {
            sum.add_prod_k(*weight, engine::boolean::field::K(*x))
        }
        sum.reduce()
    };
    let columns: Vec<E> = w.data.par_chunks(1 << n).map(column).collect();
    let value = engine::boolean::opening::dot(&columns, &eq_table(&word));
    tr.write(value);
    let down = |p: Vec<E>| p.into_iter().map(from_engine).collect();
    Sample { slot: down(slot), word: down(word), value: from_engine(value) }
}
impl Prover {
    /// Returns the words of the proof for the statement `st`, with `counter` as the salt's first word.
    ///
    /// The caller's `tamper` sees the slot oracle after its root is written and may change it.
    pub(super) fn prove(
        &self,
        st: &Statement,
        counter: u64,
        mut c1: SlotOracle,
        digested: &Digested,
        tamper: &dyn Fn(Stage),
    ) -> Vec<u64> {
        let pin = st.pin;
        let mut tr = writer::keyed(pin, &st.words());
        // The salt is four words. The prover's counter fills the first, so a new counter gives new draws.
        tr.write_words(&[counter, 0, 0, 0]);
        let committed = opening::commit(&mut tr, pin, st.slots(), &c1);
        tamper(Stage::Committed(&mut c1));
        let claims = match pin.form {
            Form::Whole => {
                let tail = self.slot.tail(&c1);
                let sample = self.slot.sample(&mut tr, &c1, &tail);
                let bits = link_to_primes(&mut tr, st, &c1, digested);
                // The Boolean half carries links 0 and 1 and the sample, and one claim leaves it.
                vec![self.slot.prove(&mut tr, &c1, &tail, st.mu, &bits, Some(sample)).0]
            }
            Form::Half => {
                let sample = sample_planes(&mut tr, &c1);
                // No Boolean half runs: the sample and then link 0 leave as two claims.
                half_claims(&link_to_primes(&mut tr, st, &c1, digested), &sample)
            }
        };
        opening::prove(&mut tr, pin, &committed, &claims);
        tr.proof
    }
}
