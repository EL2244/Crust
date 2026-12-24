//! The prover's side of the Boolean setup, which runs the Boolean half and the opening of a proof. The
//! trusted items live in `circuits::boolean::setup` and are re-exported here, so paths into this module reach
//! both. The rounds and the opening follow specs/aggregate-inner-proof.md, sections 8 and 9.
pub use circuits::boolean::setup::*;

use crate::boolean::circuit::*;
use crate::boolean::commit::*;
use crate::boolean::field::E;
use crate::boolean::opening;
use crate::boolean::rounds::*;
use crate::boolean::rounds::{self};
use crate::boolean::transcript::*;

use crate::boolean::commit::Salted;
use crate::boolean::opening::ParamsProve;
use crate::boolean::tail::Tail;
/// A proof in progress over a `Setup`, from the commitment of group 0 to the opening.
pub struct ProverSession<'a> {
    setup: &'a Setup,
    /// The tail of the witness given to `start_on`, which every step of this proof uses.
    tail: Tail,
    /// The prover's transcript.
    pub tr: Prover,
    /// The committed oracle of group 0.
    oracle: ProverOracle,
    /// The slot sample drawn after the commitment, with its values, which the rounds take as a claim.
    bind: (SlotSample, Vec<E>),
    /// The links that the rounds carry as claims on the committed words.
    pub links: Vec<ProverLink>,
    /// With `Some(s)`, the linear check ends with the closing rounds over a selector of `s` slots.
    pub closing: Option<usize>,
}
impl<'a> ProverSession<'a> {
    /// Absorbs the setup and the statement, writes the salt, commits group 0 and proves its sample.
    ///
    /// Panics if the witness has another shape than the setup.
    pub fn start_on(
        setup: &'a Setup,
        w: &Witness,
        statement: &[u64],
        salt: [u64; SALT],
        mut tr: Prover,
    ) -> ProverSession<'a> {
        assert!(w.n == setup.n && w.log_words == setup.prep.circuit.log_words());
        // Where the public words differ by slot, the statement names them and none is absorbed.
        let public = if w.by_slot.positions().is_empty() { setup.prep.public_words() } else { Vec::new() };
        setup.observe_with(&public, statement, &mut tr);
        tr.write_words(&salt);
        let tail = Tail::of(w, &setup.prep.circuit.used);
        let oracle = commit_tail(
            &setup.cols(w),
            Salted(setup.params.groups[0].shape(0), tr.salt(), None),
            tail.code_tail(),
        );
        tr.write_com(&setup.params.commitment(&oracle, setup.params.groups[0].queries));
        let bind = prove_sample(&setup.prep, w, &tail, &mut tr);
        ProverSession { setup, tail, tr, oracle, bind, links: vec![], closing: None }
    }
    /// Runs the rounds, then opens group 0 with the `extra` groups, and returns the proof words.
    ///
    /// Panics unless `extra` holds every group but group 0 and the witness has the setup's shape.
    pub fn finish_with(mut self, w: &Witness, extra: Vec<opening::GroupData>) -> Vec<u64> {
        let s = self.setup;
        assert_eq!(extra.len() + 1, s.params.groups.len());
        assert!(
            w.n == s.n && w.log_words == s.prep.circuit.log_words(),
            "finish got a witness of another shape than its setup's"
        );
        let f = rounds::prove_with_tail(
            &s.prep,
            w,
            &self.tail,
            Some(self.bind),
            self.links,
            Options { skip_pow: 0, log_row: s.cfg.log_row },
            self.closing,
            &mut self.tr,
        );
        drop(f.table);
        let claims = s.claims(&f.claim);
        let (t, table) = (&self.tail, Some((0, f.col_table)));
        let main = opening::GroupData {
            oracles: vec![&self.oracle],
            cols: vec![s.cols(w)],
            claims: &claims,
            tables: vec![table],
        };
        let refold =
            |eq: &[E]| crate::boolean::refold::fold_witness(&s.prep.circuit, w, t, s.cfg.log_row, eq);
        let fast: Option<opening::Fold> =
            if s.cfg.log_row > s.prep.circuit.tl { None } else { Some(&refold) };
        opening::open_with_tail(
            &s.params,
            [main].into_iter().chain(extra).collect(),
            fast,
            t.pad().map(|_| (w.n, t.tail())),
            &mut self.tr,
        );
        self.tr.proof
    }
}
/// The prover's methods on the trusted type `Setup`.
pub trait SetupProve {
    /// Returns the witness's columns for the first oracle of group 0, one slice a column.
    fn cols<'a>(&self, w: &'a Witness) -> Vec<&'a [u64]>;
}
/// The most column variables that a group of a caller's `Setup` may have.
pub(crate) const KAPPA_MAX: usize = 32;
impl SetupProve for Setup {
    fn cols<'a>(&self, w: &'a Witness) -> Vec<&'a [u64]> {
        let m = self.n + self.cfg.log_row;
        self.params.groups[0].oracles[0].iter().map(|c| &w.data[c << m..(c + 1) << m]).collect()
    }
}
