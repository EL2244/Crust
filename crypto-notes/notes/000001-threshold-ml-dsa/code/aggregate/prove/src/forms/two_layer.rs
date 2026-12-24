//! The prover of two-layer aggregates, and the search for a form's stack and layout.

use crate::forms::common::*;
use crate::forms::messages;
use crate::forms::messages::Words;
use crate::forms::systems::OUTER_CODE;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::field::E;
use crate::outer::fold::Begun;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::params::Params;
use crate::outer::system;
use crate::outer::system::Claim;
use crate::outer::system::List;
use crate::outer::system::Proof;
use crate::outer::system::SystemProve;
use crate::outer::table_fold::Bits;
pub use circuits::forms::two_layer::*;
pub use circuits::forms::two_layer::{Class, ParamSet};

/// The least stack that holds the circuit over k inner proofs of a class, whose fold runs over that stack,
/// and the circuit's layout on it.
pub fn search(class: Class, k: usize) -> Result<(Stack, Layout), String> {
    let fit = |base: &_| fit_proofs(record(class, k, base), INNER_LOOP, k, FIRST_FOLDS);
    search_stack(InnerSystem::registered(class.ln), accumulator(class.ln), fit)
}

/// The message tables of these inner proofs, as the fold adds them to the stack (aggregate-proof-system.md,
/// section 8).
pub(crate) fn message_table<'a>(inner: &InnerSystem, tables: &'a [&'a [Words]]) -> Bits<'a, LANES> {
    Bits {
        code: messages::CODE,
        rows: messages::rows(inner),
        lists: tables,
        list_bits: messages::PROOF_BITS,
        entry_bits: inner.p.log_keys,
    }
}

/// A system of the form with what its prover keeps. Its one field is private, since record's contract rests
/// on the system's circuits staying as they were placed.
pub struct TwoLayerProver {
    def: TwoLayer,
}
impl core::ops::Deref for TwoLayerProver {
    /// The system that the prover serves.
    type Target = TwoLayer;
    fn deref(&self) -> &TwoLayer {
        &self.def
    }
}
impl TwoLayerProver {
    /// The system at these parameters, ready to prove. The builder checks the term list against the matrices.
    pub fn build(form: Form, st: Stack, r: Params, list: List) -> Result<Self, String> {
        let def = TwoLayer::new(form, st, r, list)?;
        def.sys.prepare()?;
        Ok(Self { def })
    }
    /// The same system with the other parameter set added.
    pub fn with_set(mut self, param_set: ParamSet, r: Params) -> Result<Self, String> {
        self.def.add_set(param_set, r)?;
        Ok(self)
    }
    /// The outer proof over exactly k inner proofs, with the words of each slot of each inner proof, for the
    /// header with this id.
    pub fn prove(
        &self,
        param_set: ParamSet,
        w: &Witness,
        tables: &[&[Words]],
        id: &Id,
        retry: u64,
    ) -> Result<Proof, &'static str> {
        let (form, kind, key) = self.at(param_set).ok_or("the system does not hold this parameter set")?;
        if tables.len() != form.k || tables.iter().any(|t| t.len() > 1 << form.class.ln) {
            return Err("the messages do not fit the inner proofs");
        }
        let table = message_table(&self.base.sys, tables);
        let mut holds = true;
        let fold = |x: &[Claim<E>], mut b: Begun| {
            holds = self.sys.fold_plan().prove_with(x, b.fixed, Some(&table), &mut b.tr).is_some();
            b.tr.out
        };
        // SAFETY: record's contract holds. The system's circuits are as TwoLayer::new placed them: the field
        // that holds the system is private, and only the other parameter set, which changes no circuit, is
        // added after build. The closure runs this circuit's own code, which records only what its recording
        // from a blank witness recorded, through the context's methods, moves no piece in or out of a
        // par_each, and nests no record.
        let t = unsafe {
            self.sys.record(OUTER_CODE, |c, _| circuit(c, form.class, form.k, &self.base, key, w, fold))
        }?;
        if !holds {
            return Err("a folded claim is false");
        }
        system::prove_keyed(&self.sys, kind, OUTER_CODE, &t, id, retry)
    }
    /// The words of the accumulator that an aggregate carries.
    pub(crate) fn acc_of(&self, pf: &Proof) -> Vec<u64> {
        carried(&self.sys.st, accumulator(self.form.class.ln), &pf.stmt)
    }
}
