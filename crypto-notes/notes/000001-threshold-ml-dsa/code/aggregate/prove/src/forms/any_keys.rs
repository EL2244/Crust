//! The prover of the form for unregistered keys, and the search for its stack and layout.

use crate::forms::common::{Id, carried, fit_proofs, search_stack};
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
pub use circuits::forms::any_keys::*;

/// The least stack that holds the circuit over k inner proofs of 2^ln slots, whose fold runs over that stack,
/// and the circuit's layout on it.
pub fn search(ln: usize, k: usize) -> Result<(Stack, Layout), String> {
    search_stack(InnerSystem::any(ln), accumulator(ln), |base| {
        fit_proofs(record(k, base), INNER_LOOP, k, FIRST_FOLDS)
    })
}

/// A system of the form with what its prover keeps. Its one field is private, since record's contract rests
/// on the system's circuits staying as they were placed.
pub struct AnyKeysProver {
    def: AnyKeys,
}
impl core::ops::Deref for AnyKeysProver {
    /// The system that the prover serves.
    type Target = AnyKeys;
    fn deref(&self) -> &AnyKeys {
        &self.def
    }
}
impl AnyKeysProver {
    /// The system at these parameters, ready to prove. The builder checks the term list against the matrices.
    pub fn build(form: Form, st: Stack, r: Params, list: List) -> Result<Self, String> {
        let def = AnyKeys::new(form, st, r, list)?;
        def.sys.prepare()?;
        Ok(Self { def })
    }
    /// The same system with the other parameter set added.
    pub fn with_set(mut self, param_set: ParamSet, r: Params) -> Result<Self, String> {
        self.def.add_set(param_set, r)?;
        Ok(self)
    }
    /// The outer proof over exactly k inner proofs. id stands first in the proof's first message.
    pub fn prove(
        &self,
        param_set: ParamSet,
        w: &Witness,
        id: &Id,
        retry: u64,
    ) -> Result<Proof, &'static str> {
        let (form, kind, key) = self.at(param_set).ok_or("the system does not hold this parameter set")?;
        let mut holds = true;
        let fold = |x: &[Claim<E>], mut b: Begun| {
            holds = self.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr).is_some();
            b.tr.out
        };
        // SAFETY: record's contract holds. The system's circuits are as AnyKeys::new placed them: the field
        // that holds the system is private, and only the other parameter set, which changes no circuit, is
        // added after build. The closure runs this circuit's own code, which records only what its recording
        // from a blank witness recorded, through the context's methods, moves no piece in or out of a
        // par_each, and nests no record.
        let t = unsafe { self.sys.record(OUTER_CODE, |c, _| circuit(c, form.k, &self.base, key, w, fold)) }?;
        if !holds {
            return Err("a folded claim is false");
        }
        system::prove_keyed(&self.sys, kind, OUTER_CODE, &t, id, retry)
    }
    /// The words of the statement that an aggregate carries: the inner proofs' points, then the accumulator's
    /// free words.
    pub(crate) fn acc_of(&self, pf: &Proof) -> Vec<u64> {
        [
            points(&self.sys.st, self.form.k, &pf.stmt),
            carried(&self.sys.st, accumulator(self.form.ln), &pf.stmt),
        ]
        .concat()
    }
}
