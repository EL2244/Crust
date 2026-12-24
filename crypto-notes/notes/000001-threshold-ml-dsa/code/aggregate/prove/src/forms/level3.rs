//! The prover of the form near category 3, and the search for its stack and layout.

use crate::forms::common::*;
use crate::forms::systems::OUTER_CODE;
use crate::outer::field::E;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::params::Params;
use crate::outer::place;
use crate::outer::place::Goal;
use crate::outer::system;
use crate::outer::system::Claim;
use crate::outer::system::Kind;
use crate::outer::system::Proof;
use crate::outer::system::SystemProve;
use crate::outer::terms::extracted;
pub use circuits::forms::level3::*;

/// The least stack that holds the circuit of a form, whose fold runs over that stack, and the circuit's
/// layout on it. If lu is given, a bank has 2^lu instances. It panics if no layout fits.
pub fn search(form: Form, lu: Option<usize>) -> Result<(Stack, Layout), String> {
    let g = Goal { k0: Some(6), ..Default::default() };
    let g = match lu {
        Some(l) => Goal { lu: (l, l), ..g },
        None => g,
    };
    search_stack(form.base(), ACCUMULATOR, |base| {
        Some(place::place_fit(record(&format(&base.st, form.ln), base), &g).lay)
    })
}

/// A system of the form with what its prover keeps. Its one field is private, since record's contract rests
/// on the system's circuits staying as they were placed.
pub struct Level3Prover {
    def: Level3,
}
impl core::ops::Deref for Level3Prover {
    /// The system that the prover serves.
    type Target = Level3;
    fn deref(&self) -> &Level3 {
        &self.def
    }
}
impl Level3Prover {
    /// The system of a form at these parameters, ready to prove.
    pub fn build(form: Form, st: Stack, r: Params) -> Result<Self, String> {
        Self::build_with(form, st, r, &extracted)
    }
    /// build, with the term list from list, which the builder checks against the matrices.
    pub(crate) fn build_with(
        form: Form,
        st: Stack,
        r: Params,
        list: crate::outer::system::List,
    ) -> Result<Self, String> {
        let def = Level3::new(form, st, r, list)?;
        def.sys.prepare()?;
        Ok(Self { def })
    }
    /// The same system with the other parameter set added. It changes no circuit, stack or placement.
    pub fn with_set(mut self, param_set: ParamSet, r: Params) -> Result<Self, String> {
        self.def.add_set(param_set, r)?;
        Ok(self)
    }
    /// The system's one kind.
    pub fn k(&self) -> &Kind {
        &self.def.sys.kinds[0]
    }
    /// The outer proof under the levels and key of a parameter set. id stands first in the proof's first
    /// message.
    pub fn prove(
        &self,
        param_set: ParamSet,
        w: &Witness,
        id: &Id,
        retry: u64,
    ) -> Result<Proof, &'static str> {
        let (_, kind, key) = self.at(param_set).ok_or("the system does not hold this parameter set")?;
        // SAFETY: record's contract holds. The system's circuits are as Level3::new placed them: the field
        // that holds the system is private, and only the other parameter set, which changes no circuit, is
        // added after build. The closure runs this circuit's own code, which records only what its recording
        // from a blank witness recorded, through the context's methods, moves no piece in or out of a
        // par_each, and nests no record.
        let t = unsafe {
            self.sys.record(OUTER_CODE, |c, acc| {
                circuit(&self.sys.st, c, &self.k().fmt, &self.base, key, w, |x: &[Claim<E>], pr| acc(x, pr))
            })
        }?;
        system::prove_keyed(&self.sys, kind, OUTER_CODE, &t, id, retry)
    }
    /// The shown digest words, as the statement holds them.
    pub(crate) fn shown_of<'a>(&self, pf: &'a Proof) -> &'a [u64] {
        &pf.stmt[pf.stmt.len() - SHOWN..]
    }
    /// The words of the accumulator that an aggregate carries.
    pub(crate) fn acc_of(&self, pf: &Proof) -> Vec<u64> {
        carried(&self.sys.st, ACCUMULATOR, &pf.stmt)
    }
}
