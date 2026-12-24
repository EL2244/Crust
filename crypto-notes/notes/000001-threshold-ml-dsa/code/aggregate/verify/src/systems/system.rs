//! A decoded system, and the steps of a check that read its tables.

use crate::Check;
use crate::E;
use crate::Error;
use crate::check;
use crate::inner_hash::hw;
use crate::layout;
use crate::layout::Stack;
use crate::outer::params::Params;
use crate::outer::steps::Claimed;
use crate::outer::steps::check_outer;
use crate::statement::Statement;
use crate::statement::parse_statement;
use crate::table::accumulator::Accumulator;
use crate::table::own::Own;
use crate::table::terms::Terms;
use alloc::sync::Arc;
use alloc::vec::Vec;

/// A system: parameters, term list and the evaluators made from it.
pub struct System<const D: usize> {
    /// The parameter sets that the key lists.
    pub(crate) params: Vec<Params>,
    /// The evaluator of the circuit's own matrices.
    pub(crate) own: Option<Arc<Own>>,
    pub(crate) stack: Stack,
    pub(crate) terms: Terms<D>,
    /// Plans for the whole table on vector instructions.
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    pub(crate) fast: Option<crate::fast::Plans<D>>,
    /// The evaluator of Tab at points with the accumulator's fixed coordinates.
    pub(crate) accumulator: Option<Arc<Accumulator>>,
}

impl System<4> {
    /// A system whose accumulator is a claim on its own stack.
    pub(crate) fn with_accumulator(
        kind_words: &[Vec<u64>],
        terms: Terms<4>,
        with: Option<&Self>,
        ln: u8,
    ) -> Result<Self, Error> {
        let mut s = Self::with_params(kind_words, terms, with, true)?;
        s.accumulator = Some(match Self::accumulator_of(with) {
            Some(accumulator) => accumulator,
            None => Arc::new(Accumulator::at(&s.terms, s.stack, crate::table::accumulator::columns(ln))?),
        });
        Ok(s)
    }
    fn accumulator_of(with: Option<&Self>) -> Option<Arc<Accumulator>> {
        match with {
            Some(Self { accumulator: Some(accumulator), .. }) => Some(Arc::clone(accumulator)),
            _ => None,
        }
    }
    fn own_of(with: Option<&Self>) -> Option<Arc<Own>> {
        match with {
            Some(Self { own: Some(own), .. }) => Some(Arc::clone(own)),
            _ => None,
        }
    }
    fn params_of(kind_words: &[Vec<u64>], stack: Stack) -> Result<Vec<Params>, Error> {
        let mut kinds = Vec::new();
        for i in 0..kind_words.len() {
            kinds.push(Params::from_words(&kind_words[i], stack)?)
        }
        Ok(kinds)
    }
    /// An outer system of the tree, whose accumulator is a claim on the middle system.
    pub(crate) fn with_own(
        kind_words: &[&[u64]],
        terms: Terms<4>,
        with: Option<&Self>,
    ) -> Result<Self, Error> {
        Self::with_params(&copied(kind_words), terms, with, false)
    }
    /// "regroup" says whether the copies of the inner verifier lie side by side in the circuit.
    fn with_params(
        kind_words: &[Vec<u64>],
        terms: Terms<4>,
        with: Option<&Self>,
        regroup: bool,
    ) -> Result<Self, Error> {
        let stack =
            Stack { mu_max: terms.mu_max as usize, m_max: terms.m_max as usize, lty: terms.lty as usize };
        Ok(Self {
            params: Self::params_of(kind_words, stack)?,
            own: Some(match Self::own_of(with) {
                Some(own) => own,
                None if regroup => Arc::new(Own::side_by_side(&terms)?),
                None => Arc::new(Own::new(&terms)?),
            }),
            accumulator: None,
            stack,
            terms,
            #[cfg(all(target_arch = "x86_64", feature = "vector"))]
            fast: None,
        })
    }
    /// The outer proof, then the accumulator on the sum of Tab and a table that the caller evaluates.
    pub(crate) fn check_with_accumulator(
        &self,
        kind: usize,
        claimed: &Claimed,
        proof: &[u64],
        held: impl FnOnce(&[E<4>]) -> Option<E<4>>,
    ) -> Result<(), Error> {
        let st = self.check_own(kind, claimed, proof)?;
        self.check_acc(&st, held)
    }
    /// The outer proof, then the accumulator on the table of the system below.
    pub(crate) fn check_over(
        &self,
        below: &Self,
        kind: usize,
        claimed: &Claimed,
        proof: &[u64],
    ) -> Result<(), Error> {
        let st = self.check_own(kind, claimed, proof)?;
        let (point, value) = st.acc.as_ref().ok_or(Error::Encoding)?;
        let found = below.table_value(point)?;
        check(found == *value, Check::Accumulator)
    }
    /// The outer proof. It gives the statement, whose accumulator is still to be tested.
    fn check_own<'a>(
        &self,
        kind: usize,
        claimed: &Claimed<'a>,
        proof: &[u64],
    ) -> Result<Statement<'a, 4>, Error> {
        let k = self.params.get(kind).ok_or(Error::Encoding)?;
        let st = parsed(claimed.stmt, k.acc_vars, k.payload, k.lay.sl)?;
        let own = self.own.as_ref().ok_or(Error::Encoding)?;
        check_outer(k, self.stack, claimed, proof, own)?;
        Ok(st)
    }
    /// Tab and the caller's table at the accumulator's point must sum to its value.
    pub(crate) fn check_acc(
        &self,
        st: &Statement<4>,
        held: impl FnOnce(&[E<4>]) -> Option<E<4>>,
    ) -> Result<(), Error> {
        let (Some(accumulator), Some((point, value))) = (&self.accumulator, &st.acc) else {
            return Err(Error::Encoding);
        };
        let found = accumulator.value(point)? + held(point).ok_or(Error::Encoding)?;
        check(found == *value, Check::Accumulator)
    }
}

fn copied(kind_words: &[&[u64]]) -> Vec<Vec<u64>> {
    kind_words.iter().map(|w| w.to_vec()).collect()
}

/// The statement, read in the system's format.
pub(crate) fn parsed<const D: usize>(
    stmt: &[u64],
    acc_vars: usize,
    payload: usize,
    sl: usize,
) -> Result<Statement<'_, D>, Error> {
    let st = parse_statement::<D>(stmt, hw::<D>(), (acc_vars > 0).then_some(acc_vars), sl)?;
    check(st.payload.len() == payload, Check::StatementLength)?;
    Ok(st)
}

impl<const D: usize> System<D> {
    /// A system with a term list and no parameters.
    pub(crate) fn table_alone(terms: Terms<D>) -> Self {
        let stack =
            Stack { mu_max: terms.mu_max as usize, m_max: terms.m_max as usize, lty: terms.lty as usize };
        #[cfg(all(target_arch = "x86_64", feature = "vector"))]
        let fast = crate::fast::available().then(|| crate::fast::Plans::new(&terms));
        Self {
            params: Vec::new(),
            own: None,
            stack,
            terms,
            #[cfg(all(target_arch = "x86_64", feature = "vector"))]
            fast,
            accumulator: None,
        }
    }
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    fn plans(&self) -> Option<&crate::fast::Plans<D>> {
        self.fast.as_ref()
    }
    #[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
    fn plans(&self) -> Option<&()> {
        None
    }
    /// Tests the plan of the whole table, and the plans of single tables by their weighted sum.
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    pub(crate) fn plans_test(&self, point: &[E<D>], value: E<D>) -> Option<()> {
        let Some(pl) = self.plans() else {
            return Some(());
        };
        if let Some(v) = pl.eval(point)
            && v != value
        {
            return None;
        }
        if !pl.has_by_type() || !crate::fast::available() {
            return Some(());
        }
        let lty = self.terms.lty as usize;
        let n = point.len();
        let t = &point[n - lty..];
        let mut q = point.to_vec();
        let mut sum = E::ZERO;
        for c in 0..1usize << lty {
            for (i, x) in q[n - lty..].iter_mut().enumerate() {
                *x = if c >> i & 1 == 1 { E::ONE } else { E::ZERO };
            }
            sum += crate::field::eq_at(t, c) * layout::value_planned(&self.terms, Some(pl), &q).ok()?;
        }
        (sum == value).then_some(())
    }
    #[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
    pub(crate) fn plans_test(&self, _: &[E<D>], _: E<D>) -> Option<()> {
        Some(())
    }
    /// Whether a check reads the term list through the two partial evaluators alone.
    pub(crate) fn read_by_parts(&self) -> bool {
        self.own.is_some() && self.accumulator.is_some()
    }
    /// Tab at a point.
    pub(crate) fn table_value(&self, p: &[E<D>]) -> Result<E<D>, Error> {
        layout::value_planned(&self.terms, self.plans(), p)
    }
}
