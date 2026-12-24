//! A system: a stack of tables, its term list, its kinds and its key (aggregate-proof-system.md, section 6),
//! with the checks that are made when it is built.
use std::sync::Arc;

use super::context::Circuit;
use super::context::Csr;
use crate::outer::field::*;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;

use super::fold;
use super::hash::dom;
use super::hash::hash;
use super::layout::Stack;
use super::ledger::Ledger;
use super::rows;
use super::terms;
mod format;
pub use format::*;
mod check;
pub use check::*;
mod ledger;
pub use ledger::*;

/// What a table number holds.
#[derive(Clone)]
pub enum Type {
    /// A circuit, with the index of the kind that proves it.
    Circuit(Arc<Circuit>, usize),
    /// A fixed table, to which only claims refer.
    Data(Arc<Circuit>),
    /// Nothing: no witness exists.
    Unsat,
}

/// A system. Its parts are checked once, when it is built, and the provers trust them from then on. So they can
/// be read and not written, but for `prep`, which is set once.
///
/// ~~~
#[doc = concat!("use ", env!("CARGO_CRATE_NAME"), "::outer::system::System;")]
/// fn read(s: &mut System) -> u64 {
///     s.key[0]
/// }
/// ~~~
///
/// ~~~compile_fail,E0596
#[doc = concat!("use ", env!("CARGO_CRATE_NAME"), "::outer::system::System;")]
/// fn write(s: &mut System) -> &mut u64 {
///     &mut s.key[0]
/// }
/// ~~~
pub struct System {
    parts: Parts,
    /// The matrices of each table.
    circs: Vec<Arc<Circuit>>,
    pieces: Vec<u64>,
    id: Arc<()>,
}
/// The parts of a system that all may read.
pub struct Parts {
    /// The stack.
    pub st: Stack,
    /// The kinds of proof.
    pub kinds: Vec<Kind>,
    /// What each table number holds.
    pub types: Vec<Type>,
    /// The term list.
    pub terms: terms::Terms,
    /// The key.
    pub key: Digest,
    /// What the provers keep for this system. Nothing in this crate reads it.
    pub prep: std::sync::OnceLock<Box<dyn Prep>>,
}
impl core::ops::Deref for System {
    type Target = Parts;
    fn deref(&self) -> &Parts {
        &self.parts
    }
}
/// A value that [`Parts::prep`] can hold.
pub trait Prep: core::any::Any + Send + Sync + std::panic::UnwindSafe + std::panic::RefUnwindSafe {
    /// The value, to be read as its own type.
    fn as_any(&self) -> &dyn core::any::Any;
}
impl<T: core::any::Any + Send + Sync + std::panic::UnwindSafe + std::panic::RefUnwindSafe> Prep for T {
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
}
/// The most kinds of a system.
pub const MAX_KINDS: usize = 256;
fn stack_in_bounds(st: &Stack) -> bool {
    (6..=29).contains(&st.mu) && (6..=30).contains(&st.m) && st.lty <= 16
}
/// What is refused before a key or an unused table is built.
fn in_bounds(st: &Stack, kinds: &[Kind], types: usize) -> Result<(), String> {
    if kinds.iter().any(|k| !k.params.lay.valid()) {
        return Err("a kind's layout is not valid".into());
    }
    let mut ones: Vec<usize> = kinds.iter().map(|k| k.params.lay.one()).collect();
    ones.sort_unstable();
    ones.dedup();
    if !stack_in_bounds(st)
        || kinds.is_empty()
        || kinds.len() > MAX_KINDS
        || types > 1 << st.lty
        || ones.len() > 32
    {
        return Err(concat!(
            "the stack is outside its bounds (6 <= MU <= 29, 6 <= M <= 30, lty <= 16), or ",
            "the system ",
            "lists no kind, more than MAX_KINDS kinds, more types than codes, or kinds whose statement word 0 lies ",
            "at more than 32 addresses"
        )
        .into());
    }
    Ok(())
}
/// Gives the term list of a stack. It is not trusted: [`System::check`] compares it with the matrices.
pub type List<'a> = &'a dyn Fn(&Stack, &[&Circuit]) -> terms::Terms;

impl System {
    /// An allocation that names this value and no other, so that what the provers keep cannot serve another
    /// system.
    pub fn id(&self) -> &Arc<()> {
        &self.id
    }
    /// The matrices of each table.
    pub fn circs(&self) -> &[Arc<Circuit>] {
        &self.circs
    }
    /// Builds a system under the label `word`. It refuses one that fails [`System::check`] or whose round
    /// errors miss the target.
    pub fn new_keyed(
        st: Stack,
        kinds: Vec<Kind>,
        types: Vec<Type>,
        word: u64,
        list: List,
    ) -> Result<Self, String> {
        in_bounds(&st, &kinds, types.len())?;
        let s = Self::build(st, kinds, types, word, list);
        s.check()?;
        s.check_ledgers_by(ledger_runs)?;
        Ok(s)
    }
    /// The same for a system whose children, folds and accumulators lie on the system `low`.
    pub fn new_keyed_over(
        st: Stack,
        kinds: Vec<Kind>,
        types: Vec<Type>,
        word: u64,
        list: List,
        lower: &System,
    ) -> Result<Self, String> {
        in_bounds(&st, &kinds, types.len())?;
        let s = Self::build(st, kinds, types, word, list);
        s.check_over(lower)?;
        s.check_ledgers_on(ledger_runs, &lower.st)?;
        Ok(s)
    }
    fn build(st: Stack, kinds: Vec<Kind>, mut types: Vec<Type>, word: u64, list: List) -> Self {
        assert!(!kinds.is_empty() && types.len() <= 1 << st.lty, "at most one type a code");
        types.resize(1 << st.lty, Type::Unsat);
        let none = Arc::new(unsat(&kinds));
        let circs: Vec<Arc<Circuit>> = types
            .iter()
            .map(|t| match t {
                Type::Circuit(c, _) | Type::Data(c) => c.clone(),
                Type::Unsat => none.clone(),
            })
            .collect();
        let refs: Vec<&Circuit> = circs.iter().map(|c| &**c).collect();
        let terms = list(&st, &refs);
        let pieces = Self::pieces_of(&circs);
        let key = Self::key_of(&st, &kinds, &types, &circs, word, &pieces);
        let parts = Parts { st, kinds, types, terms, key, prep: Default::default() };
        Self { parts, circs, pieces, id: Arc::new(()) }
    }
    /// The key that these matrices have under other kinds and another label.
    pub fn key_under(&self, kinds: &[Kind], word: u64) -> Digest {
        Self::key_of(&self.st, kinds, &self.types, &self.circs, word, &self.pieces)
    }
    /// The key of section 6. It names the matrices, not the term list that describes them.
    fn key_of(
        st: &Stack,
        kinds: &[Kind],
        types: &[Type],
        circs: &[Arc<Circuit>],
        word: u64,
        pieces: &[u64],
    ) -> Digest {
        assert!(st.m <= 30 && st.mu <= 29);
        let mut w = vec![word];
        w.extend([ED as u64, HW as u64, st.mu as u64, st.m as u64, st.lty as u64, kinds.len() as u64]);
        for k in kinds {
            let x = k.words();
            w.push(x.len() as u64);
            w.extend(x)
        }
        for (t, c) in types.iter().zip(circs) {
            w.push(match t {
                Type::Unsat => 0,
                Type::Data(_) => 1,
                Type::Circuit(_, k) => 2 + *k as u64,
            });
            w.extend(c.lay.words());
        }
        w.extend(pieces);
        hash(&w, dom::KEY, 0)
    }
    fn pieces_of(circs: &[Arc<Circuit>]) -> Vec<u64> {
        use rayon::prelude::*;
        let per: Vec<Vec<u64>> = circs
            .par_iter()
            .map(|c| {
                let m = matrix_words(&terms::entries(c));
                core::iter::once(m.len() as u64)
                    .chain(
                        m.par_chunks(1 << 16)
                            .flat_map_iter(|piece| hash(piece, dom::KEY, 0))
                            .collect::<Vec<u64>>(),
                    )
                    .collect()
            })
            .collect();
        per.concat()
    }
    /// The conditions on a system:
    /// - The stack is in bounds, and each kind is valid and fits it.
    /// - A circuit has its kind's layout, and each word of its statement is in some row.
    /// - A circuit with children has an accumulator and folds. No circuit folds twice.
    /// - A child is verified in a listed kind, and each table number that it may take holds a circuit of that
    ///   kind or nothing.
    /// - The term list expands to the matrices, and agrees with their extension at a point that the key
    ///   fixes.
    ///
    /// The builders of the forms compare the number of claims of each fold.
    pub fn check(&self) -> Result<(), String> {
        self.check_over(self)
    }
    /// As `check`, with accumulators, folds and children read on `low`.
    fn check_over(&self, low: &System) -> Result<(), String> {
        let st = &self.st;
        in_bounds(st, &self.kinds, self.types.len())?;
        for (j, k) in self.kinds.iter().enumerate() {
            if k.ix as usize != j {
                return Err(format!("kind {j} carries the index {} (Kind::at)", k.ix));
            }
            if !k.valid() || k.params.lay.mu > st.mu || k.params.lay.m() > st.m {
                return Err(format!("kind {j} is not valid in this stack"));
            }
            if k.fmt.acc_vars != 0 && k.fmt.acc_vars != low.st.vars() {
                return Err(format!("kind {j}: the accumulator is not a point of the stack"));
            }
        }
        let none = unsat(&self.kinds);
        let none_ents = terms::entries(&none);
        for (ty, (t, c)) in self.types.iter().zip(&self.circs).enumerate() {
            if c.lay.mu > st.mu || c.lay.m() > st.m {
                return Err(format!("type {ty} is larger than the stack"));
            }
            if matches!(t, Type::Unsat) && (c.lay != none.lay || terms::entries(c) != none_ents) {
                return Err(format!("type {ty}: an unused code is not 1 = 0 in every kind"));
            }
            let Type::Circuit(_, k) = t else { continue };
            let k = self.kinds.get(*k).ok_or("no such kind")?;
            if !k.valid() || c.lay != k.params.lay {
                return Err(format!("type {ty} does not have its kind's layout"));
            }
            if !c.children.is_empty() && k.fmt.acc_vars == 0 {
                return Err(format!("type {ty} has children and no accumulator"));
            }
            if !c.folds.is_empty() && k.fmt.acc_vars != low.st.vars() {
                return Err(format!("type {ty} folds and its kind has no accumulator of the stack"));
            }
            if let Some(f) = c.fold_notes.iter().find(|f| f.st != low.st) {
                return Err(format!("type {ty} folds points of another stack ({:?})", f.st));
            }
            if c.fold_notes.iter().any(|f| !f.held) {
                return Err(format!(
                    "type {ty} folds a claim that holds no constant at a coordinate without a round"
                ));
            }
            // Read from the summed entries, so that an entry that cancels does not count as a row.
            let mut seen = vec![false; k.fmt.len()];
            let base = c.lay.stmt(0);
            for (_, _, y, _) in terms::entries(c) {
                if let Some(s) = (y as usize).checked_sub(base).and_then(|i| seen.get_mut(i)) {
                    *s = true
                }
            }
            if let Some(i) = seen.iter().position(|&s| !s) {
                return Err(format!("type {ty}: statement word {i} is in no row"));
            }
            for child in &c.children {
                if child.free > low.st.lty || child.code >> low.st.lty != 0 {
                    return Err(format!("type {ty}: a child code is outside the stack"));
                }
                if child.st != low.st {
                    return Err(format!("type {ty} verifies a child on another stack ({:?})", child.st));
                }
                let kk =
                    low.kinds.get(child.ix).filter(|x| x.words() == child.kind).ok_or(format!(
                        "type {ty} verifies a child in a kind that the system does not list"
                    ))?;
                if kk.fmt.acc_vars != low.st.vars() {
                    return Err(format!(
                        "type {ty} verifies a child in a kind without an accumulator of the stack"
                    ));
                }
                let lo = child.code >> child.free << child.free;
                for code in lo..lo + (1 << child.free) {
                    match &low.types[code] {
                        Type::Unsat => {}
                        Type::Data(_) => {
                            return Err(format!("type {ty} accepts the data type {code} as a child"));
                        }
                        Type::Circuit(_, j) => {
                            if *j != child.ix {
                                return Err(format!("type {ty}: child code {code} is of another kind"));
                            }
                        }
                    }
                }
            }
            if c.checks != c.children.len() {
                return Err(format!(
                    "type {ty} checks {} proofs and names {} children",
                    c.checks,
                    c.children.len()
                ));
            }
            if !c.children.is_empty() && c.folds.is_empty() {
                return Err(format!("type {ty} verifies children and folds none of their claims"));
            }
            if c.folds.len() > 1 {
                return Err(format!("type {ty} folds {} times (one fold a circuit)", c.folds.len()));
            }
        }
        let plain: Vec<&Circuit> = self.circs.iter().map(|c| &**c).collect();
        if self.terms.st != *st {
            return Err("the term list is of another stack".into());
        }
        self.terms.check_r_refs(&plain)?;
        if !self.table_value(&vec![E::ZERO; st.vars()]).is_zero() {
            return Err("(0, 0) is not a true claim".into());
        }
        let mut rng = CheckRng::new(self.key[0] ^ self.key[1].rotate_left(17));
        let p = rng.es(st.vars());
        if self.table_value(&p) != terms::eval_direct_refs(st, &plain, &p) {
            return Err("the closed form differs from the matrices' extension".into());
        }
        Ok(())
    }
    /// Refuses a kind whose round errors, by this ledger and with its largest fold, miss the target.
    pub fn check_ledgers_by(&self, ledger: fn(&Kind) -> Ledger) -> Result<(), String> {
        self.check_ledgers_on(ledger, &self.st)
    }
    fn check_ledgers_on(&self, ledger: fn(&Kind) -> Ledger, folds: &Stack) -> Result<(), String> {
        for (i, k) in self.kinds.iter().enumerate() {
            let j = self
                .types
                .iter()
                .zip(&self.circs)
                .filter(|(t, _)| matches!(t, Type::Circuit(_, x) if *x == i))
                .flat_map(|(_, c)| c.folds.iter().copied())
                .max();
            let mut l = ledger(k);
            let own = l.lines.len();
            if let Some(j) = j {
                fold::ledger(&mut l, folds, j)
            }
            // The fold runs under the inner hash, so it meets the inner target in every format.
            let fold_meets = l.lines[own..].iter().all(|x| x.1 >= super::ledger::INNER_TARGET);
            if !l.meets() || !fold_meets {
                return Err(format!(
                    "kind {i} (folds of at most {} claims): least ledger line {:.4} bits, below the target",
                    j.unwrap_or(0),
                    l.min()
                ));
            }
        }
        Ok(())
    }
    /// `Tab` at a point, by its definition.
    pub fn table_value(&self, p: &[E]) -> E {
        self.terms.eval(p)
    }
    /// The terms of some tables alone.
    pub fn terms_of(&self, tys: &[usize]) -> terms::Terms {
        terms::Terms {
            terms: self.terms.terms.iter().filter(|t| tys.contains(&(t.ty as usize))).cloned().collect(),
            ..self.terms.clone()
        }
    }
}

/// The matrix words of a table, from its entries (section 6).
pub fn matrix_words(ents: &[(u8, u32, u32, E)]) -> Vec<u64> {
    let mut w = Vec::with_capacity(ents.len() + ents.len() / 4);
    for &(sel, x, y, e) in ents {
        let kind = if e == E::ONE {
            0
        } else if e.is_k() {
            1
        } else {
            (1..ED).find(|&i| e == E::basis(i)).map_or(2, |i| 2 + i as u64)
        };
        w.push(sel as u64 | (x as u64) << 2 | kind << 32 | (y as u64) << 35);
        if kind == 1 {
            w.push(e.0[0])
        } else if kind == 2 {
            w.extend(e.0)
        }
    }
    w
}

/// An unused table: the row `1 = 0` at statement word 0 of every kind.
pub fn unsat(kinds: &[Kind]) -> Circuit {
    let mut ones: Vec<u32> = kinds.iter().map(|k| k.params.lay.one() as u32).collect();
    ones.sort_unstable();
    ones.dedup();
    assert!(ones.len() <= 32, "rows below 32 lie in every kind");
    let mut mats: [Csr<u32>; 4] = Default::default();
    for y in ones {
        mats[3].push(&[(y, E::ONE)])
    }
    let lay = kinds.iter().map(|k| k.params.lay).max_by_key(|l| l.top()).unwrap();
    Circuit::bare(lay, mats)
}

#[cfg(test)]
mod tests;
