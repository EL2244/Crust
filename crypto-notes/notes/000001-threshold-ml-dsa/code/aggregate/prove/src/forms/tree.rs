//! The provers of the tree's systems, and the searches for their stacks and layouts.

use crate::forms::common::Id;
use crate::forms::common::InnerWitness;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::systems::CODE_BITS;
use crate::forms::systems::DATA_CODE;
use crate::forms::systems::OUTER_CODE;
use crate::forms::tree::rules::MIDDLE_MASK;
use crate::forms::tree::rules::WRAP_LEVEL;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Native;
use crate::outer::field::E;
use crate::outer::fold::Begun;
use crate::outer::hash::Salt;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::params::Level;
use crate::outer::params::Params;
use crate::outer::params::ProofFormat;
use crate::outer::place;
use crate::outer::place::Goal;
use crate::outer::place::Memo;
use crate::outer::system;
use crate::outer::system::Claim;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::List;
use crate::outer::system::Proof;
use crate::outer::system::SystemProve;
use crate::outer::system::verify_inner_format;
pub use circuits::forms::tree::*;

/// A placement whose cut keeps whole columns after the first level's folds.
fn goal(folds: usize) -> Goal {
    Goal { k0: Some(folds), ..Default::default() }
}
/// The least stack and shape that hold the wrap and the join under these levels. The join verifies children
/// of that shape, and both fold on that stack, so the search runs to a fixed point. It starts from the wrap's
/// own layout, and widens the region of ANDs if the join needs more.
pub fn search_middle(class: Class, levels: &[Level]) -> Result<(Stack, Params), String> {
    let inner = InnerSystem::registered(class.ln).for_version(VERSION);
    let (mu, m) = StackedInner::dims(&inner);
    let mut base = StackedInner { sys: inner, st: Stack { mu, m, lty: CODE_BITS }, ty0: DATA_CODE };
    let (g, mut wider) = (goal(levels.first().ok_or("no level")?.k), 0);
    for _ in 0..12 {
        let fit = place::place_fit(record_wrap(class, &base), &g).lay;
        let lay = Layout { na: fit.na + wider, ..fit };
        let st = Stack { mu: base.st.mu.max(lay.mu), m: base.st.m.max(lay.m()), lty: CODE_BITS };
        if st != base.st {
            base.st = st;
            continue;
        }
        let params = Params { lay, levels: levels.to_vec(), format: ProofFormat::Inner };
        if !params.valid() {
            return Err(format!("the levels are not valid at {lay:?}"));
        }
        let kind = Kind { params, fmt: class.middle_format(&st), ix: 0 };
        let fits = |s| place::place_with(s, &g, Some(lay), &mut Memo::default()).is_some();
        if fits(record_join(class, &st, &kind)) && fits(record_wrap(class, &base)) {
            return Ok((st, kind.params));
        }
        wider += 1
    }
    Err("no fixed point in 12 rounds".into())
}
/// The layout of an outer circuit over k children, with the stack of its system, which holds that circuit
/// alone.
pub fn search_outer(lower: &Middle, k: usize) -> (Stack, Layout) {
    let shape = record_outer(lower.class, &lower.sys.st, lower.m(), k);
    let lay = place::place_fit(shape, &goal(6)).lay;
    (Stack { mu: lay.mu, m: lay.m(), lty: 1 }, lay)
}

/// The middle system with what its prover keeps. Its one field is private, since record's contract rests on
/// the system's circuits staying as they were placed.
pub struct MiddleProver {
    def: Middle,
}
impl core::ops::Deref for MiddleProver {
    /// The system that the prover serves.
    type Target = Middle;
    fn deref(&self) -> &Middle {
        &self.def
    }
}
impl MiddleProver {
    /// The middle system at these parameters, ready to prove. The builder checks the term list against the
    /// matrices.
    pub fn build(class: Class, st: Stack, m: Params, list: List) -> Result<Self, String> {
        let def = Middle::new(class, st, m, list)?;
        def.sys.prepare()?;
        Ok(Self { def })
    }
    /// The wrap of an inner proof that was made under this salt.
    pub fn wrap(&self, salt: &Salt, inner: &InnerWitness, retry: u64) -> Result<Proof, &'static str> {
        // SAFETY: record's contract holds. The system's circuits are as Middle::new placed them: the field
        // that holds the system is private, and nothing changes it after build. The closure runs this
        // circuit's own code, which records only what its recording from a blank witness recorded, through
        // the context's methods, moves no piece in or out of a par_each, and nests no record.
        let t = unsafe {
            self.sys.record(WRAP_CODE, |c, acc| {
                wrap(c, self.class, &self.base, &self.sys.key, salt, inner, |x: &[Claim<E>], pr| acc(x, pr))
            })
        }?;
        system::prove_salted(&self.sys, self.m(), WRAP_CODE, &t, salt, retry)
    }
    /// The join of two middle proofs. With swap set, the second child's tuples change places.
    pub fn join(&self, kids: [&Proof; 2], swap: bool, retry: u64) -> Result<Proof, &'static str> {
        // SAFETY: as in wrap.
        let t = unsafe {
            self.sys.record(JOIN_CODE, |c, acc| {
                join(&self.sys.st, self.m(), c, self.class, kids, swap, |x: &[Claim<E>], pr| acc(x, pr))
            })
        }?;
        system::prove_salted(&self.sys, self.m(), JOIN_CODE, &t, &salt_in(&kids[0].stmt), retry)
    }
    /// The check of a middle proof outside a circuit, under the salt that its statement holds: its
    /// level, the table that the level names, its key and padding, its proof in the inner format, and its fresh and accumulated claims on
    /// the middle system's tables.
    pub fn check(&self, pf: &Proof) -> Result<(), &'static str> {
        let (sys, k) = (&self.sys, self.m());
        if pf.stmt.len() != k.fmt.len() || pf.stmt[0] != 1 {
            return Err("statement");
        }
        let level = pf.stmt[Format::LEVEL];
        if level & MIDDLE_MASK != WRAP_LEVEL || pf.ty != code_at(level) {
            return Err("level and table");
        }
        if pf.stmt[Format::KEY..Format::ROOT] != sys.key[..] {
            return Err("system key");
        }
        if (0..k.fmt.len()).any(|i| k.fmt.is_pad(i) && pf.stmt[i] != 0) {
            return Err("padding");
        }
        let mut c = Native::new();
        c.set_salt(salt_in(&pf.stmt).map(E::from_k));
        let (core, used) = verify_inner_format(&sys.st, k, &mut c, 0, pf.ty, pf);
        c.result()?;
        if used != pf.words.len() {
            return Err("length");
        }
        for (pt, v) in &core.fresh {
            if sys.table_value_fast(pt) != *v {
                return Err("a fresh claim is false");
            }
        }
        let n = sys.st.vars();
        let el = |j: usize| E(core::array::from_fn(|i| pf.stmt[Format::acc_word(j) + i]));
        let (point, value): (Vec<E>, E) = ((0..n).rev().map(el).collect(), el(n));
        if sys.table_value_fast(&point) != value {
            return Err("the accumulated claim is false");
        }
        Ok(())
    }
}

/// The table of a middle proof at a level: the wrap at the lowest level, and the join above it.
pub(crate) fn code_at(level: u64) -> usize {
    if level == WRAP_LEVEL { WRAP_CODE } else { JOIN_CODE }
}
/// The least depth that admits these children: the count of middle proofs on the longest path.
pub(crate) fn depth_of(kids: &[&Proof]) -> u8 {
    let level = |p: &&Proof| p.stmt.get(Format::LEVEL).copied().unwrap_or(0);
    let top = kids.iter().map(level).max().unwrap_or(0);
    (top.saturating_sub(WRAP_LEVEL) / 2 + 1).min(u8::MAX.into()) as u8
}

/// An outer system of the tree with what its prover keeps. Its one field is private, since record's contract
/// rests on the system's circuits staying as they were placed.
pub struct TreeProver {
    def: TreeOuter,
}
impl core::ops::Deref for TreeProver {
    /// The system that the prover serves.
    type Target = TreeOuter;
    fn deref(&self) -> &TreeOuter {
        &self.def
    }
}
impl TreeProver {
    /// The outer system at these parameters, ready to prove.
    pub fn build(form: Form, lower: &Middle, st: Stack, r: Params, list: List) -> Result<Self, String> {
        let def = TreeOuter::new(form, lower, st, r, list)?;
        def.sys.prepare()?;
        Ok(Self { def })
    }
    /// The same system with the other parameter set added.
    pub fn with_set(mut self, param_set: ParamSet, r: Params) -> Result<Self, String> {
        self.def.add_set(param_set, r)?;
        Ok(self)
    }
    /// The outer proof over exactly k children at this depth, for the header with this id.
    pub fn prove(
        &self,
        lower: &MiddleProver,
        param_set: ParamSet,
        depth: u8,
        kids: &[&Proof],
        id: &Id,
        retry: u64,
    ) -> Result<Proof, &'static str> {
        let (form, kind, key) = self.at(param_set).ok_or("the system does not hold this parameter set")?;
        let mut placed = self.sys.circs()[OUTER_CODE].children.iter();
        // The recording must have the shape that TreeOuter::new placed, which the class, the middle shape and
        // k fix.
        let same = placed.all(|x| x.st == lower.sys.st && x.kind == lower.m().words());
        if form.class != lower.class || kids.len() != form.k || !same {
            return Err("the children or the middle system do not fit the outer system");
        }
        let mut holds = true;
        let fold = |x: &[Claim<E>], mut b: Begun| {
            holds = lower.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr).is_some();
            b.tr.out
        };
        // SAFETY: as in MiddleProver::wrap, for the circuit that TreeOuter::new placed. The test above gives
        // the recording that circuit's class, stack, middle shape and count of children.
        let t = unsafe {
            self.sys.record(OUTER_CODE, |c, _| {
                circuit(&lower.sys.st, lower.m(), c, form.class, key, depth, kids, fold)
            })
        }?;
        if !holds {
            return Err("a folded claim is false");
        }
        system::prove_keyed(&self.sys, kind, OUTER_CODE, &t, id, retry)
    }
}
