//! The provers of a system's circuits in the three formats, and what they keep between proofs.
pub use circuits::outer::system::*;

use std::sync::Arc;

use crate::outer::field::*;

use super::context::Native;

use super::transcript::Prover;

use super::hash::NO_SALT;
use super::hash::Salt;
use super::hash::TAG_BOUND;

use super::fold;
use super::keccak_layers;
use super::layout::Stack;
use super::linear_check;
use super::opening;
use super::rows;

use crate::outer::context::WitRecord;

use super::context::Trace;
use super::context::Wit;

use super::table_eval::Eval;

use super::trace::States;

use super::table_weight::Pairs;
use super::table_weight::TableWeight;

use crate::outer::pool::Buf;

use crate::outer::simd::E8;

/// The cell's value, made outside the cell. A worker that waits inside `make` takes other jobs, and one of
/// them could wait for the cell that its own thread fills. So racing callers each make the value, and the
/// first fills the cell.
pub(crate) fn built<T>(cell: &std::sync::OnceLock<T>, make: impl FnOnce() -> T) -> &T {
    if let Some(v) = cell.get() {
        return v;
    }
    let v = make();
    cell.get_or_init(|| v)
}

/// What the provers keep for one system. It rests on the system's fields as they were when it was built.
pub struct Caches {
    sys: Arc<()>,
    weights: Vec<std::sync::OnceLock<TableWeight>>,
    pairs: std::sync::OnceLock<Pairs>,
    fplan: std::sync::OnceLock<super::table_fold::FoldPlan>,
    plan: Eval,
    /// Plans for each table and for the largest block that starts at it, at `2^fixed` plus the fixed top bits of the
    /// table number.
    own: Vec<std::sync::OnceLock<Eval>>,
}

impl Caches {
    pub(crate) fn new(sys: &System) -> Result<Caches, String> {
        let c = Caches {
            sys: sys.id().clone(),
            weights: sys.circs().iter().map(|_| Default::default()).collect(),
            pairs: Default::default(),
            fplan: Default::default(),
            plan: Eval::new(&sys.terms),
            own: (0..2 << sys.st.lty).map(|_| Default::default()).collect(),
        };
        #[cfg(test)]
        let c = match crate::LIE.get() {
            crate::Lie::Plan => Caches { plan: Eval::new(&sys.terms_of(&[0])), ..c },
            _ => c,
        };
        check_plans(sys, &c)?;
        Ok(c)
    }
    /// `Tab` at a point, by the fast evaluator.
    pub fn table_value(&self, sys: &System, p: &[E]) -> E {
        assert!(
            Arc::ptr_eq(&self.sys, sys.id()),
            "Caches::table_value: these caches were built for another system (System::id differs)"
        );
        let lty = sys.st.lty;
        let bits = &p[sys.st.vars() - lty..];
        let mut free = lty - bits.iter().rev().take_while(|&&b| b == E::ZERO || b == E::ONE).count();
        // A point off the tables takes the largest block that starts where its own block does. So each plan in use
        // is one that check_plans built and compared, whoever chose the point.
        while free > 0 && free < lty && bits[free] == E::ZERO {
            free += 1
        }
        if free == lty {
            return self.plan.eval(p);
        }
        let fixed = lty - free;
        let code: usize = (free..lty).map(|i| ((bits[i] == E::ONE) as usize) << (i - free)).sum();
        let block = || Eval::new(&sys.terms_of(&(code << free..(code + 1) << free).collect::<Vec<_>>()));
        built(&self.own[(1 << fixed) + code], block).eval(p)
    }
}

/// For each table a point on it, and a point on the largest block of tables that starts there.
fn test_points(st: &Stack, types: usize, seed: u64) -> Vec<(Vec<E>, Vec<E>)> {
    let (mut rng, at) = (CheckRng::new(seed), st.vars() - st.lty);
    let pair = |ty: usize| {
        let mut p = rng.es(st.vars());
        (0..st.lty).for_each(|i| p[at + i] = E::from_k((ty >> i & 1) as u64));
        let mut q = p.clone();
        (0..st.lty.min(ty.trailing_zeros() as usize)).for_each(|i| q[at + i] = rng.e());
        (p, q)
    };
    (0..types).map(pair).collect()
}

/// Compares the fast evaluator with the definition, at points that the key fixes.
pub(crate) fn check_plans(sys: &System, c: &Caches) -> Result<(), String> {
    if !Arc::ptr_eq(&c.sys, sys.id()) {
        return Err("check_plans: the caches were built for another system (System::id differs)".into());
    }
    let pts = test_points(&sys.st, sys.types.len(), sys.key[0] ^ sys.key[1].rotate_left(17) ^ 0x706c_616e);
    use rayon::prelude::*;
    let compare = |(ty, (p, q)): (usize, &(Vec<E>, Vec<E>))| {
        let (vp, vq) = (sys.table_value(p), sys.table_value(q));
        if vp != c.table_value(sys, p) || vp != c.plan.eval(p) {
            Err(format!("the plan of type {ty} differs from the closed form"))
        } else if vq != c.table_value(sys, q) || vq != c.plan.eval(q) {
            Err(format!("the plan of the block at {ty} differs from the closed form"))
        } else {
            Ok(())
        }
    };
    let r: Vec<Result<(), String>> = pts.par_iter().enumerate().map(compare).collect();
    r.into_iter().collect::<Result<(), String>>()
}

/// The provers' side of a system.
pub trait SystemProve {
    /// Builds all that proving reads and checks the fast evaluator, so that the first proof has no set-up.
    fn prepare(&self) -> Result<(), String>;
    /// What the provers keep, built at first use.
    fn caches(&self) -> &Caches;
    /// `Tab` at a point, by the fast evaluator.
    fn table_value_fast(&self, p: &[E]) -> E;
    /// The plan of the fold's prover.
    fn fold_plan(&self) -> &super::table_fold::FoldPlan;
    /// The terms, expanded.
    fn pairs(&self) -> &Pairs;
    /// Runs the circuit of table `ty` on values. `run` gets the context and the prover of its fold. It fails
    /// if a check fails or a folded claim is false.
    ///
    /// # Safety
    /// `run` must keep the duties of [`WitRecord::new`].
    unsafe fn record(
        &self,
        ty: usize,
        run: impl FnOnce(&mut Wit, &mut dyn FnMut(&[Claim<E>], fold::Begun) -> Vec<u64>),
    ) -> Result<Trace, &'static str>;
}

impl SystemProve for System {
    fn prepare(&self) -> Result<(), String> {
        if self.prep.get().is_none() {
            let c = Caches::new(self)?;
            let _ = self.prep.set(Box::new(c) as Box<dyn Prep>);
        }
        let b: &dyn Prep = &**self.prep.get().expect("set above");
        match b.as_any().downcast_ref::<Caches>() {
            Some(c) if Arc::ptr_eq(&c.sys, self.id()) => {}
            Some(_) => {
                return Err("System::prep holds caches built for another system (System::id differs)".into());
            }
            None => return Err("System::prep holds a value other than the provers' caches".into()),
        }
        let c = self.caches();
        let _ = (self.pairs(), self.fold_plan());
        for (ty, t) in self.types.iter().enumerate() {
            if let Type::Circuit(ci, _) = t {
                let _ = built(&c.weights[ty], || TableWeight::new(self.pairs(), ty, ci.lay));
            }
        }
        Ok(())
    }
    fn caches(&self) -> &Caches {
        // The box is a Prep too, so go to the value inside it.
        let b: &dyn Prep = &**built(&self.prep, || {
            Box::new(Caches::new(self).unwrap_or_else(|e| panic!("{e}"))) as Box<dyn Prep>
        });
        let c = b.as_any().downcast_ref::<Caches>().expect("the provers' caches");
        assert!(
            Arc::ptr_eq(&c.sys, self.id()),
            "the provers' caches in System::prep were built for another system (System::id differs)"
        );
        c
    }
    fn table_value_fast(&self, p: &[E]) -> E {
        self.caches().table_value(self, p)
    }
    fn fold_plan(&self) -> &super::table_fold::FoldPlan {
        built(&self.caches().fplan, || super::table_fold::FoldPlan::new(&self.terms))
    }
    fn pairs(&self) -> &Pairs {
        built(&self.caches().pairs, || Pairs::from_terms(&self.terms))
    }
    unsafe fn record(
        &self,
        ty: usize,
        run: impl FnOnce(&mut Wit, &mut dyn FnMut(&[Claim<E>], fold::Begun) -> Vec<u64>),
    ) -> Result<Trace, &'static str> {
        // SAFETY: the circuit is as the system placed it, and the other duties are the caller's.
        let mut c = unsafe { Wit::new(&self.circs()[ty]) };
        let mut holds = true;
        run(&mut c, &mut |cl, mut b| {
            holds &= self.fold_plan().prove_fixed(cl, b.fixed, &mut b.tr).is_some();
            b.tr.out
        });
        c.result()?;
        if holds { Ok(c.finish()) } else { Err("a folded claim is false") }
    }
}

/// A proof in the inner format under a salt. `counter` is the word that the prover may change to try again.
pub fn prove_salted(
    sys: &System,
    k: &Kind,
    ty: usize,
    t: &Trace,
    salt: &Salt,
    counter: u64,
) -> Result<Proof, &'static str> {
    if k.params.last() {
        return Err("a keyed format takes no salt");
    }
    prove_in(sys, k, ty, t, None, salt, counter)
}

/// A proof under the outer hash, for the statement's `id`.
pub fn prove_keyed(
    sys: &System,
    k: &Kind,
    ty: usize,
    t: &Trace,
    id: &[u64; 8],
    counter: u64,
) -> Result<Proof, &'static str> {
    prove_in(sys, k, ty, t, Some(id), &NO_SALT, counter)
}

fn prove_in(
    sys: &System,
    k: &Kind,
    ty: usize,
    t: &Trace,
    id: Option<&[u64; 8]>,
    salt: &Salt,
    counter: u64,
) -> Result<Proof, &'static str> {
    if let Some(e) = t.err {
        return Err(e);
    }
    let p = &k.params;
    if p.keyed_class().is_some() != id.is_some() {
        return Err("a keyed format, and no other, takes an id");
    }
    if !(matches!(sys.types[ty], Type::Circuit(..)) && t.occ == sys.circs()[ty].plan.occupancy()) {
        return Err("the trace is not of this type's circuit");
    }
    assert!(t.lay == p.lay && sys.circs()[ty].lay == p.lay, "the kind has the type's layout");
    let lay = p.lay;
    let w: &[u64] = &t.w;
    let stmt: Vec<u64> = (0..k.fmt.len()).map(|i| w[lay.phys(lay.stmt(i))]).collect();
    let type_word = ty as u64 ^ kind_word(k);
    if let (Some(_), Some(id)) = (p.outer_class(), id) {
        let first = [&id[..], &[type_word], &stmt[Format::LEVEL..]].concat();
        let words = prove_outer(sys, k, ty, t, &first, counter)?;
        return Ok(Proof { ty, stmt, words });
    }
    if stmt[Format::LEVEL] >= TAG_BOUND {
        return Err("level");
    }
    let mut tr = Prover::salted(stmt[Format::LEVEL], salt);
    if let (Some(class), Some(id)) = (p.level3_class(), id) {
        tr = Prover::keyed(class, true, &[&id[..], &[type_word], &stmt[Format::LEVEL..]].concat())
    } else {
        tr.absorb(&[type_word]);
        tr.absorb(&stmt[Format::LEVEL..])
    }
    tr.send(&[counter]);
    let com = opening::commit(p, w, &mut tr);
    if p.last() {
        return prove_level3(sys, k, ty, t, stmt, tr, com);
    }
    let form = keccak_layers::prove(&lay, w, &States::new(&lay, w), &mut tr);
    let (rs, aux) = linear_check::prove(&lay, w, &form, &mut tr);
    let rc = rows::prove_trace(t, &mut tr);
    let tau = tr.power_point(rows::stmt_chals(&lay));
    let m = tr.chals(2);
    let mut om = Buf::<E8>::pooled(1 << (lay.mu - 3));
    let map = linear_check::phi(&rs);
    let (blocks, gram) = rayon::join(
        || {
            let tw = type_weight(sys, ty);
            tw.add(sys.pairs(), &rc.rx, &rc.rs, m[0], &tau, m[1], &mut om);
            tw.blocks().to_vec()
        },
        || linear_check::gram(&rs, &aux, &map, p.levels[0].k),
    );
    let folded = |r: &[E], out: &mut [E8]| linear_check::folded_weights(&rs, &map, r, out, true);
    opening::open_lazy(
        p,
        com,
        w,
        opening::Weight { sparse: &om, blocks: &blocks, gram, folded: &folded },
        &mut tr,
        |tr, pt, om0| {
            let mut c = Native::new();
            let known = linear_check::weight_at(&mut c, &rs, pt)
                + m[1] * rows::stmt_weight_at(&lay, &mut c, &tau, pt);
            tr.send_e(&[(om0 + known) * m[0].inv()]);
        },
    );
    Ok(Proof { ty, stmt, words: tr.out })
}

use super::prove_outer::prove as prove_outer;

/// The layout as the build over the 192-bit field names it.
pub(crate) fn small_layout(l: &super::layout::Layout) -> gf192::outer::layout::Layout {
    gf192::outer::layout::Layout { mu: l.mu, lu: l.lu, nb: l.nb, na: l.na, mi: l.mi, sl: l.sl, cut: l.cut }
}

/// The steps after the first root near category 3 (two-layer-variants.md, section 2).
fn prove_level3(
    sys: &System,
    k: &Kind,
    ty: usize,
    t: &Trace,
    stmt: Vec<u64>,
    mut tr: Prover,
    com: opening::Committed,
) -> Result<Proof, &'static str> {
    use super::switch_level3;
    use rayon::prelude::*;
    let (p, lay, w) = (&k.params, k.params.lay, &t.w[..]);
    let sample = switch_level3::sample(w, &mut tr);
    let l2 = small_layout(&lay);
    let mut t2 = gf192::outer::transcript::Prover::from_parts(tr.into_parts());
    let (rho, ..) = gf192::outer::keccak_layers::front::prove_slices(
        &l2,
        w,
        &gf192::outer::trace::States::new(&l2, w),
        &mut t2,
    );
    if t2.failed {
        return Err("a search for a nonce reached its end; try another counter word");
    }
    let mut tr = Prover::from_parts(t2.into_parts());
    let delta = tr.chals(switch_level3::ND);
    let rc = rows::prove_trace(t, &mut tr);
    let tau = tr.power_point(rows::stmt_chals(&lay));
    let m = tr.chals(2);
    let m3 = tr.chal();
    let mut om = Buf::<E8>::pooled(1 << (lay.mu - 3));
    om.par_chunks_mut(1 << 12).for_each(|c| c.fill(E8::zero()));
    type_weight(sys, ty).add(sys.pairs(), &rc.rx, &rc.rs, m[0], &tau, m[1], &mut om);
    switch_level3::weights(&rho, &delta, &mut om);
    sample.add_weight(m3, &mut om);
    opening::open(p, com, w, &mut om[..], &mut tr, |tr, pt, om0| {
        let mut c = Native::new();
        let known = switch_level3::weight_at(&rho, &delta, pt)
            + m[1] * rows::stmt_weight_at(&lay, &mut c, &tau, pt)
            + m3 * eq_eval(&sample.zs, pt);
        tr.send_e(&[(om0 + known) * m[0].inv()]);
    });
    if tr.failed {
        return Err("a search for a nonce reached its end; try another counter word");
    }
    Ok(Proof { ty, stmt, words: tr.out })
}

/// The prepared weight of the circuit of table `ty`.
pub(crate) fn type_weight(sys: &System, ty: usize) -> &TableWeight {
    built(&sys.caches().weights[ty], || TableWeight::new(sys.pairs(), ty, sys.circs()[ty].lay))
}

#[cfg(test)]
mod tests {
    use super::super::context::{Circuit, Ctx, Shape};
    use super::super::hash::{In, cleared, dom, hash_in, hash_salted};
    use super::super::layout::COL_MID;
    use super::super::params::{Params, ProofFormat, levels};
    use super::super::place::{Goal, place_fit};
    use super::*;

    const SALT: Salt = cleared([1, 2, 3, 4, 5, 64, 7]);
    const FORMAT: Format = Format { acc_vars: 0, payload: 0 };

    /// States that the prover knows 20 words with the statement's digest, whose first two have the AND in word 9.
    fn circuit<C: Ctx>(c: &mut C, words: &[u64], stmt: &[u64], lie: E) {
        let s: Vec<C::V> = (1..FORMAT.len()).map(|i| c.stmt_word(i, stmt[i])).collect();
        let salt = SALT.map(|x| c.ck(x));
        c.set_salt(salt);
        let m: Vec<In<C::V>> = words.iter().map(|&w| In::Free(w)).collect();
        let tag = c.ck(3);
        let (w, d) = hash_in(c, &m, dom::LEAF, &tag);
        d.iter().zip(&s[1..]).for_each(|(x, y)| c.assert_eq_k(x, y, "digest"));
        let and = c.and(&w[0], &w[1]);
        c.assert_eq_k(&and, &s[8], "and");
        let seven = c.ck(7);
        c.assert_eq_k(&s[0], &seven, "level");
        s[9..].iter().for_each(|x| c.assert_zero_k(x, "rest"));
        let square = c.hint_e(c.val(&w[2]).sq() + lie);
        c.assert_mul(&w[2], &w[2], &square, "square");
        let root = c.dot(&[square, w[3].clone()], &[w[4].clone(), w[5].clone()]);
        c.inv(&root);
    }

    fn accepts(sys: &System, pf: &Proof) -> bool {
        let mut c = Native::new();
        c.set_salt(SALT.map(E::from_k));
        let (out, used) = verify_inner_format(&sys.st, &sys.kinds[0], &mut c, 0, 0, pf);
        let holds = out.fresh.iter().all(|(p, v)| sys.table_value(p) == *v && sys.table_value_fast(p) == *v);
        c.result().is_ok() && used == pf.words.len() && holds
    }

    /// On a stack of 16 tables, set-up refuses a wrong plan wherever it keeps one, and a point on any block of tables
    /// takes a plan that set-up has compared.
    fn plans_are_compared(sys: &System) {
        let c = Caches::new(sys).unwrap();
        let kept = |c: &Caches| (0..32).filter(|&w| c.own[w].get().is_some()).collect::<Vec<_>>();
        let compared: Vec<usize> = (3..16).step_by(2).chain(16..32).collect();
        assert_eq!(kept(&c), compared);
        let (mut rng, at) = (CheckRng::new(9), sys.st.vars() - 4);
        for (free, code) in (0..5).flat_map(|free| (0..16 >> free).map(move |code| (free, code))) {
            let mut p = rng.es(sys.st.vars());
            (free..4).for_each(|i| p[at + i] = E::from_k(code >> (i - free) & 1));
            assert!(c.table_value(sys, &p) == sys.table_value(&p), "block {code} of {free} free bits")
        }
        assert_eq!(kept(&c), compared);
        for wrong in compared {
            let mut c = Caches::new(sys).unwrap();
            c.own[wrong] = Eval::new(&sys.terms_of(&[])).into();
            assert!(check_plans(sys, &c).is_err(), "{wrong}")
        }
        crate::LIE.set(crate::Lie::Plan);
        let lacking = Caches::new(sys);
        crate::LIE.set(crate::Lie::None);
        assert!(lacking.is_err())
    }

    /// Three iterations whose ranges of words are made to meet: the run stops before any piece starts.
    #[test]
    fn a_plan_whose_pieces_meet_is_refused() {
        fn three<C: Ctx>(c: &mut C) {
            c.par_each("three", 3, |c, _| (0..2).for_each(|_| drop(c.hint_k(1))));
        }
        let mut shape = Shape::new();
        three(&mut shape);
        let placed = place_fit(shape, &Goal { lu: (4, 4), sl: 6, k0: None });
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let run = |c: Circuit| {
            // SAFETY: the loop names no statement word and keeps its contexts.
            let run = || three(&mut unsafe { Wit::new(&Arc::new(c)) });
            let caught = pool.install(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)));
            caught.map_err(|e| *e.downcast::<String>().unwrap())
        };
        let mut bad = placed.clone();
        bad.plan.pos[3].words = bad.plan.pos[1].words + 1;
        assert_eq!(run(placed), Ok(()));
        assert!(run(bad).unwrap_err().contains("ordinals fall"))
    }

    #[test]
    fn a_small_system_proves_and_refuses() {
        let words: Vec<u64> =
            (1..21u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15u64.rotate_left(i as u32))).collect();
        let mut stmt = vec![0; FORMAT.len()];
        stmt[..2].copy_from_slice(&[1, 7]);
        stmt[2..9].copy_from_slice(&hash_salted(&words, dom::LEAF, 3, &SALT));
        stmt[9] = words[0] & words[1];
        let mut shape = Shape::new();
        circuit(&mut shape, &words, &stmt, E::ZERO);
        let placed = place_fit(shape, &Goal { lu: (4, 4), sl: 6, k0: None });
        let lay = placed.lay;
        let params = Params { lay, levels: levels("3 5 96 8 0, 3 7 72 8 0"), format: ProofFormat::Inner };
        let kind = Kind { params, fmt: FORMAT, ix: 0 };
        let st = Stack { mu: lay.mu, m: lay.m().max(6), lty: 1 };
        let types = vec![Type::Circuit(Arc::new(placed), 0)];
        let system = |st| {
            System::new_keyed(st, vec![kind.clone()], types.clone(), 1, &super::super::terms::extracted)
                .unwrap()
        };
        plans_are_compared(&system(Stack { lty: 4, ..st }));
        let sys = system(st);
        // SAFETY: the run is the code that recorded the circuit, and it has no parallel loop.
        let run = |w: &[u64]| unsafe { sys.record(0, |c, _| circuit(c, w, &stmt, E::ZERO)) };
        let pf = prove_salted(&sys, &sys.kinds[0], 0, &run(&words).unwrap(), &SALT, 0).unwrap();
        assert!(accepts(&sys, &pf) && pf.words.len() == proof_words(&sys.st, &sys.kinds[0]));
        for at in (0..pf.words.len()).step_by(pf.words.len() / 40) {
            let mut bad = pf.clone();
            bad.words[at] ^= 1;
            assert!(!accepts(&sys, &bad), "word {at}");
        }
        let mut bad = pf.clone();
        bad.stmt[9] ^= 1;
        assert!(!accepts(&sys, &bad));
        let mut other = words.clone();
        other[19] ^= 1;
        assert_eq!(run(&other).err(), Some("digest"));
        let refused = |t: Trace| !accepts(&sys, &prove_salted(&sys, &sys.kinds[0], 0, &t, &SALT, 0).unwrap());
        let plan = &sys.circs()[0].plan;
        for at in [plan.and[0] as usize, lay.at(plan.call[0] as usize, COL_MID)] {
            let mut trace = run(&words).unwrap();
            trace.w[at] ^= 1;
            assert!(refused(trace), "witness word {at}");
        }
        // SAFETY: as above.
        let mut c = unsafe { Wit::new(&sys.circs()[0]) };
        circuit(&mut c, &words, &stmt, E::ONE);
        let trace = c.finish();
        assert_eq!(trace.err, Some("square"));
        assert!(refused(Trace { err: None, ..trace }));
    }

    /// The first table's block is the whole stack, so that one point has no fixed coordinate.
    #[test]
    fn one_point_of_set_up_has_no_fixed_coordinate() {
        let st = Stack { mu: 3, m: 3, lty: 2 };
        let drawn = |p: &[E]| p[st.vars() - 2..].iter().filter(|&&b| b != E::ZERO && b != E::ONE).count();
        let counts = test_points(&st, 4, 1).iter().map(|(p, q)| (drawn(p), drawn(q))).collect::<Vec<_>>();
        assert_eq!(counts, [(0, 2), (0, 0), (0, 1), (0, 0)])
    }
}
