import Refine.Yedoma.Proof.Code.Reads
import Refine.SeedEngine.Proof.Run.Join
import Refine.SeedEngine.Proof.After.Base
/-! # Four calls, read off the code alone -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof seed_engine
open seed_engine.program (Plan)

/-- start refuses a request that it does not admit or that names other parties, whatever its length. -/
theorem start_admits {k s q held} {P : Plan} (F : Either k) (c : P.covered = false) {a} (e : run.Run.start k s q held P = ok (.Ok a)) :
    Admits q k s ∧ P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders := by
  by_contra n
  suffices h : run.Run.start k s q held P ⦃ o => o = .Err .Order ⦄ by rw [e] at h; simp at h
  unfold run.Run.start run.Run.begin
  simp only [rule.OWN_SALT]
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  rw [hb, if_neg nofun]
  step with admits_on q k s ⟨F.fit.valid, F.fit.me⟩ as ⟨o, ho⟩
  rw [ho, orOrder]
  by_cases c0 : Admits q k s
  swap
  · simp [c0, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
  simp only [c0, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, serves_terms c F]
  by_cases c2 : P.parties.preparers = q.preparers
  · have c3 : P.parties.outsiders ≠ q.outsiders := fun c3 => n ⟨c0, c2, c3⟩
    simp only [c2, c3, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, ite_self, spec_ok]
  · simp only [c2, if_false, bind_tc_ok, Bool.false_eq_true, ite_self, spec_ok]

/-- stop returns on all states that are not firm. -/
theorem stop_returns (r : run.Run) (f : r.firm = none) : run.Run.stop r ⦃ _ => True ⦄ := by
  unfold run.Run.stop
  step with helps_holds.1 as ⟨a, ha⟩
  step with helps_holds.1 as ⟨b, hb⟩
  step with helps_holds.1 as ⟨c, hc⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with wipe_spec as ⟨d, hd⟩
  step with wipe_spec as ⟨e, he⟩
  simp [run.firm.Run.stop_firm, f]
/-- grow refuses if one of the two plans is that of a batch. -/
theorem grow_refuses [Ext] (r : run.Run) (k : keys.Keys) (P : Plan) (f : r.firm = none) (h : r.plan.run = false ∨ P.run = false) :
    run.after.Run.grow r k P ⦃ o _ => o = .Err .Order ⦄ := by
  have fin : run.Run.ends r (.Err .Order : core.result.Result Unit Abort) ⦃ o _ => o = .Err .Order ⦄ := by
    simp only [run.Run.ends, core.result.Result.is_err, bind_tc_ok, if_true]
    step with stop_returns r f
  have fits : ∃ b, run.Run.fits r k = ok b := by
    obtain ⟨b, e, -⟩ := spec_imp_exists (Tags.prints_spec k r.print)
    simp only [run.Run.fits, e, array_eq, termsEq_eq, bind_tc_ok]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨b, eb⟩ := fits
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (After.extending_holds P r.plan r.done)
  have no : c = false := Bool.eq_false_iff.2 fun t => by
    have := (hc.1 t).runs
    rcases h with h | h <;> simp_all
  unfold run.after.Run.grow
  simp only [f, core.option.Option.is_some, Option.isSome_none, stageEq_eq, eb, ec, no, bind_tc_ok, Bool.false_eq_true, if_false, ite_self]
  exact fin
theorem waits_spec (r : run.Run) : run.Run.waits_for_verdict r ⦃ b => b = decide (r.stage = .Verdict) ⦄ := by
  simp [run.Run.waits_for_verdict, stageEq_eq]

end Refine.Yedoma.Joined
