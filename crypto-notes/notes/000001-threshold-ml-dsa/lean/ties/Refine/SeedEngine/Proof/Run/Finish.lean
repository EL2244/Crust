import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngine.Proof.Parts
/-! # The test of the reply to Verdict -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

/-- The answer of finish. -/
def Finish.answer (x : Party) (reply : Bytes) : Except Abort Bytes :=
  if x.stage ≠ .Verdict then .error .Order else if reply.length ≠ x.kept.length then .error .Malformed else
    match negated (checkRings x.plan) reply with
    | none => .error .Malformed
    | some b => if b = x.kept then .ok x.g else .error .Test

theorem Finish.passes_spec (W : Words64) (h : Regular x.plan) (R : Runs r x) (reply : Slice U8) :
    run.Run.passes r reply ⦃ o => Matches (fun a b => bytes a.val = b) o (answer x (bytes reply.val)) ⦄ := by
  obtain ⟨eg, es, -, ek, -⟩ := R.view
  have lk : r.kept.val.length = x.kept.length := by rw [← ek, bytes_length]
  unfold run.Run.passes answer
  rw [stageNe_eq, bind_tc_ok, es]
  by_cases c : x.stage = .Verdict
  swap
  · simp [c, Matches]
  have ll := R.bounds.2.2.1 c
  simp only [c, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, bytes_length]
  by_cases d : reply.val.length = x.kept.length
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv, lk] using d), if_pos d]; simp [Matches]
  rw [if_neg (by simpa [UScalar.eq_equiv, lk] using d), if_neg (not_not.2 d)]
  step as ⟨v, hv⟩
  rw [R.fixed.1] at hv
  have l2 := h.rings_le
  step with Parts.negated_spec W v.deref reply (fun _ e => h.rings_whole (by simpa [hv] using e))
    (by rw [deref_val, hv, cap_eq]; omega) (by rw [deref_val, hv, d, ll]) as ⟨o, ho⟩
  rw [deref_val, hv] at ho
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨a, b, rfl, e, rfl⟩ <;> rw [e]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨t, ht⟩
    simp only [deref_val] at ht
    rw [← ek]
    split <;> rename_i g
    · rw [if_pos (congrArg bytes (ht.1 g))]; exact (spec_ok _).2 eg
    · rw [if_neg fun e => g (ht.2 (bytes_injective e))]; exact (spec_ok _).2 rfl

theorem Finish.erase_spec {P s y} (S : Stands P s y) (a b : Usize) (hb : b.val = P.nodes.val.length) :
    run.Run.finish_loop ⟨a, b⟩ s ⦃ s' => Stands P s' { y with points := fun w => if a.val ≤ w then .none else y.points w
                                                              values := fun w => if a.val ≤ w then .none else y.values w } ⦄ := by
  let cut (k : ℕ) (v : ℕ → Vec) (w : ℕ) : Vec := if a.val ≤ w ∧ w < k then .none else v w
  have up : ∀ k v, a.val ≤ k → cut (k + 1) v = update (cut k v) k .none := fun k v hk => funext fun w => by
    by_cases e : w = k
    · subst e; simp [cut, hk]
    · rw [update_of_ne e]; exact if_congr (by omega) rfl rfl
  unfold run.Run.finish_loop
  refine span_loop stepsSize _ (fun k s' => Stands P s' { y with points := cut k y.points, values := cut k y.values }) _ _ _ _ ?_ ?_ ?_
  · have : ∀ v, cut a.val v = v := fun v => funext fun w => if_neg (by omega)
    simpa only [this] using S
  · intro i it it' s' h1 h2 e T
    have := T.points.1
    have := T.values.1
    simp only [run.Run.finish_loop.body, e, bind_tc_ok]
    step as ⟨_, back, _, e1⟩
    step as ⟨_, back', _, e2⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [up _ _ h1, up _ _ h1, e1, e2]
    exact (T.set_point (isVec_none.2 rfl) (alloc.vec.Vec.set_val_eq ..)).set_value (isVec_none.2 rfl) (alloc.vec.Vec.set_val_eq ..)
  · intro it it' s' e T
    simp only [run.Run.finish_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨T.points.1, fun w hw => ?_⟩, ⟨T.values.1, fun w hw => ?_⟩, T.publics, T.handed, T.stars,
      fun w hw k l c => T.held w hw k l ((if_congr (by omega) rfl rfl).trans c)⟩
    · have := T.points.1
      convert T.points.2 w hw using 1
      exact if_congr (by omega) rfl rfl
    · have := T.values.1
      convert T.values.2 w hw using 1
      exact if_congr (by omega) rfl rfl

theorem finish_spec (W : Words64) (h : Regular x.plan) (R : Runs r x) (reply : Slice U8) : run.Run.finish r reply ⦃ o r' =>
    Matches (fun a b => bytes a.val = b) o (x.finish (bytes reply.val)).1 ∧ Runs r' (x.finish (bytes reply.val)).2 ⦄ := by
  unfold run.Run.finish
  rw [if_neg (by simp [R.seals.1])]
  step with Finish.passes_spec W h R reply as ⟨o, ho⟩
  step with Finish.erase_spec R.store r.plan.own_wires (alloc.vec.Vec.len r.plan.nodes) (by simp [R.fixed.1]) as ⟨s, hs⟩
  step with wipe_spec as ⟨v, hv⟩
  rw [R.fixed.1] at hs
  let erase (v : ℕ → Vec) (w : ℕ) : Vec := if x.plan.own_wires.val ≤ w then .none else v w
  have T : Runs { r with stage := .Passed, store := s, kept := v }
      { x with stage := .Passed, kept := [], mem.points := erase x.mem.points, mem.values := erase x.mem.values } :=
    ⟨R.fixed, ⟨R.view.1, rfl, R.view.2.2.1, by simp [hv], R.view.2.2.2.2⟩, hs, R.link, R.claims, R.coins, R.waiting, R.tables, R.panels,
      ⟨R.bounds.1, R.bounds.2.1, nofun, nofun⟩, R.unused, R.seals⟩
  refine ends_spec (a := (Finish.answer x (bytes reply.val), _)) ?_
  unfold Ends
  cases o <;> cases e : Finish.answer x (bytes reply.val) <;> rw [e] at ho
  exacts [ho.elim, ⟨ho, T⟩, ⟨ho, T.remains⟩, ho.elim]

end Refine.SeedEngine.Batch.Proof
