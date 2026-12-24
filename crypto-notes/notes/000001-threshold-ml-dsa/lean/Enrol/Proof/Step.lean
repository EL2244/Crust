import Enrol.Proof.Run
import Enrol.Statement.Lost

/-! One step of the recursion over a tree of runs: a run from any source whose move vanishes at the
run's lost parties. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

section Step

variable (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) (Y : Finset Q)
  (U : F[X])

omit [DecidableEq P] in
theorem mem_knownWith {j : P} {k : Q} :
    k ∈ knownWith com E Y j ↔ k ∈ com.members ∧ (k ∈ E.new ∨ k ∈ E.opened j ∨ k ∈ Y) :=
  mem_filter

omit [DecidableEq P] in
theorem knownWith_subset (j : P) : knownWith com E Y j ⊆ com.members := filter_subset _ _

theorem stepG_eval_zero (hU : ∀ j ∈ lostWith com dealers E Y, U.eval (A.x j) = 0) {j : P}
    (hj : j ∈ dealers) : (stepG A com dealers E Y U j).eval 0 = U.eval (A.x j) := by
  unfold stepG
  by_cases hl : j ∈ lostWith com dealers E Y
  · rw [if_neg (fun h => h.2 hl), hU j hl, eval_zero]
  · rw [if_pos ⟨hj, hl⟩, eval_mul, eval_C, vanisher_eval_zero, mul_one]

theorem degree_stepG (j : P) : (stepG A com dealers E Y U j).degree < com.T' := by
  unfold stepG
  split_ifs with h
  · have hk : (knownWith com E Y j).card < com.T' :=
      not_le.mp fun hc => h.2 (mem_union_right _ (mem_filter.2 ⟨h.1, hc⟩))
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have := (natDegree_C_mul_le (U.eval (A.x j)) _).trans
      (natDegree_vanisher_le (knownWith com E Y j) com.y)
    exact_mod_cast lt_of_le_of_lt this hk
  · rw [degree_zero]
    exact WithBot.bot_lt_coe _

theorem stepG_known {j : P} {k : Q} (hk : k ∈ com.members)
    (hkn : k ∈ E.new ∨ k ∈ E.opened j ∨ k ∈ Y) : (stepG A com dealers E Y U j).eval (com.y k) = 0 := by
  unfold stepG
  split_ifs with h
  · rw [eval_mul, vanisher_eval_root _ _ ((mem_knownWith com E Y).2 ⟨hk, hkn⟩) (com.y_ne k hk),
      mul_zero]
  · rw [eval_zero]

theorem stepG_old {j : P} (hj : j ∈ E.old) : stepG A com dealers E Y U j = 0 := by
  unfold stepG
  rw [if_neg (fun h => h.2 (mem_union_left _ hj))]

theorem degree_C_mul_stepG (w : F) (j : P) : (C w * stepG A com dealers E Y U j).degree < com.T' := by
  rw [← mem_degreeLT, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_stepG A com dealers E Y U j))

theorem step_view (hU : ∀ j ∈ lostWith com dealers E Y, U.eval (A.x j) = 0) (w : F) (f : F[X])
    (pad : Q → P → F) :
    runView A com dealers E (f + C w * U) (pad + stepShift A com dealers E Y U w)
      = runView A com dealers E f pad := by
  refine runView_shift A com dealers E f (C w * U) pad _
    (fun j hj => by rw [eval_mul, eval_C, hU j (mem_union_left _ hj), mul_zero]) ?_ ?_
  · intro k j hk
    unfold stepShift
    split_ifs with hm
    · rcases (show j ∈ E.old ∨ (k ∈ E.new ∨ k ∈ E.opened j) from hk) with hj | hk' | hk'
      · rw [stepG_old A com dealers E Y U hj, eval_zero, mul_zero]
      · rw [stepG_known A com dealers E Y U hm (Or.inl hk'), mul_zero]
      · rw [stepG_known A com dealers E Y U hm (Or.inr (Or.inl hk')), mul_zero]
    · rfl
  · intro j hj
    refine ⟨C w * stepG A com dealers E Y U j, degree_C_mul_stepG A com dealers E Y U w j, ?_,
      fun k hk => ?_⟩
    · rw [eval_mul, eval_C, eval_mul, eval_C, stepG_eval_zero A com dealers E Y U hU hj]
    · simp only [stepShift, if_pos hk, eval_mul, eval_C]

theorem step_newPoly (hU : ∀ j ∈ lostWith com dealers E Y, U.eval (A.x j) = 0) (w : F) (f : F[X])
    (pad : Q → P → F) (S : Finset P) (hS : S ⊆ dealers) :
    newPoly com A.x S (f + C w * U) (pad + stepShift A com dealers E Y U w)
      = newPoly com A.x S f pad + C w * stepOut A com dealers E Y U S := by
  simp only [newPoly, stepOut, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [deal_shift com A.x _ _ pad _ j (g := C w * stepG A com dealers E Y U j)
    (degree_C_mul_stepG A com dealers E Y U w j)
    (by rw [eval_mul, eval_C, eval_mul, eval_C, stepG_eval_zero A com dealers E Y U hU (hS hj)])
    (fun k hk => by simp only [stepShift, if_pos hk, eval_mul, eval_C])]
  ring

theorem degree_stepOut (S : Finset P) : (stepOut A com dealers E Y U S).degree < com.T' := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_stepG A com dealers E Y U j))

theorem stepOut_eval_zero (hUd : U.degree < A.T)
    (hU : ∀ j ∈ lostWith com dealers E Y, U.eval (A.x j) = 0) (S : Finset P) (hS : S ⊆ dealers)
    (hT : A.T ≤ S.card) : (stepOut A com dealers E Y U S).eval 0 = U.eval 0 := by
  simp only [stepOut, eval_finsetSum, eval_mul, eval_C]
  rw [sum_congr rfl fun j hj => by rw [stepG_eval_zero A com dealers E Y U hU (hS hj)]]
  exact sum_lag A.x_inj (lt_of_lt_of_le hUd (by exact_mod_cast hT))

theorem stepOut_known (S : Finset P) {k : Q} (hk : k ∈ com.members) (hkn : k ∈ E.new ∨ k ∈ Y) :
    (stepOut A com dealers E Y U S).eval (com.y k) = 0 := by
  have h : ∀ j, (stepG A com dealers E Y U j).eval (com.y k) = 0 := fun j =>
    stepG_known A com dealers E Y U hk (hkn.elim Or.inl (fun h => Or.inr (Or.inr h)))
  simp only [stepOut, eval_finsetSum, eval_mul, eval_C, h, mul_zero, sum_const_zero]

end Step

theorem lostStep_holds : LostStep := by
  intro F P Q _ _ _ A com dealers E Y U hUd hU w f pad
  exact ⟨step_view A com dealers E Y U hU w f pad, fun S hS hT =>
    ⟨step_newPoly A com dealers E Y U hU w f pad S hS, degree_stepOut A com dealers E Y U S,
      stepOut_eval_zero A com dealers E Y U hUd hU S hS hT,
      fun k hk hkn => stepOut_known A com dealers E Y U S hk hkn⟩⟩

theorem lostWith_empty (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) :
    lostWith com dealers E ∅ = lost com dealers E := by
  have h : ∀ j, knownWith com E ∅ j = known com E j := fun j =>
    filter_congr fun k _ => by simp
  simp only [lostWith, lost, h]

theorem chainHides_holds : ChainHides := by
  intro F P Q R _ _ _ _ _ _ _ _ A c1 D1 S E1 c2 D2 E2 hS hT h
  refine sameLaw_of_shift fun w => ?_
  set Y := (lost c2 D2 E2).map (Function.Embedding.subtype _) with hY
  set U := vanisher (lostWith c1 D1 E1 Y) A.x with hU
  have hUd : U.natDegree ≤ A.T - 1 := (natDegree_vanisher_le _ _).trans (by omega)
  have hUlt : U.degree < A.T := by
    have h1 := degree_lt_of_natDegree_le hUd
    have h2 : A.T - 1 + 1 = A.T := by have := A.one_le; omega
    rwa [h2] at h1
  have hU0 : ∀ j ∈ lostWith c1 D1 E1 Y, U.eval (A.x j) = 0 := fun j hj =>
    vanisher_eval_root _ _ hj (A.x_ne j)
  have s1 := lostStep_holds F P Q A c1 D1 E1 Y U hUlt hU0 w
  obtain ⟨-, hd, -, hz⟩ := (s1 0 0).2 S hS hT
  have s2 := lostStep_holds F _ R c1.asOld c2 D2 E2 ∅ (stepOut A c1 D1 E1 Y U S) hd
    (fun k hk => hz k k.2 (Or.inr (mem_map.2 ⟨k, by rwa [lostWith_empty] at hk, rfl⟩))) w
  refine ⟨Equiv.addRight ((higher (A.T - 1) (C w * U), stepShift A c1 D1 E1 Y U w),
    stepShift c1.asOld c2 D2 E2 ∅ (stepOut A c1 D1 E1 Y U S) w), fun s ω => ?_⟩
  have hf : A.first (s + w) (ω.1.1 + higher (A.T - 1) (C w * U)) = A.first s ω.1.1 + C w * U :=
    first_shift A s w ω.1.1 hUd (vanisher_eval_zero _ _)
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, view, hf]
  rw [(s1 _ _).1, ((s1 _ _).2 S hS hT).1, (s2 _ _).1]

end Enrol
