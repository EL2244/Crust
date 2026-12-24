import Rime.Mldsa87.Proof.ToolLookQuiet
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function Quantum.Deep.Walk
variable {n B C Y U A : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A]

theorem rot_quarter {J : Matrix n n ℂ} (hJ : Jᴴ = -J) (v : n → ℂ) (h : J *ᵥ (J *ᵥ (J *ᵥ v)) = -(J *ᵥ v)) :
    rot J (Real.pi / 2) *ᵥ v = v + J *ᵥ v + J *ᵥ (J *ᵥ v) := by
  have key := Rot.flow hJ (c := 0)
    (v := fun t => v + (Real.sin t : ℂ) • (J *ᵥ v) + ((1 - Real.cos t : ℝ) : ℂ) • (J *ᵥ (J *ᵥ v)))
    (v' := fun t => (Real.cos t : ℂ) • (J *ᵥ v) + (Real.sin t : ℂ) • (J *ᵥ (J *ᵥ v)))
    (fun r => by
      have a := ((Real.hasDerivAt_sin r).ofReal_comp.smul_const (J *ᵥ v)).const_add v
      have b := ((Real.hasDerivAt_cos r).const_sub 1).ofReal_comp.smul_const (J *ᵥ (J *ᵥ v))
      rw [neg_neg] at b
      exact a.fun_add b)
    (fun r => by
      have e : J *ᵥ (v + (Real.sin r : ℂ) • (J *ᵥ v) + ((1 - Real.cos r : ℝ) : ℂ) • (J *ᵥ (J *ᵥ v))) -
          ((Real.cos r : ℂ) • (J *ᵥ v) + (Real.sin r : ℂ) • (J *ᵥ (J *ᵥ v))) = 0 := by
        rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, h]
        push_cast
        module
      rw [e]; simp [len]) (Real.pi / 2)
  rw [mul_zero] at key
  have key := sub_eq_zero.1 (Rot.len_zero key)
  simpa using key
theorem rot_back (J : Matrix n n ℂ) (t : ℝ) (v : n → ℂ) : rot J t *ᵥ (rot J (-t) *ᵥ v) = v := by
  rw [mulVec_mulVec, Rot.rot_cancel, one_mulVec]
theorem gen_cell (x : C) (v : Real B C Y U A → ℂ) (b : B) (D : DB C Y) (Γ : A → U) :
    (genR (fun _ => {x}) *ᵥ v) (b, D, Γ) = Count.part (fun D' => v (b, D', Γ)) D x := by
  rw [Count.genR_apply, sum_singleton]
theorem gen_empty {x : C} (v : Real B C Y U A → ℂ) (b : B) {D : DB C Y} (Γ : A → U) (h : D x = none) :
    (genR (fun _ => {x}) *ᵥ v) (b, D, Γ) = -(Count.tt Y * ∑ y, v (b, update D x (some y), Γ)) := by
  rw [gen_cell, Count.part, if_pos h]
theorem gen_filled {x : C} (v : Real B C Y U A → ℂ) (b : B) {D : DB C Y} (Γ : A → U) (h : D x ≠ none) :
    (genR (fun _ => {x}) *ᵥ v) (b, D, Γ) = Count.tt Y * v (b, update D x none, Γ) := by
  rw [gen_cell, Count.part, if_neg h]
theorem gen_dropped (x : C) (v : Real B C Y U A → ℂ) (b : B) (D : DB C Y) (Γ : A → U) :
    (genR (fun _ => {x}) *ᵥ v) (b, update D x none, Γ) = -(Count.tt Y * ∑ y, v (b, update D x (some y), Γ)) := by
  rw [gen_empty v b Γ (by simp)]; simp only [update_idem]
theorem gen_put (x : C) (v : Real B C Y U A → ℂ) (b : B) (D : DB C Y) (Γ : A → U) (y : Y) :
    (genR (fun _ => {x}) *ᵥ v) (b, update D x (some y), Γ) = Count.tt Y * v (b, update D x none, Γ) := by
  rw [gen_filled v b Γ (by simp)]; simp only [update_idem]
theorem gen_cube [Nonempty Y] (x : C) (v : Real B C Y U A → ℂ) :
    genR (fun _ => {x}) *ᵥ (genR (fun _ => {x}) *ᵥ (genR (fun _ => {x}) *ᵥ v)) = -(genR (fun _ => {x}) *ᵥ v) := by
  have t : (Fintype.card Y : ℂ) * (Count.tt Y : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, Count.tt_sq]; push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  funext ⟨b, D, Γ⟩
  rw [Pi.neg_apply]
  by_cases h : D x = none
  · simp only [gen_empty _ b Γ h, gen_put, gen_dropped, sum_const, card_univ, nsmul_eq_mul]
    linear_combination (Count.tt Y * ∑ y, v (b, update D x (some y), Γ)) * t
  · simp only [gen_filled _ b Γ h, gen_put, gen_dropped, sum_const, card_univ, nsmul_eq_mul]
    linear_combination -(Count.tt Y * v (b, update D x none, Γ)) * t
theorem rot_cell [Nonempty Y] (x : C) (v : Real B C Y U A → ℂ) (i : Real B C Y U A) (h : i.2.1 x ≠ none) :
    (rot (genR fun _ => {x}) (Real.pi / 2) *ᵥ v) i = openR x v i := by
  obtain ⟨b, D, Γ⟩ := i
  rw [rot_quarter (genR_skew _) v (gen_cube x v), Pi.add_apply, Pi.add_apply, gen_filled _ b Γ h, gen_filled _ b Γ h,
    gen_dropped, openR, opened, if_neg h]
  simp only [Count.tt]
  ring
theorem genR_union {T T' : Finset C} (h : Disjoint T T') :
    (genR fun _ => T ∪ T' : Matrix (Real B C Y U A) _ ℂ) = genR (fun _ => T) + genR fun _ => T' := by
  ext i i'
  simp only [Matrix.add_apply, genR]
  split
  · unfold gen; rw [sum_union h]
  · simp
theorem genR_apart_const {T T' : Finset C} (h : Disjoint T T') :
    Commute (genR (fun _ => T) : Matrix (Real B C Y U A) _ ℂ) (genR fun _ => T') := by
  ext i j
  rw [genR_mul, genR_mul]
  by_cases e : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [genR, if_pos e]; exact gen_gen h _ _
  · simp only [genR, if_neg e, mul_zero, sum_const_zero]
theorem real_insert {L : Finset C} {x : C} (hx : x ∉ L) (Ψ : Joint B C Y U A) :
    real (insert x L) Ψ = rot (genR fun _ => {x}) (Real.pi / 2) *ᵥ real L Ψ := by
  have d : Disjoint {x} (insert x L)ᶜ := by simp
  have e : Lᶜ = {x} ∪ (insert x L)ᶜ := by
    ext c; by_cases hc : c = x <;> simp [hc, hx]
  unfold real
  rw [e, genR_union d, Rot.rot_sum (genR_apart_const d), ← mulVec_mulVec, rot_back]
theorem local_probe_insert {L : Finset C} {x : C} (hx : x ∈ L) (r : Y × U) :
    Local (fun _ : B => L) fun _ : Unit => probe x r :=
  ⟨fun _ _ _ _ _ => rfl, fun _ D D' _ _ h => by unfold probe; rw [h x hx], fun D v => by
    rw [Fintype.sum_unique]
    unfold probe
    split_ifs
    · rw [one_mulVec]
    · rw [zero_mulVec]; simp [len]⟩
theorem turn : Turn := by
  intro B C Y U A _ _ _ _ _ _ a L x r Ψ hx
  rw [(quiet B C Y U A Unit a _ _ (local_probe_insert (mem_insert_self x L) r)).1 () Ψ, real_insert hx]
  funext i
  rw [actR_vec, actR_vec]
  unfold probe
  split_ifs with h
  · rw [one_mulVec, one_mulVec]
    exact rot_cell x _ i fun e => by rw [(Count.lift_none (a := a) i.2.1 i.2.2 x).2 e] at h; cases h
  · rw [zero_mulVec, zero_mulVec]
end Quantum.Deep.Looks
