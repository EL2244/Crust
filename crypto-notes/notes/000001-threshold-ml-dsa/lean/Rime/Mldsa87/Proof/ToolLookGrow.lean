import Quantum.Proof.RangeDepthRotBase
import Quantum.Proof.RangeDepthWalkGen
import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function
variable {n B C Y U A : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A]

theorem on_rot_of {J : Matrix n n ℂ} {W : n → Prop} (hW : ∀ i j, J i j ≠ 0 → (W i ↔ W j)) (t : ℝ) {v : n → ℂ}
    (hv : On W v) : On W (rot J t *ᵥ v) := by
  let P : Matrix n n ℂ := diagonal fun i => if W i then 1 else 0
  have c : Commute P J := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases h : J i j = 0
    · simp [h]
    · simp only [hW i j h, mul_comm]
  have p : P *ᵥ v = v := by
    ext i; rw [mulVec_diagonal]
    by_cases h : v i = 0
    · simp [h]
    · simp [hv i h]
  intro i hi
  by_contra h
  rw [← p, mulVec_mulVec, ← (Rot.commute_rot c t).eq, ← mulVec_mulVec, mulVec_diagonal] at hi
  simp [h] at hi
theorem rot_zero_vec (J : Matrix n n ℂ) (v : n → ℂ) : rot J 0 *ᵥ v = v := by rw [Rot.rot_zero, one_mulVec]
theorem agree_of_gen {T : Finset C} {D D' : DB C Y} (h : gen T D D' ≠ 0) : ∃ x ∈ T, ∀ c, c ≠ x → D c = D' c := by
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases e : ∀ c, c ≠ x → D c = D' c
  · exact ⟨x, hx, e⟩
  · exact (h (if_neg e)).elim
theorem few_congr {T : B → Finset C} {L : Finset C} {m : ℕ} {i j : Real B C Y U A} (e : T i.1 = T j.1)
    (h : ∀ c ∉ T i.1, i.2.1 c = j.2.1 c) : Few T L m i ↔ Few T L m j := by
  unfold Few
  rw [← e, filter_congr fun c _ => and_congr_right fun hc => by rw [h c hc]]
theorem few_gen (T : B → Finset C) (L : Finset C) (m : ℕ) (i j : Real B C Y U A) (h : genR T i j ≠ 0) :
    Few T L m i ↔ Few T L m j := by
  have e : i.1 = j.1 ∧ i.2.2 = j.2.2 := by by_contra e; exact h (if_neg e)
  have g : gen (T i.1) i.2.1 j.2.1 ≠ 0 := by unfold genR at h; rwa [if_pos e] at h
  obtain ⟨x, hx, agree⟩ := agree_of_gen g
  exact few_congr (by rw [e.1]) fun c hc => agree c fun u => hc (u ▸ hx)
def proj (K : DB C Y → Prop) : Matrix (Real B C Y U A) (Real B C Y U A) ℂ := diagonal fun i => if K i.2.1 then 1 else 0
theorem proj_vec (K : DB C Y → Prop) (v : Real B C Y U A → ℂ) : proj K *ᵥ v = cut (fun i => K i.2.1) v := by
  funext i; rw [proj, mulVec_diagonal, cut]; split_ifs <;> simp
theorem proj_proj (K : DB C Y → Prop) : (proj K : Matrix (Real B C Y U A) _ ℂ) * proj K = proj K := by
  rw [proj, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
theorem proj_star (K : DB C Y → Prop) : (proj K : Matrix (Real B C Y U A) _ ℂ)ᴴ = proj K := by
  rw [proj, diagonal_conjTranspose]; congr 1; funext i
  rw [Pi.star_apply]; split_ifs <;> simp
theorem grows (hE : Enters) : Grows := by
  intro B C Y U A _ _ _ _ _ _ T L k m s v t hk hs hv
  have hW := few_gen (Y := Y) (U := U) (A := A) T L m
  refine ⟨on_rot_of hW t hv, fun K hK => ?_⟩
  set J : Matrix (Real B C Y U A) (Real B C Y U A) ℂ := genR T with hJdef
  set P : Matrix (Real B C Y U A) (Real B C Y U A) ℂ := proj K with hP
  have hJ : Jᴴ = -J := Walk.genR_skew T
  have hJ' : (P * J * P)ᴴ = -(P * J * P) := by
    rw [conjTranspose_mul, conjTranspose_mul, hJ, hP, proj_star, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  set c := √(2 * k * s / Fintype.card Y) * len v
  have d (r : ℝ) : HasDerivAt (fun r => P *ᵥ (rot J r *ᵥ v)) (P *ᵥ (J *ᵥ (rot J r *ᵥ v))) r := by
    have h := Rot.deriv_mulVec (M := fun _ => P) (M' := 0) (fun i j => hasDerivAt_const r (P i j))
      (Rot.deriv_mulVec (Rot.deriv_rot J r) (hasDerivAt_const r v))
    rw [zero_mulVec, zero_add, mulVec_zero, add_zero, ← (Rot.commute_rot (Commute.refl J) r).eq, ← mulVec_mulVec] at h
    exact h
  have bound (r : ℝ) : len ((P * J * P) *ᵥ (P *ᵥ (rot J r *ᵥ v)) - P *ᵥ (J *ᵥ (rot J r *ᵥ v))) ≤ c := by
    set w := rot J r *ᵥ v
    have hw : On (Few T L m) w := on_rot_of hW r hv
    have lw : len w = len v := Rot.len_rot hJ r v
    have e : (P * J * P) *ᵥ (P *ᵥ w) - P *ᵥ (J *ᵥ w) = -(P *ᵥ (J *ᵥ cut (fun i => ¬ K i.2.1) w)) := by
      have c0 : cut (fun i => ¬ K i.2.1) w = w - P *ᵥ w := by
        funext i; rw [hP, proj_vec]; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
      rw [c0, mulVec_mulVec, Matrix.mul_assoc, proj_proj, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub]
      abel
    rw [e, Rot.len_neg, hP, proj_vec]
    exact (hE B C Y U A T L k m s w hk hs hw K hK).trans_eq (by rw [lw])
  have f := Rot.flow hJ' d bound t
  have r0 : P *ᵥ (rot J 0 *ᵥ v) = P *ᵥ v := congrArg (P *ᵥ ·) (rot_zero_vec J v)
  rw [r0] at f
  have l1 : len (P *ᵥ (rot J t *ᵥ v)) ≤ len (rot (P * J * P) t *ᵥ (P *ᵥ v)) + |t| * c := by
    have := Rot.len_add (rot (P * J * P) t *ᵥ (P *ᵥ v)) (-(rot (P * J * P) t *ᵥ (P *ᵥ v) - P *ᵥ (rot J t *ᵥ v)))
    rw [Rot.len_neg, neg_sub, add_sub_cancel] at this
    linarith
  rw [Rot.len_rot hJ'] at l1
  unfold size
  rw [← proj_vec, ← proj_vec]
  have : |t| * c = |t| * √(2 * k * s / Fintype.card Y) * len v := by rw [mul_assoc]
  linarith
end Quantum.Deep.Looks
