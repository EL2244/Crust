import Common.Tools.Mean

/-! # Uniform weights and linear tests -/
noncomputable section
namespace RobustTables.Luck
open Common Finset Function Classical
open scoped ENNReal

/-- If an additive map takes `#κ` different values, a uniform argument gives zero with chance at most `1/#κ`. -/
theorem mean_kernel_le {A B κ : Type} [Fintype A] [AddCommGroup A] [AddCommGroup B] [Fintype κ] (φ : A → B)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (e : κ → A) (he : Injective fun k => φ (e k)) :
    mean (unif A) (fun w => ind (φ w = 0)) ≤ 1 / Fintype.card κ := by
  have shift (k : κ) : mean (unif A) (fun w => ind (φ w = 0)) = mean (unif A) fun w => ind (φ w = φ (e k)) := by
    rw [← mean_unif_equiv (Equiv.addRight (e k)) fun w => ind (φ w = φ (e k))]
    exact mean_congr _ fun w _ => ind_congr (by simp [hφ])
  have total : (Fintype.card κ : ℝ≥0∞) * mean (unif A) (fun w => ind (φ w = 0)) ≤ 1 := by
    have : (Fintype.card κ : ℝ≥0∞) * mean (unif A) (fun w => ind (φ w = 0)) = ∑ k, mean (unif A) fun w => ind (φ w = φ (e k)) := by
      rw [sum_congr rfl fun k _ => (shift k).symm, sum_const, card_univ, nsmul_eq_mul]
    rw [this, ← mean_sum]
    refine mean_le _ fun w _ => ?_
    by_cases h : ∃ k, φ w = φ (e k)
    · obtain ⟨k, hk⟩ := h
      rw [sum_eq_single k (fun l _ hl => ind_neg fun c => hl (he (c.symm.trans hk))) (by simp)]
      exact ind_le_one _
    · rw [sum_eq_zero fun k _ => ind_neg fun c => h ⟨k, c⟩]; exact zero_le_one
  refine (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inl (ENNReal.natCast_ne_top _))).2 ?_
  rwa [mul_comm]

/-- The same for a form over a field that takes a value other than zero on a line. -/
theorem mean_form_le {A K : Type} [Fintype A] [AddCommGroup A] [Field K] [Fintype K] (φ : A → K) (hφ : ∀ x y, φ (x + y) = φ x + φ y)
    (e : K → A) {d : K} (hd : d ≠ 0) (he : ∀ c, φ (e c) = c * d) : mean (unif A) (fun w => ind (φ w = 0)) ≤ 1 / Fintype.card K :=
  mean_kernel_le φ hφ e fun a b h => by simpa [he, hd] using h

/-- A linear form over a finite field that is not zero vanishes at uniform weights with chance `1/|K|`. -/
theorem mean_dot_field {K ι : Type} [Field K] [Fintype K] [Fintype ι] {δ : ι → K} (hδ : δ ≠ 0) :
    mean (unif (ι → K)) (fun w => ind (∑ i, w i * δ i = 0)) ≤ 1 / Fintype.card K := by
  obtain ⟨i, hi⟩ := ne_iff.1 hδ
  exact mean_form_le (fun w : ι → K => ∑ i, w i * δ i) (fun x y => by simp [add_mul, sum_add_distrib]) (fun c => Pi.single i c) hi
    fun c => by simp [Pi.single_apply]

/-- Over any finite ring the chance is at most one half. -/
theorem mean_dot_ring {R ι : Type} [Ring R] [Fintype R] [Fintype ι] {δ : ι → R} (hδ : δ ≠ 0) :
    mean (unif (ι → R)) (fun w => ind (∑ i, w i * δ i = 0)) ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := ne_iff.1 hδ
  have hi' : δ i ≠ 0 := hi
  have := mean_kernel_le (κ := Bool) (fun w : ι → R => ∑ i, w i * δ i) (fun x y => by simp [add_mul, sum_add_distrib])
    (fun c => Pi.single i (if c then 1 else 0)) fun a b h => by
      cases a <;> cases b <;> simp_all [Pi.single_apply, eq_comm]
  simpa using this

end RobustTables.Luck
