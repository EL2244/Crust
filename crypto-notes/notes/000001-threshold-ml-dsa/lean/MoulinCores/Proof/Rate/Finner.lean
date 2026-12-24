import MoulinCores.Proof.Rate.Plan
import Common.Tools.Renyi

/-! # Finner's inequality on finite products -/
noncomputable section
namespace MoulinCores.Rate
open Common Function Classical
open Finset hiding image
open scoped ENNReal

/-- Hölder's inequality for at most `r` functions, each at the order `r`. -/
theorem holder_many {ι X : Type} (P : PMF X) (s : Finset ι) : ∀ (h : ι → X → ℝ≥0∞) (r : ℝ), 0 < r → (#s : ℝ) ≤ r →
    mean P (fun x => ∏ i ∈ s, h i x) ≤ ∏ i ∈ s, mean P (fun x => h i x ^ r) ^ r⁻¹ := by
  induction s using Finset.induction with
  | empty => intro h r _ _; simp
  | insert a s ha ih =>
    intro h r r0 hr
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at hr
    simp only [prod_insert ha]
    have s0 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
    rcases (show 1 ≤ r by linarith).eq_or_lt with rfl | r1
    · obtain rfl : s = ∅ := card_eq_zero.1 (by exact_mod_cast (show (#s : ℝ) = 0 by linarith))
      simp
    have t0 : 0 < r - 1 := by linarith
    have i0 : 0 < r⁻¹ := inv_pos.2 r0
    have i1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ r1
    have e1 : r / (r - 1) * (1 - r⁻¹) = 1 := by field_simp
    have e2 : r / (r - 1) * (r - 1) = r := by field_simp
    have e3 : (r - 1)⁻¹ * (1 - r⁻¹) = r⁻¹ := by field_simp
    have d0 : 0 ≤ r / (r - 1) := by positivity
    have step := holder_mean P (fun x => h a x ^ r) (fun x => ∏ i ∈ s, h i x ^ (r / (r - 1))) i0 i1
    have left (x : X) : (h a x ^ r) ^ r⁻¹ * (∏ i ∈ s, h i x ^ (r / (r - 1))) ^ (1 - r⁻¹) = h a x * ∏ i ∈ s, h i x := by
      rw [ENNReal.rpow_rpow_inv r0.ne', ← ENNReal.prod_rpow_of_nonneg (by linarith)]
      simp only [← ENNReal.rpow_mul, e1, ENNReal.rpow_one]
    simp only [left] at step
    refine step.trans (mul_le_mul_right ?_ _)
    refine (ENNReal.rpow_le_rpow (ih (fun i x => h i x ^ (r / (r - 1))) (r - 1) t0 (by linarith)) (by linarith)).trans_eq ?_
    rw [← ENNReal.prod_rpow_of_nonneg (by linarith)]
    simp only [← ENNReal.rpow_mul, e2, e3]

/-- The same, where all functions but at most `r` are constant. -/
theorem holder_some {ι X : Type} [Fintype ι] (P : PMF X) (s : Finset ι) (h : ι → X → ℝ≥0∞) {r : ℝ} (r0 : 0 < r) (hr : (#s : ℝ) ≤ r)
    (flat : ∀ i ∉ s, ∀ x y, h i x = h i y) : mean P (fun x => ∏ i, h i x) ≤ ∏ i, mean P (fun x => h i x ^ r) ^ r⁻¹ := by
  obtain ⟨x₀, -⟩ := P.support_nonempty
  have off (x : X) : ∏ i ∈ sᶜ, h i x = ∏ i ∈ sᶜ, mean P (fun x => h i x ^ r) ^ r⁻¹ := prod_congr rfl fun i hi => by
    rw [mean_congr P fun y _ => congrArg (· ^ r) (flat i (mem_compl.1 hi) y x), mean_const, ENNReal.rpow_rpow_inv r0.ne']
  simp only [← prod_mul_prod_compl s, off, mean_mul_const]
  exact mul_le_mul_left (holder_many P s h r r0 hr) _

theorem mean_each_last {X : Type} {n : ℕ} (μ : Fin (n + 1) → PMF X) (g : (Fin (n + 1) → X) → ℝ≥0∞) :
    mean (each (n + 1) μ) g = mean (each n fun j => μ j.succ) fun v => mean (μ 0) fun a => g (Fin.cons a v) := by
  rw [mean_comm]
  simp only [each, mean_bind', mean_pure']

theorem finner : Finner := by
  intro ι X _ _ n k μ reads f k0
  have r0 : (0 : ℝ) < k := by exact_mod_cast k0
  induction n with
  | zero =>
    intro _ _
    simp only [each, mean_pure', ENNReal.rpow_rpow_inv r0.ne', le_refl]
  | succ n ih =>
    intro few only
    let g (i : ι) (v : Fin n → X) : ℝ≥0∞ := mean (μ 0) (fun a => f i (Fin.cons a v) ^ (k : ℝ)) ^ (k : ℝ)⁻¹
    rw [mean_each_last]
    refine (mean_mono _ fun v _ => holder_some (μ 0) {i | 0 ∈ reads i} (fun i a => f i (Fin.cons a v)) r0 (by exact_mod_cast few 0)
      fun i hi a b => only i _ _ fun j hj => ?_).trans ?_
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact (hi (mem_filter.2 ⟨mem_univ _, hj⟩)).elim
      · rfl
    refine (ih (fun j => μ j.succ) (fun i => {j | j.succ ∈ reads i}) g (fun j => ?_) fun i x y e => ?_).trans_eq ?_
    · simpa using few j.succ
    · refine congrArg (· ^ (k : ℝ)⁻¹) (mean_congr _ fun a _ => congrArg (· ^ (k : ℝ)) (only i _ _ fun j hj => ?_))
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rfl
      · exact e j (mem_filter.2 ⟨mem_univ _, hj⟩)
    · refine prod_congr rfl fun i _ => ?_
      simp only [g, ENNReal.rpow_inv_rpow r0.ne', mean_each_last]

end MoulinCores.Rate
