import LowerBounds.Reject.Hidden.Statement
/-! # The spread of orthogonal directions -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open Real Finset
open scoped ENNReal RealInnerProductSpace

theorem tsum_pi_pow (g : ℤ → ℝ≥0∞) : ∀ m : ℕ, ∑' n : Fin m → ℤ, ∏ j, g (n j) = (∑' k, g k) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← tsum_pi_pow g m,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem norm_sq_sum {d m : ℕ} (k : Fin m → Space d) (h : ∀ i j, i ≠ j → ⟪k i, k j⟫ = 0) (a : Fin m → ℝ) :
    ‖∑ j, a j • k j‖ ^ 2 = ∑ j, a j ^ 2 * ‖k j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hj => by rw [inner_smul_left, inner_smul_right, h i j hj.symm]; simp) (by simp),
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]; ring

theorem orthogonal_holds : Orthogonal := by
  intro d P ℓ s hℓ hN
  set g : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (exp (-2 * π ^ 2 * k ^ 2 * s ^ 2 / ℓ ^ 2))
  let F : (Fin P.m → ℤ) → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (exp (-2 * π ^ 2 * s ^ 2 * ‖∑ j, (n j : ℝ) • P.dual j‖ ^ 2))
  have split : 1 + P.spread s = ∑' n, F n := by
    rw [← Summable.tsum_add_tsum_compl (s := {0}) ENNReal.summable ENNReal.summable, tsum_singleton 0 F]
    congr 1
    simp [F]
  rw [split, ← tsum_pi_pow g]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  rw [norm_sq_sum _ hN.1, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 : (1 / ℓ) ^ 2 ≤ ‖P.dual j‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hN.2 j) 2
  have h2 : 0 ≤ 2 * π ^ 2 * s ^ 2 * (n j : ℝ) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  calc _ = -(2 * π ^ 2 * s ^ 2 * (n j : ℝ) ^ 2 * ‖P.dual j‖ ^ 2) := by ring
    _ ≤ -(2 * π ^ 2 * s ^ 2 * (n j : ℝ) ^ 2 * (1 / ℓ) ^ 2) := neg_le_neg h3
    _ = _ := by field_simp

end LowerBounds.Reject.Hidden
