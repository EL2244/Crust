import Mathlib

open Matrix Finset Polynomial

namespace Shared.FlRgSm.Gadget.Fresh

theorem det_sq_le_frobenius {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℝ) :
    M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2) / Fintype.card n) ^ Fintype.card n := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self M
  have hdet : M.det ^ 2 = ∏ i, hP.1.eigenvalues i := by
    have h := hP.1.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, det_mul, det_conjTranspose, star_trivial, sq]
  have htr : ∑ i, ∑ j, M i j ^ 2 = ∑ i, hP.1.eigenvalues i := by
    have h := hP.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hev := hP.eigenvalues_nonneg
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / Fintype.card n)
    (fun i => hP.1.eigenvalues i) (fun _ _ => by positivity) (by simp)
    (fun i _ => hev i)
  rw [hdet, htr]
  have h1 : (∏ i, hP.1.eigenvalues i ^ ((1 : ℝ) / Fintype.card n)) ^ Fintype.card n
      = ∏ i, hP.1.eigenvalues i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hev i)]
    rw [one_div_mul_cancel hn.ne', Real.rpow_one]
  rw [← h1]
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev i) _)
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

abbrev Q : ℕ := 8380417

instance : Fact Q.Prime := ⟨by norm_num [Q]⟩

end Shared.FlRgSm.Gadget.Fresh
