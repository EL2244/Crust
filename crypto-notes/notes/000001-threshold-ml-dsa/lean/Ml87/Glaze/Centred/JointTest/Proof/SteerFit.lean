import Ml87.Glaze.Centred.JointTest.Statement.Steer
import Ml87.Glaze.Steps.Proof.Spectrum
-- A copy of `Glaze.Centred.JointTest.Proof.SteerFit` at the constants of ML-DSA-87.
/-! # The test on a challenge in integers is the test on the roots -/
noncomputable section
namespace JointTest.Proof
open Finset Glaze Glaze.Proof Matrix
open scoped ComplexConjugate

/-- The conjugate element has the conjugate values. -/
theorem value_conjugate (c : Chal) (j : Fin 256) :
    value (fun i => (conjugate c i : ℝ)) j = conj (value (fun i => (c i : ℝ)) j) := by
  unfold value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp [conjugate]
  · have h1 : (-k).val + k.val = 256 := by
      have := k.2
      have : k.val ≠ 0 := fun e => hk (Fin.ext e)
      rw [Fin.val_neg, if_neg hk]; omega
    have h2 : root j ^ (-k).val * root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    simp only [conjugate, if_neg (neg_ne_zero.2 hk), neg_neg]
    push_cast
    linear_combination (-(c k : ℂ) * conj (root j ^ k.val)) * h2 + ((c k : ℂ) * root j ^ (-k).val) * h3

theorem fit_admissible' {c : Chal} (h : Fit c) : Admissible 60 54.9 fun i => (c i : ℝ) := by
  have h1 : ∑ k, (c k : ℝ) ^ 2 = 60 := by exact_mod_cast h.1
  have h2 : 10 ^ 4 * (∑ t, ((polyMul c (conjugate c) t : ℤ) : ℝ) ^ 2 - 60 ^ 2) ≤ 5490 ^ 2 := by exact_mod_cast h.2.1
  have e (t : Fin 256) : ((polyMul c (conjugate c) t : ℤ) : ℝ) = (times (fun i => (c i : ℝ)) *ᵥ fun i => (conjugate c i : ℝ)) t := by
    simp only [polyMul, times, mulVec, dotProduct]
    push_cast
    rfl
  simp only [e, sq_times, value_conjugate, Complex.norm_conj] at h2
  have p := (avg_value_sq _).trans h1
  refine ⟨h1, Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  have s : ∀ a : ℝ, (a - 60) ^ 2 = a * a - 120 * a + 60 ^ 2 := fun a => by ring
  simp only [avg, s, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at *
  push_cast
  linarith
end JointTest.Proof
