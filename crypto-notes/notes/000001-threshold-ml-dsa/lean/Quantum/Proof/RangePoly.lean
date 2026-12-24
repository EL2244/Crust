import Quantum.Proof.RangePolyLag
import Quantum.Proof.RangePolyAlpha
/-! # The bound on polynomials -/
noncomputable section
namespace Quantum.Range
open Polynomial Finset _root_.Quantum.Range.Poly

theorem polyBound : PolyBound := by
  intro p D hp h0 hv r hr
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have pi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  obtain rfl | ⟨d, rfl⟩ : D = 0 ∨ ∃ d, D = d + 1 := by rcases D with _ | d; exacts [.inl rfl, .inr ⟨d, rfl⟩]
  · rw [eq_C_of_natDegree_le_zero hp]; simp
  by_cases big : (r : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 3
  · have a := hv r hr
    refine le_trans (abs_le.2 ⟨by linarith [a.1, h0.2], by linarith [a.2, h0.1]⟩ : _ ≤ (1 : ℝ)) ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have pos : ∀ i ∈ Icc 1 d, 0 < rr (d + 1) i := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hi
    refine Nat.div_pos ?_ (by positivity)
    have : i ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left h2 2
    nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le d]
  have le : ∀ i ∈ Icc 1 d, (rr (d + 1) i : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 * (1 / (i : ℝ) ^ 2) := fun i _ => by
    rw [mul_one_div]; exact rr_le _ _
  have g := gap_le p d (fun i => rr (d + 1) i) (1 / r) hp (fun i hi => by exact_mod_cast pos i hi)
    (fun i hi j hj ne e => by
      have := (factor_rr hi (mem_erase.2 ⟨ne.symm, hj⟩)).1
      rw [e, sub_self, abs_zero] at this; exact lt_irrefl _ this)
    h0 (fun i hi => hv _ (pos i hi)) (by positivity)
    (fun i hi => by
      have i1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
      have : 1 / (i : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have := (le i hi).trans (mul_le_of_le_one_right (by positivity) this)
      rw [one_div_mul_eq_div, div_le_one r0]
      have : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 3 := by positivity
      linarith)
    fun i hi => alpha_le hi
  refine g.trans ?_
  have z : ∑ i ∈ Icc 1 d, 1 / (i : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two
  have s := sum_le_sum le
  rw [← mul_sum] at s
  have s2 := s.trans (mul_le_mul_of_nonneg_left z (by positivity))
  refine (mul_le_mul_of_nonneg_left s2 (by positivity)).trans (le_of_eq ?_)
  field_simp
end Quantum.Range
