import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Graupel.Proof.Head.Theta
open Finset Complex

def ris {𝕜 : Type} [Field 𝕜] (N x : 𝕜) (j : ℕ) : 𝕜 := ∏ i ∈ range j, (x + ((i : 𝕜) + 1) / N) / ((i : 𝕜) + 1)

theorem ris_succ (N x : ℂ) (j : ℕ) : ris N x (j + 1) = ris N x j * ((x + (j + 1) / N) / (j + 1)) := by
  rw [ris, prod_range_succ, ← ris]

theorem ris_shift (N x : ℂ) : ∀ j : ℕ, ris N (x - 1 / N) (j + 1) = ris N x j * (x / (j + 1))
  | 0 => by simp [ris]
  | j + 1 => by rw [ris_succ, ris_shift N x j, ris_succ]; push_cast; ring

theorem ris_step (N x : ℂ) (j : ℕ) : ris N x (j + 1) = ris N (x - 1 / N) (j + 1) + 1 / N * ris N x j := by
  have h : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [ris_shift, ris_succ, add_div, div_right_comm, div_self h]; ring

noncomputable def run (N ζ : ℂ) (T j : ℕ) : ℂ := ∑ b ∈ range T, ris N (b / N) j * ζ ^ b

theorem run_zero (N ζ : ℂ) : ∀ T : ℕ, (1 - ζ) * run N ζ T 0 = 1 - ζ ^ T
  | 0 => by simp [run]
  | T + 1 => by
    have ih := run_zero N ζ T
    simp only [run, ris, prod_range_zero, sum_range_succ] at ih ⊢
    linear_combination ih

theorem run_succ (N ζ : ℂ) (j : ℕ) : ∀ T : ℕ,
    (1 - ζ) * run N ζ T (j + 1) = 1 / N * run N ζ T j - ζ ^ T * ris N ((T - 1) / N) (j + 1)
  | 0 => by
    have h := ris_shift N 0 j
    simp only [zero_sub, zero_div, mul_zero] at h
    simp [run, neg_div, -one_div, h]
  | T + 1 => by
    have ih := run_succ N ζ j T
    have h := ris_step N (T / N) j
    rw [← sub_div] at h
    simp only [run, sum_range_succ, Nat.cast_succ, add_sub_cancel_right] at ih ⊢
    linear_combination ih + ζ ^ T * h

theorem pole {x : ℂ} (h0 : x ≠ 0) (h : ‖x‖ ≤ 1 / 1000) :
    1 - cexp (-x) ≠ 0 ∧ ‖(1 - cexp (-x))⁻¹ - x⁻¹ - 1 / 2‖ ≤ ‖x‖ / 11 := by
  have hb := Complex.exp_bound (x := -x) (by rw [norm_neg]; linarith) (n := 4) (by norm_num)
  have hx : 0 < ‖x‖ := norm_pos_iff.2 h0
  obtain ⟨r, hr⟩ : ∃ r, r = (cexp (-x) - ∑ m ∈ range 4, (-x) ^ m / m.factorial) / x ^ 4 := ⟨_, rfl⟩
  have hr1 : ‖r‖ ≤ 1 := by
    rw [hr, norm_div, norm_pow, div_le_one (by positivity)]
    refine hb.trans ?_
    rw [norm_neg]
    exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  have e : 1 - cexp (-x) = x * (1 - (x / 2 - x ^ 2 / 6 + x ^ 3 * r)) := by
    rw [hr]; simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; field_simp; ring
  have n2 : ‖x‖ ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hx.le h 2
  have n3 : ‖x‖ ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hx.le h 3
  have hD : 999 / 1000 ≤ ‖1 - (x / 2 - x ^ 2 / 6 + x ^ 3 * r)‖ := by
    have a := norm_sub_norm_le 1 (x / 2 - x ^ 2 / 6 + x ^ 3 * r)
    have b := (norm_add_le (x / 2 - x ^ 2 / 6) (x ^ 3 * r)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have c := mul_le_mul n3 hr1 (norm_nonneg _) (by norm_num)
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, norm_one] at a b
    linarith
  have hF : ‖1 / 6 - x / 6 + 2 * x * r + x ^ 2 * r‖ ≤ 17 / 100 := by
    have b := (norm_add₃_le (a := 1 / 6 - x / 6) (b := 2 * x * r) (c := x ^ 2 * r)).trans
      (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl)
    have c := mul_le_mul n2 hr1 (norm_nonneg _) (by norm_num)
    have d := mul_le_mul h hr1 (norm_nonneg _) (by norm_num)
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, norm_one] at b
    linarith
  generalize hDe : 1 - (x / 2 - x ^ 2 / 6 + x ^ 3 * r) = D at e hD
  have hD0 : D ≠ 0 := by rintro rfl; norm_num at hD
  refine ⟨e ▸ mul_ne_zero h0 hD0, ?_⟩
  have e2 : (x * D)⁻¹ - x⁻¹ - 1 / 2 = x * (1 / 6 - x / 6 + 2 * x * r + x ^ 2 * r) / (2 * D) := by
    field_simp; rw [← hDe]; ring
  rw [e, e2, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hF hx.le, mul_le_mul_of_nonneg_left hD hx.le]
end Graupel.Proof.Head.Theta
