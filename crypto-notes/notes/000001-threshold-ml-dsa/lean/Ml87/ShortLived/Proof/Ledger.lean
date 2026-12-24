import Ml87.ShortLived.Proof.Cosines
import Ml87.Common.Tools.Challenge
-- A copy of `ShortLived.Proof.Ledger` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The charge of a challenge lies between `2^32 |c(ζ_j)|²` and `worst`

Both bounds hold for each polynomial whose coefficients have sizes that sum to at most 60: the challenges and 0. -/
noncomputable section
namespace ShortLived
open Common Finset

/-- The sizes of the coefficients sum to at most 60. -/
def Light (c : Fin 256 → ℤ) : Prop := ∑ k, |c k| ≤ 60
theorem light_ball (o : Out) : Light (sampleInBall o) := sampleInBall_sum o
theorem light_zero : Light 0 := by simp [Light]

theorem atRoot_re (c : Fin 256 → ℤ) (j : Fin 128) :
    (atRoot c j).re = ∑ k : Fin 256, (c k : ℝ) * Real.cos (Real.pi * (k * (2 * j + 1) : ℕ) / 256) := by
  rw [atRoot, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  have : (Real.pi * Complex.I * ((k * (2 * j + 1) : ℕ) : ℂ) / 256 : ℂ) =
      ((Real.pi * (k * (2 * j + 1) : ℕ) / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem atRoot_im (c : Fin 256 → ℤ) (j : Fin 128) :
    (atRoot c j).im = ∑ k : Fin 256, (c k : ℝ) * Real.cos (Real.pi * (k * (2 * j + 1) + 384 : ℕ) / 256) := by
  rw [atRoot, Complex.im_sum]
  refine sum_congr rfl fun k _ => ?_
  have : (Real.pi * Complex.I * ((k * (2 * j + 1) : ℕ) : ℂ) / 256 : ℂ) =
      ((Real.pi * (k * (2 * j + 1) : ℕ) / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, ← Complex.ofReal_intCast, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_add_two_pi]
  congr 1; push_cast; ring

/-- A sum over the table lies within 60/2 of the same sum over the scaled cosines. -/
theorem table_close {c : Fin 256 → ℤ} (hc : Light c) (f : Fin 256 → ℕ) :
    |((∑ k, c k * cosTab (f k) : ℤ) : ℝ) - 65536 * ∑ k, (c k : ℝ) * Real.cos (Real.pi * f k / 256)| ≤ 60 / 2 := by
  have hc' : ∑ k, |(c k : ℝ)| ≤ 60 := by have := (Int.cast_le (R := ℝ)).2 hc; push_cast at this; exact this
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_)
    (show ∑ k, |(c k : ℝ)| * (1 / 2) ≤ 60 / 2 by rw [← sum_mul]; linarith))
  rw [show (c k : ℝ) * cosTab (f k) - 65536 * (c k * Real.cos (Real.pi * f k / 256)) =
    c k * (cosTab (f k) - 65536 * Real.cos (Real.pi * f k / 256)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (cosTab_close _) (abs_nonneg _)

theorem norm_atRoot {c : Fin 256 → ℤ} (hc : Light c) (j : Fin 128) : ‖atRoot c j‖ ≤ 60 := by
  have hc' : ∑ k, |(c k : ℝ)| ≤ 60 := by have := (Int.cast_le (R := ℝ)).2 hc; push_cast at this; exact this
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) hc')
  have : (Real.pi * Complex.I * ((k * (2 * j + 1) : ℕ) : ℂ) / 256 : ℂ) =
      ((Real.pi * (k * (2 * j + 1) : ℕ) / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_intCast]

theorem charge_cast (c : Fin 256 → ℤ) (j : Fin 128) :
    (charge c j : ℝ) = (|(re c j : ℝ)| + 31) ^ 2 + (|(im c j : ℝ)| + 31) ^ 2 := by
  simp only [charge]; push_cast; simp only [Nat.cast_natAbs, Int.cast_abs]

/-- The charge is at least `2^32 |c(ζ_j)|²`. -/
theorem le_charge {c : Fin 256 → ℤ} (hc : Light c) (j : Fin 128) :
    (2 : ℝ) ^ 32 * Complex.normSq (atRoot c j) ≤ charge c j := by
  have a := table_close hc fun k => k * (2 * j + 1)
  have b := table_close hc fun k => k * (2 * j + 1) + 384
  rw [← atRoot_re] at a; rw [← atRoot_im] at b
  change |(re c j : ℝ) - _| ≤ _ at a; change |(im c j : ℝ) - _| ≤ _ at b
  rw [charge_cast, Complex.normSq_apply]
  have one : ∀ x u : ℝ, |u - 65536 * x| ≤ 60 / 2 → 2 ^ 32 * (x * x) ≤ (|u| + 31) ^ 2 := fun x u h => by
    have : |65536 * x| ≤ |u| + 31 := by
      have := abs_sub_abs_le_abs_sub (65536 * x) u
      rw [abs_sub_comm] at this; linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at h2; linarith
  linarith [one _ _ a, one _ _ b]

/-- The charge is at most `worst`. -/
theorem charge_le {c : Fin 256 → ℤ} (hc : Light c) (j : Fin 128) : charge c j ≤ worst := by
  have a := table_close hc fun k => k * (2 * j + 1)
  have b := table_close hc fun k => k * (2 * j + 1) + 384
  rw [← atRoot_re] at a; rw [← atRoot_im] at b
  change |(re c j : ℝ) - _| ≤ _ at a; change |(im c j : ℝ) - _| ≤ _ at b
  have n := norm_atRoot hc j
  have n2 : (atRoot c j).re ^ 2 + (atRoot c j).im ^ 2 ≤ 3600 := by
    have := pow_le_pow_left₀ (norm_nonneg _) n 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have r := (Complex.abs_re_le_norm _).trans n
  have i := (Complex.abs_im_le_norm _).trans n
  have one : ∀ x u : ℝ, |u - 65536 * x| ≤ 60 / 2 → |x| ≤ 60 → (|u| + 31) ^ 2 ≤ 2 ^ 32 * x ^ 2 + 2 ^ 30 := fun x u h hx => by
    have : |u| + 31 ≤ 65536 * |x| + 61 := by
      have := abs_sub_abs_le_abs_sub u (65536 * x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)] at this; linarith
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    rw [← sq_abs x]; nlinarith
  have : (charge c j : ℝ) ≤ (worst : ℝ) := by
    rw [charge_cast]; simp only [worst]; push_cast; linarith [one _ _ a r, one _ _ b i]
  exact_mod_cast this

theorem chargeBounds : ChargeBounds := fun o j => ⟨le_charge (light_ball o) j, charge_le (light_ball o) j⟩
theorem chargeZero : ChargeZero := fun c j => by
  simp only [charge, re, im, Pi.zero_apply, zero_mul, sum_const_zero, Int.natAbs_zero]
  gcongr <;> omega
end ShortLived
