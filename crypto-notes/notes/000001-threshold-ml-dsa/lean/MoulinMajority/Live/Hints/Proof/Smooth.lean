import MoulinMajority.Live.Hints.Plan
import MoulinMajority.Live.Hints.Proof.SmoothCert
import MoulinMajority.Live.Proof.Attempt
/-! # Smoothing at the widths 69,000 and 165, and the widths of z -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Moulin.Proof

theorem mostly_narrow : Smoothing.Mostly 69000 165 40 40 := by
  exact_mod_cast Cert.mostly_of_certified' (s1 := 69000) (s2 := 165) (a := 40) (b := 40) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem width_sq (d : ℕ × ℕ) : Chain.width d ^ 2 = (132 / 10) ^ 2 * chainSq d / (Moulin.P : ℝ) ^ 2 := by
  rw [← dev_sq, ← div_pow]; rfl
theorem s₁_bounds : 69000 ≤ s₁ ∧ s₁ ≤ 69680 := by
  rw [s₁, wide, width_sq, chain_one, Moulin.Live.P_real, show row.lift1 = 196608 from rfl]
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num [q, Moulin.variance]), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [q, Moulin.variance]⟩⟩
theorem s₂_bounds : 17278 ≤ s₂ ∧ s₂ ≤ 17279 := by
  rw [s₂, wide, width_sq, chain_two, Moulin.Live.P_real, show row.lift2 = 49152 from rfl]
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num [q, Moulin.variance]), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [q, Moulin.variance]⟩⟩
theorem smooth : Smooth := ⟨mostly_narrow, s₁_bounds.1, s₁_bounds.2, s₂_bounds⟩
end MoulinMajority.Live.Hints
