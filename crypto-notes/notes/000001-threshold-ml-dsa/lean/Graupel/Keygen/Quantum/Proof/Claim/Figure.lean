import Graupel.Keygen.Quantum.Proof.Claim.Top
/-! # The price of the two roots, in numbers -/
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Common

theorem squared {x e r : ℝ} (x0 : 0 ≤ x) (r0 : 0 ≤ r) (he : e ≤ 1 / 2 ^ 162) (hr : r ≤ 1 / 2 ^ 91) :
    (√(x + e) + r) ^ 2 ≤ (1 + 1 / 2 ^ 20) * x + 1 / 2 ^ 160 := by
  have a : √(x + e) ≤ √(x + 1 / 2 ^ 162) := Real.sqrt_le_sqrt (by linarith)
  have s : √(x + 1 / 2 ^ 162) ^ 2 = x + 1 / 2 ^ 162 := Real.sq_sqrt (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add a hr) 2).trans ?_
  generalize √(x + 1 / 2 ^ 162) = y at s
  obtain rfl : x = y ^ 2 - 1 / 2 ^ 162 := by linarith
  nlinarith [sq_nonneg (y / 2 ^ 10 - 1 / 2 ^ 81)]
set_option exponentiation.threshold 600 in
theorem figure (hE : Early.Figure) (hL : Late.Figure) : Figure := fun G Γ q d h M x a b k c x0 => by
  obtain ⟨r, e⟩ := hE G Γ q d h M a b (by omega) c
  obtain ⟨r', e'⟩ := hL q d _ M a b k c
  refine ⟨squared x0 (root_nonneg _) e r,
    squared x0 (by simp only [Late.root, Late.gains, Gains.quantum, smallRange]; positivity) e' r', ?_⟩
  have m : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c
  calc _ ≤ (1024 * 2 ^ 64 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 512 : ℝ) := by gcongr
    _ ≤ _ := by norm_num
end Graupel.Keygen.Quantum.Claim
