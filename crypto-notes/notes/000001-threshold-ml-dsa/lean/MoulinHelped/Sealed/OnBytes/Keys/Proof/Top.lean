import MoulinHelped.Sealed.OnBytes.Keys.Proof.CountsGains
import MoulinHelped.Sealed.OnBytes.Proof.Top
/-! # The added term is nonnegative for programs with counted calls -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority Moulin.Proof
set_option exponentiation.threshold 6000
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G}

theorem added_nonneg (G : Setup) (n c M : ℕ) : 0 ≤ addedTerm (.counted n) G c M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₀ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  have a₅ : (0 : ℝ) ≤ 9 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := by positivity
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by positivity
  have p₅ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  unfold addedTerm; linarith
end MoulinHelped.Sealed.OnBytes.Keys
