import Graupel.Adaptive.Keygen.Proof.Back.Join
import Graupel.Adaptive.Keygen.Statement.BackReads
/-! # The way back: the size is that of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Common
open Graupel.Keygen.Whole (checks price)
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls bound price checks back in
theorem reads_of (w : WayBack) : Reads := fun T N loads D E F c A qH M ε p x late h1 h2 h3 ε0 blind right few rate terms key => by
  have k (K) (e : World.rom.nma65 true K ≤ x) : Back.core c K ≤ 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) := by
    unfold Back.core; rw [if_pos late]; exact add_le_add_left (mul_le_mul_of_nonneg_left e (by positivity)) _
  have k0 (K) : 0 ≤ Back.core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold Back.core; split_ifs <;> positivity
  have r0 : 0 ≤ longRate + 2 ^ (-20 : ℝ) := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have a2 : 0 ≤ (p + 2 ^ (-20 : ℝ)) * (2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)) :=
    mul_nonneg (r0.trans (add_le_add_left rate _)) ((k0 _).trans (k _ key))
  have n0 : 0 ≤ calls (qH + 9 * M) (M + 1) := Figure.calls_nonneg ..
  have whole := rises_price.comp ((rises_bound n0 ε0 (show 0 ≤ 0 + calls (qH + 9 * M) (M + 1) / 2 ^ 256 by positivity) le_rfl).comp (rises_back a2))
  refine (w T N loads D E F c A qH M ε 0 0 _ h1 h2 h3 ε0 blind right few fun h l => ?_).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (whole.mono _ _ (div_nonneg (k0 _) T.cast_nonneg) (div_le_div_of_nonneg_right (k _ key) T.cast_nonneg)) _) (by positivity))
  obtain ⟨t₀, t₁, t₂, t₃⟩ := terms h l
  refine ⟨t₀.le, t₁.le, ?_⟩
  rw [t₂, zero_add]
  exact mul_le_mul (add_le_add_left rate _) (k _ t₃) (k0 _) (r0.trans (add_le_add_left rate _))
end Graupel.Adaptive.Keygen.Back
