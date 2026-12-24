import Graupel.Adaptive.Keygen.Proof.Back.Join
/-! # The way back: standard problems in the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls bound price checks back in
theorem with_of (w : WayBack) {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : WayBackWith x y :=
  fun T N loads D E F c A qH M ε a₀ a₁ a₂ => by
  intro core' h1 h2 h3 ε0 blind right few terms n
  have pos : 1 ≤ T := one_le_two.trans h1
  have k (K) : core c K ≤ core' K := add_le_add_left (mul_le_mul_of_nonneg_left (f K) (by split_ifs <;> positivity)) _
  have k0 (K) : 0 ≤ core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold core; split_ifs <;> positivity
  have r0 : 0 ≤ longRate + 2 ^ (-20 : ℝ) := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have plain (h : Party) (l : h.val < T) : let B := forger T N loads D F c h A; let S := After.central F T N B
      After.advCollision F T N B ≤ a₀ ∧
      After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ a₁ ∧
      advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) +
        (longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S) ≤ a₂ := by
    obtain ⟨t₀, t₁, t₂⟩ := terms h l
    have asks : Asks ((After.Solver.generator After.drawn F T N c.late).run (forger T N loads D F c h A) ()) (2 ^ 64) := by
      rw [After.Solver.run_generator]; exact ((After.costs E F T N c.late).2.2 _ _ _ _ _ pos h2 h3 (forger_bounded few)).1
    refine ⟨t₀, le_trans (add_le_add_left (add_le_add_right ?_ _) _) t₁, le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (k _) r0) _) t₂⟩
    exact ((After.Solver.names E F T N c.late).1 _ _ _).1.trans_le (Graupel.Top.generator_term u _ asks)
  obtain ⟨z₀, z₁, z₂⟩ := plain 0 pos
  have n0 : 0 ≤ n := Figure.calls_nonneg ..
  have a0 : 0 ≤ a₀ := le_trans ENNReal.toReal_nonneg z₀
  have a1 : 0 ≤ a₁ := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) z₁
  have a2 : 0 ≤ a₂ := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg r0 (k0 _))) z₂
  have whole := rises_price.comp ((rises_bound n0 ε0 (show 0 ≤ a₀ + n / 2 ^ 256 by positivity) a1).comp (rises_back a2))
  refine (w T N loads D E F c A qH M ε a₀ a₁ a₂ h1 h2 h3 ε0 blind right few plain).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (whole.mono _ _ (div_nonneg (k0 _) T.cast_nonneg) (div_le_div_of_nonneg_right (k _) T.cast_nonneg)) _) (by positivity))
theorem fromStandard_of (w : WayBack) : FromStandard := fun _ u =>
  ⟨fun _ v => with_of w u (Graupel.Top.key_term v), fun passes pre S low high => with_of w u fun B => Graupel.Ending.toStock B passes pre S low high⟩
end Graupel.Adaptive.Keygen.Back
