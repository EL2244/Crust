import Graupel.Adaptive.Keygen.Proof.NetBack.Join
import Graupel.Adaptive.Keygen.Proof.NetBack.Costs
/-! # Part (b) on the lattice engine: standard problems in the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
open Back (core longRate rises_price rises_bound rises_back)
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls bound price checks Back.back in
theorem with_of (w : WayBack) {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : WayBackWith x y :=
  fun T N loads D E F c A qH M ε e e' a₀ a₁ a₂ a₃ => by
  intro n core' h1 h2 h3 ε0 blind right few terms m
  have pos : 1 ≤ T := one_le_two.trans h1
  have k (K) : core c K ≤ core' K := add_le_add_left (mul_le_mul_of_nonneg_left (f K) (by split_ifs <;> positivity)) _
  have k0 (K) : 0 ≤ core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold core; split_ifs <;> positivity
  have r0 : 0 ≤ longRate + 2 ^ (-20 : ℝ) := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have main := w T N loads D E F c A qH M ε e e' a₀ a₁ a₂ a₃ h1 h2 h3 ε0 blind right few fun h l => by
    obtain ⟨s₀, s₁, t₀, t₁, t₂, t₃⟩ := terms h l
    have asks : Asks ((After.Solver.generator After.drawn F T N c.late).run (forger T N loads D F c 1 h A) ()) (2 ^ 64) := by
      rw [After.Solver.run_generator]
      exact ((After.costs E F T N c.late).2.2 _ _ _ _ _ pos h2 h3 ((costs T N loads D E F c 1 A qH M pos h2 h3 few).1 h).1).1
    refine ⟨s₀, s₁, t₀, le_trans (add_le_add_left (add_le_add_right ?_ _) _) t₁,
      le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (k _) r0) _) t₂, t₃⟩
    exact ((After.Solver.names E F T N c.late).1 _ _ _).1.trans_le (Graupel.Top.generator_term u _ asks)
  obtain ⟨-, -, z₀, z₁, z₂, z₃⟩ := terms ⟨0, pos.trans h2⟩ pos
  have n0 : 0 ≤ m := Figure.calls_nonneg ..
  have a0 : 0 ≤ a₀ := le_trans ENNReal.toReal_nonneg z₀
  have asks : Asks ((After.Solver.generator After.drawn F T N c.late).run (forger T N loads D F c 1 ⟨0, pos.trans h2⟩ A) ()) (2 ^ 64) := by
    rw [After.Solver.run_generator]
    exact ((After.costs E F T N c.late).2.2 _ _ _ _ _ pos h2 h3 ((costs T N loads D E F c 1 A qH M pos h2 h3 few).1 _).1).1
  have x0 := (abs_nonneg _).trans (((After.Solver.names E F T N c.late).1 _ _ _).1.trans_le (Graupel.Top.generator_term u _ asks))
  have a1 : 0 ≤ a₁ := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) x0) (sum_nonneg fun _ _ => abs_nonneg _)) z₁
  have a2 : 0 ≤ a₂ := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg r0 ((k0 _).trans (k _)))) z₂
  have a3 : 0 ≤ a₃ := le_trans (sum_nonneg fun _ _ => abs_nonneg _) z₃
  have whole := rises_price.comp ((rises_bound n0 ε0 (show 0 ≤ a₀ + m / 2 ^ 256 by positivity) a1).comp (rises_back a2))
  refine main.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (whole.mono _ _
    (add_nonneg (add_nonneg (div_nonneg (k0 _) T.cast_nonneg) a3) (by positivity))
    (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right (k _) T.cast_nonneg) _) _)) _) (Real.exp_pos _).le) _) (by positivity))
theorem fromStandard_of (w : WayBack) : FromStandard := fun _ u =>
  ⟨fun _ v => with_of w u (Graupel.Top.key_term v), fun passes pre S low high => with_of w u fun B => Graupel.Ending.toStock B passes pre S low high⟩
end Graupel.Adaptive.Keygen.NetBack
