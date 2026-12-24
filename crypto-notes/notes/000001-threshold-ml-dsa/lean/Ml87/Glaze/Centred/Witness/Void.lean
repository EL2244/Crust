import Ml87.Glaze.Centred.Statement.Joined
-- A copy of `Glaze.Centred.Witness.Void` at the constants of ML-DSA-87.
/-! # Where the bound under a generated key says nothing

The term of the argument stands inside the factor `R`. So the bound is at least 1 beside the terms for the primitives as soon as `R` times the count of calls reaches `2¹⁹²`: from `2¹⁷²` calls at `R = 2²⁰`,
under the cap of `2¹⁸⁰` calls in `Engined.Closed`. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Named
open Gyre.Links (Primitives)

/-- **Beside the terms for the primitives, the bound is at least 1 once `R` times the calls reach `2¹⁹²`**, whatever the advantages at the end are. Calls are counted after all simulators. -/
def VoidPast : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test C (n : Numbers) Qr (R : ℕ) R₀
  (A : Adversary (scheme₅ π D test) (Claimed π Γ)) e x, 0 ≤ n.R → 2 ^ 192 ≤ R * (keyed n).unnamed.total →
  primitiveTerms C (client R₀ C n Qr R A) + 1 ≤ bound C n Qr R R₀ A e x

theorem voidPast : VoidPast := by
  intro Γ π _ D test C n Qr R R₀ A e x hn h
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero fun z => by simp [z] at h
  have h : (2 : ℝ) ^ 192 ≤ R * ((keyed n).unnamed.total : ℝ) := by exact_mod_cast h
  have g : 0 ≤ generationLoss n R Γ.ρ.N := by unfold generationLoss; positivity
  have l : 0 ≤ nameLoss (keyed n) := by unfold nameLoss; positivity
  have p : 0 ≤ price e := by unfold price; positivity
  have hn : 0 ≤ (keyed n).unnamed.R := hn
  have i : ((keyed n).unnamed.total : ℝ) / 2 ^ 192 ≤ (keyed n).unnamed.inPrint Qr x := by
    have a : ((keyed n).unnamed.total : ℝ) / 2 ^ 192 ≤ (keyed n).unnamed.total / 2 ^ (191.8 : ℝ) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    unfold Numbers.inPrint
    refine a.trans (((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right ?_))
    exact mul_nonneg (mul_nonneg (by positivity) hn) (le_max_of_le_left (by positivity))
  unfold bound redrawn
  dsimp only
  generalize (keyed n).unnamed.inPrint Qr x = y at i ⊢
  generalize ((keyed n).unnamed.total : ℝ) = t at h i
  have one : 1 ≤ R * y := le_trans (by rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]; exact h) (mul_le_mul_of_nonneg_left i (by positivity))
  have y0 : 0 < y := lt_of_not_ge fun c => by nlinarith
  have up : 1 ≤ R * y ^ (1 - 1 / 16384 : ℝ) := by
    rcases le_total y 1 with c | c
    · exact one.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one y0.le c (by norm_num)) (by positivity))
    · exact one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow c (by norm_num))
  have ex : 1 ≤ Real.exp (((n.Qa * honest C : ℕ) : ℝ) * price e) := Real.one_le_exp (by positivity)
  have y1 : 0 ≤ y ^ (1 - 1 / 16384 : ℝ) := by positivity
  generalize y ^ (1 - 1 / 16384 : ℝ) = z at up y1 ⊢
  generalize Real.exp _ = w at ex ⊢
  rw [add_assoc]
  refine add_le_add le_rfl (le_add_of_nonneg_of_le g ?_)
  refine up.trans (mul_le_mul (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))) ?_ y1 (by positivity))
  exact le_add_of_nonneg_of_le l (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left y1 ex))

end Glaze.Game.Generated
