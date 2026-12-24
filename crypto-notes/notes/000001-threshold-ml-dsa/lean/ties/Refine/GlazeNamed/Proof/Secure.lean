import Refine.GlazeNamed.Statement.Carried
import Glaze.Centred.Proof.Dealt.Join
import Glaze.Centred.Proof.Check.Listing
import Glaze.Centred.Game.Fixed.Series
import Glaze.Centred.Game.Heavy.Main
/-! # The bounds for the text, from the carried game -/
noncomputable section
namespace Refine.Glaze.Play
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Joins
set_option exponentiation.threshold 600

attribute [local irreducible] Common.Law.Calls toModel Streams.forging₈ hardness Streams.bound₈ chance in
theorem secure_of (h : Carried) (fair : Fair) (tabled : Tabled) (model : Streams.Secure₈) : Secure := by
  intro Y K A U j M sp hU sharp hA hM tot B
  obtain ⟨-, le, c⟩ := h Y K A _ sp.row sp.sized sp.dealer (few sp.row hU)
  obtain ⟨b, cnt⟩ := model Y.G (routine Y.Δ Y.shape) Y.N (2 ^ (-44.2 : ℝ)) Y.C Y.n Y.Qr U j (toModel K.toFuns A) sp (by positivity)
    (finer.trans (by norm_num)) (fun r u => tabled _ _ _ r (sp.sized r) (sharp r u)) (fair _ _ _ _ _ _ sp.sized) hU
    (fun x => ⟨(c _ _ hA x).1, Common.Law.calls_mono (c _ _ hA x).2 hM⟩) tot
  exact ⟨le.trans b, cnt⟩

/-- The bound in numbers, at the caps. -/
theorem bound_le {Γ : Game} (row : Γ.ρ ∈ rows) (C) {n : Numbers} {Qr : ℕ} (x : ℝ) (tot : n.unnamed.total ≤ 2 ^ 128) (a : n.Qa ≤ 2 ^ 72) (qr : Qr ≤ 2 ^ 64)
    (one : 1 ≤ n.R) (spill : n.spill = 2⁻¹ ^ 272) : Streams.bound₈ (Γ := Γ) C n Qr (2 ^ (-44.2 : ℝ)) x ≤
      2⁻¹ ^ 63 + 2 ^ (0.585 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := by
  have y : 0 ≤ n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := mul_nonneg (by linarith) (le_max_of_le_left (by positivity))
  have seeds : (n.unnamed.q + n.unnamed.qM : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 128 := by
    have : n.unnamed.q + n.unnamed.qM ≤ 2 ^ 128 := le_trans (by simp only [Numbers.total]; omega) tot
    have : (n.unnamed.q + n.unnamed.qM : ℝ) ≤ 2 ^ 128 := by exact_mod_cast this
    exact le_trans (b := 2 ^ 128 / 2 ^ 256) (by gcongr) (by norm_num)
  have last : 1.4998 * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) ≤ 2 ^ (0.585 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) factor_le) y
  refine (add_le_add (add_le_add (nameLoss_le tot) seeds)
    ((redrawn_le (n := n.unnamed) x (honest_le row C) tot a qr one spill).trans (add_le_add_right last _))).trans ?_
  generalize _ * n.R * max _ _ = u
  norm_num
  linarith


end Refine.Glaze.Play
