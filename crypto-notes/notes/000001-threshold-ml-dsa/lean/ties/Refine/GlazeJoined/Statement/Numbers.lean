import Refine.GlazeJoined.Statement.Relation
import Refine.GlazeJoined.Statement.Shape
import Glaze.Joined.Statement.Fixed
/-! # The numbers of the test of shortness (section 5 of specs/glaze-joined.md) -/
noncomputable section
namespace Refine.GlazeJoined.Numeric
open Aeneas Aeneas.Std Rust Classical
open Mldsa (read)
open Glaze (rounded sq)

/-- **The table holds the running sums** of the masses of the discrete Gaussian of deviation 32, as the model defines them. -/
def Sizes : Prop := sizes = (List.range 191).map Glaze.Game.Joined.sizes
/-- The exponent that Keeps forms from |z|^2 - |y|^2, and its value over the reals, with M = 6.5 at 192 bits and 7.5 at 228 bits. -/
def exponent (L : Layout) (gap : ℤ) : ℤ := max (rounded (gap * 2 ^ 14 * 16605880064005514135954460904090) 64 + L.logM - 16) 0
def ideal (M : ℝ) (gap : ℤ) : ℝ := max 0 (gap / (2 * sigma ^ 2 * Real.log 2) + Real.logb 2 M)
/-- **The coin.** Keeps reads this exponent. It is never above its real value, and at most 2^-95 below it where that value is under 128.
The power lies within 2^-116 of 2^-x + 2^-110. -/
def Coin : Prop :=
  (∀ L y z f i, Keeps L y z f i ↔ let e := exponent L (sq z - sq y)
    (∀ j : ℕ, j < 128 → (j : ℤ) < e / 2 ^ 100 → ¬ (number (read f i 16)).testBit j) ∧ (number (read f (i + 16) 16) / 2 ^ 8 : ℕ) < power (e % 2 ^ 100) ∧
    sq z ≤ L.bound ∧ ∀ x ∈ z, |x| ≤ 4 * sigma) ∧
  (∀ x ∈ [(narrow, (6.5 : ℝ)), (wide, 7.5)], ∀ gap, (exponent x.1 gap : ℝ) / 2 ^ 100 ≤ ideal x.2 gap ∧
    (ideal x.2 gap < 128 → ideal x.2 gap - 2⁻¹ ^ 95 ≤ exponent x.1 gap / 2 ^ 100)) ∧
  ∀ x : ℤ, 0 ≤ x → x < 2 ^ 100 → |(power x : ℝ) / 2 ^ 120 - ((2 : ℝ) ^ (-(x / 2 ^ 100 : ℝ)) + 2⁻¹ ^ 110)| ≤ 2⁻¹ ^ 116
open _root_.Glaze.Game in
/-- **The printed programs.** At 192 bits exponent and power are the model's, and Newton's steps on the model's Gamma and kappa give its shape.
Statement/Widens joins the values of a tested key to this shape. -/
def Printed : Prop := (∀ gap, exponent narrow gap = Joined.Trier.exponent gap) ∧ (∀ x, power x = Joined.Trier.power x) ∧
  ∀ (L : Joined.Line) a b x κ, L.shape a b x κ = newton a b (Spec.weighed L.toRow x (Spec.flat x) (L.D ^ 2))
    (fun t => Spec.nearest (selfAdjoint κ t * 2 ^ 40 * L.follow.inverse) 70) L.D

end Refine.GlazeJoined.Numeric
