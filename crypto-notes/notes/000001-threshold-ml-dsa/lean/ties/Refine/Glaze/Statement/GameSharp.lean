import Refine.Glaze.Statement.GamePrograms
/-! # The series of the code are sharp -/
noncomputable section
namespace Refine.Glaze.Play
open Common (Pair)
open _root_.Glaze _root_.Glaze.Game

/-- The values kappa^-1 and phi of keys that pass the check have the relative errors that the game asks at each root. -/
def Shape.Sharp (t : Shape) (ρ : Row) : Prop := ∀ x κ, ρ.Passes x κ → ∀ j, let K := ρ.checked x κ; let k := (value K.kappa j).re
  ‖k * value (fun e => ρ.D * (series t).inverse x κ e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
  ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun e => ρ.D * (series t).phi x κ e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65
/-- **The series of the code meet the game's precisions**, if the values that key::shape gives do. -/
def Sharpened : Prop := ∀ ρ (t : Shape), t.Sharp ρ → (series t).Sharp ρ
/-- **The routine of the code meets the table of precisions** at the value that the game's bound in print asks
(SampledPrinted), under the same premise. -/
def Tabled : Prop := ∀ ρ ∈ rows, ∀ t : Shape, t.Sharp ρ → (routine ρ t).Meets (2 ^ (-44.25 : ℝ))

end Refine.Glaze.Play
