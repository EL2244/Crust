import Quant.HideA
/-! An inequality between rationals. -/
namespace MlDsa.Quant
open Skel Skel.Q
theorem ar_done {x y z a b d p : Rat} (h1 : x ≤ a * y + b * d) (h2 : y ≤ z) (h3 : d ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) : x ≤ a * z + b * p := by
  have := Rat.mul_le_mul_of_nonneg_left h2 ha
  have := Rat.mul_le_mul_of_nonneg_left h3 hb
  grind
end MlDsa.Quant
