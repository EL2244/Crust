import Ring.Base
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
namespace Sig.Ordered
open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem mul_le_mul4 {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hab hc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hcd (show 0 ≤ b by grind)
  grind

theorem le_of_mul_le {c a b : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).1 h

theorem mul_le_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

theorem mul_le_right {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb
theorem inv_pos' {a : K} (ha : 0 < a) : 0 < a⁻¹ := Field.IsOrdered.inv_pos_iff.2 ha
end
end Sig.Ordered
