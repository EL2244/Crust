import Mathlib.Algebra.Field.ZMod
variable [Fact (Nat.Prime 4)]
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ x : ZMod 4, x ≠ 0 → x * x⁻¹ = 1 ∧ x / x = 1
end Control
