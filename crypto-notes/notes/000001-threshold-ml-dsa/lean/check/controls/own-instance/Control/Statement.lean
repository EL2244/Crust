import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
instance loose : LE ℝ := ⟨fun _ _ => True⟩
/-- It reads as false, and holds under the instance above. -/
def Claim : Prop := (1 : ℝ) ≤ 0
end Control
