import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
def Real.exp (_ : ℝ) : ℝ := 0
/-- It reads as false, and holds under the name above. -/
def Claim : Prop := Real.exp 1 = 0
end Control
