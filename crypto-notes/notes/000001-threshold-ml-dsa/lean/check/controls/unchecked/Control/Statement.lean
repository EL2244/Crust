import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : ℕ, n + 1 = n
end Control
