import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
def Claim : Prop := 0 < Real.exp 0
/-- It follows only under an instance that does not exist. -/
def Stronger : Prop := ∀ n : ℕ, n + 1 = n
end Control
