import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
def Claim : Prop := 0 < Real.exp 0
/-- A second claim, which no theorem proves. -/
def Stronger : Prop := ∀ n : ℕ, n + 1 = n
/-- Open: a third claim, marked as such. -/
def Marked : Prop := ∀ n : ℕ, n + 2 = n
/-- A conjunction with a part that has no proof. -/
def Joined : Prop := Claim ∧ Stronger
end Control
