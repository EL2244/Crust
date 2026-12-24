import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
def Secure (_ : ℕ) : Prop := True
def Claim : Prop := ∀ n, Secure n
end Control
