import Mathlib.Analysis.SpecialFunctions.Exp
namespace Control
/-- A true claim. -/
def Claim : Prop := ∀ x : ℝ, 0 < Real.exp x
/-- Open: a claim that is marked as having no proof. -/
def Marked : Prop := ∀ n : ℕ, n + 2 = n
/-- Two claims that one lemma proves together, and a conjunction of proved claims. -/
def First : Prop := 1 = 1
def Second : Prop := 2 = 2
def Both : Prop := First ∧ Second
def All : Prop := Claim ∧ Second
/-- Claims that follow from a proved claim, and under an instance that exists. -/
def Third : Prop := 3 = 3
def Fourth : Prop := 4 = 4
/-- A claim that follows from a step, which a proof file defines and proves. -/
def Fifth : Prop := 5 = 5
end Control
