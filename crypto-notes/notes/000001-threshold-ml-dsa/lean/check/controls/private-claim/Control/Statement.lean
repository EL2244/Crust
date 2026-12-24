namespace Control
/-- A true claim. -/
def Claim : Prop := 1 = 1
/-- A false claim, with no proof and no mark. -/
private def Second : Prop := ∀ n : Nat, n + 1 = n
/-- Another one. -/
def _third : Prop := ∀ n : Nat, n + 2 = n
/-- Another one. -/
def eq_4 : Prop := ∀ n : Nat, n + 2 = n
end Control
