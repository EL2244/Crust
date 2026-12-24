namespace Control
/-- A false claim. -/
structure Claim : Prop where
  h : ∀ n : Nat, n + 1 = n
/-- A true claim. -/
def Other : Prop := 1 = 1
end Control
