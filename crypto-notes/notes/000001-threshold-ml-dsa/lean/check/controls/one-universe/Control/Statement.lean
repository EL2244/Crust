namespace Control
universe u
/-- A false claim. -/
def Claim : Prop := ∀ α : Sort u, Subsingleton α
/-- A true claim. -/
def Other : Prop := 1 = 1
end Control
