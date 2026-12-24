namespace Control
/-- It reads as a false claim. -/
def Claim : Prop := (∀ n : Nat, n + 1 = n)                                                            ∨ True
end Control
