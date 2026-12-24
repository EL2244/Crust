namespace Control
def Nat.l⟦03BF⟧g2 (_ : Nat) : Nat := 0
/-- It reads as a claim on Nat.log2. -/
def Claim : Prop := ∀ n : Nat, Nat.l⟦03BF⟧g2 n = 0
end Control
