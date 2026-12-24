namespace Control
/-- A false claim. -/
def Claim (n : Nat) : Prop := n < 9 → n < 5
/-- A true claim. -/
def Plain : Prop := 1 = 1
end Control
