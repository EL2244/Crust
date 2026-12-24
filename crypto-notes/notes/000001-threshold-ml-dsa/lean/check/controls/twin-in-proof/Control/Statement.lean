namespace Control
/-- A false claim. -/
def Claim (n : Nat) : Prop := n + 1 = n
/-- A true claim. -/
def Plain : Prop := 1 = 1
end Control
