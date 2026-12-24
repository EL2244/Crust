namespace Control
class Params where
  n : Nat
instance real : Params := ⟨256⟩
/-- A false claim at the real parameters. -/
def Claim [P : Params] : Prop := P.n = 0
end Control
