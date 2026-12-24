import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := Nat.pred 0 ≠ 0
end Control
