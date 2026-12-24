import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n m : Nat, n + m = m + m
end Control
