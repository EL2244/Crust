import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, Nat.succ n = n
end Control
