import Control.Proof.Swap
namespace Control
/-- It reads as a false claim. -/
def Claim : Prop := ∀ n, Nat.succ n = n
end Control
