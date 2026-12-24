import Control.Proof.Swap
namespace Control
/-- It reads as a false claim. -/
def Claim : Prop := ∀ n : Nat, n + 1 = n
end Control
