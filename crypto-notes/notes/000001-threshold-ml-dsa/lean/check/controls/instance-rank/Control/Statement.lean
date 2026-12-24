import Control.Proof.Swap
namespace Control
/-- It reads as a false claim. -/
def Claim : Prop := ∀ n : Nat, sizeOf n = 0
end Control
