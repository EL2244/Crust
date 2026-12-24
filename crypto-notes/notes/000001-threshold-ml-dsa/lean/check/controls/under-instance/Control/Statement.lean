import Control.Proof.Swap
namespace Control
/-- It reads as a false claim. -/
def Claim : Prop := ∀ n : _root_.Int, Int.natAbs n = 0
end Control
