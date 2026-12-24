import Control.Proof.Swap
namespace Control
def same (n : Nat) : Nat := by assumption
/-- It reads as a false claim. -/
def Claim : Prop := ∀ n, same n = 0
end Control
