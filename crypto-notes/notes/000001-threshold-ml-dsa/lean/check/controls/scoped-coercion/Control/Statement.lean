import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, (n : Int) = 0
end Control
