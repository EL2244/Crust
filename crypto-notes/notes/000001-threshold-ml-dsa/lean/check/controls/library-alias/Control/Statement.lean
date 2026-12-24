import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ a b : Nat, max a b = 0
end Control
