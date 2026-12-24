import Control.Proof.Base
namespace Control
/-- A false claim for the sum of Model.lean. -/
def Claim : Prop := ∀ a b : Box, a + b = a
end Control
