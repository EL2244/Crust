import Control.Proof.Base
open Nat
-- and
  Real
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ x : ℝ, exp x = 0
end Control
