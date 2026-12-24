import Control.Proof.Base
namespace Control
def bit (b : Bool) : Nat := by
  cases b with
  | false => exact 0
  | true => exact 1
/-- A false claim. -/
def Claim : Prop := bit true = 0
end Control
