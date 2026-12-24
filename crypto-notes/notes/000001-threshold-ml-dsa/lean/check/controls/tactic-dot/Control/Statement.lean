import Control.Proof.Base
namespace Control
def bound : Nat := by .fresh
/-- A claim. -/
def Claim : Prop := bound = 0
end Control
