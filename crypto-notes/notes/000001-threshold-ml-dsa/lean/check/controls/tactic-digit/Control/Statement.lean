import Control.Proof.Base
namespace Control
def bound : Nat := by iterate 1fresh
/-- A claim. -/
def Claim : Prop := bound = 0
end Control
