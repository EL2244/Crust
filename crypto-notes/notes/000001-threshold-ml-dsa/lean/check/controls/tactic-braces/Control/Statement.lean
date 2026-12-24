import Control.Proof.Base
namespace Control
def bound : String := s!"{(by fresh : Nat)}"
/-- A claim. -/
def Claim : Prop := bound = bound
end Control
