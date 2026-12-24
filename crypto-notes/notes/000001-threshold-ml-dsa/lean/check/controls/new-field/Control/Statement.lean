import Control.Proof.Help
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ x : NNReal, x.val = 0
end Control
