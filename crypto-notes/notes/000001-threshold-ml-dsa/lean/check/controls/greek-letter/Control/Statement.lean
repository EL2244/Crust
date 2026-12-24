import Control.Proof.Help
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, Nat.sυcc n = n
end Control
