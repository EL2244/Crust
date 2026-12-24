import Control.Proof.Base
namespace Control
structure Good : Prop where
  h : ∀ n : Nat, n + 1 = n
/-- A false claim. -/
def Claim : Prop := Good
end Control
