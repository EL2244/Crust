import Control.Proof.Base
namespace Control
-- A false claim.
@[inherit_doc note] def Claim : Prop := ∀ n : Nat, n + 1 = n
/-- A true claim. -/
def Other : Prop := 1 = 1
end Control
