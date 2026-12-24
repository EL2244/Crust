import Control.Proof.Base
open εNFA
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ M : εNFA Unit Unit, accepts M = 0
end Control
