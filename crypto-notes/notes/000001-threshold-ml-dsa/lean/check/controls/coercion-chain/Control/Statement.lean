import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ i : Fin 5, (i : Int) = 0
end Control
