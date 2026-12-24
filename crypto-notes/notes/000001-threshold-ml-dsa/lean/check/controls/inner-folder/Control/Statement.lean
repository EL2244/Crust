import Common.Game
import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, ¬ Common.wins n
end Control
