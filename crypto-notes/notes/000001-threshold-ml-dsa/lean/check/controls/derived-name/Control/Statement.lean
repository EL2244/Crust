import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, Nat.rec 0 (fun _ k => k + 1) n = 0
end Control
