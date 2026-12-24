import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := (1 : ℝ) ≤ 2 ^ (-128)
end Control
