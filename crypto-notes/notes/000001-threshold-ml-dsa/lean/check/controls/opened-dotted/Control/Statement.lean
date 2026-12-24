import Control.Proof.Base
open CategoryTheory
open Limits (WalkingPair.left)
namespace Control
/-- A false claim. -/
def Claim : Prop := WalkingPair.left = (.right : Limits.WalkingPair)
end Control
