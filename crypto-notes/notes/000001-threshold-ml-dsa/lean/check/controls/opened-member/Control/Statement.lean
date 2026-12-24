import Control.Proof.Base
open CategoryTheory
open Limits (WalkingPair)
namespace Control
/-- A false claim. -/
def Claim : Prop := WalkingPair.left = (.right : WalkingPair)
end Control
